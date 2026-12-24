module

public import Mott.Collect

/-! Restrict the time cuts and marked factors to a subword, or lift periodic sites to the cover. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

open Kernel

variable {C D : Type} [DecidableEq C] [DecidableEq D] {n m k : ℕ}

/-- An order-preserving inclusion of segments and their endpoints.
Equalities of sites in the part must persist in the full word. -/
structure Part (x : Fin n → C) (y : Fin m → D) where
  seg : Fin m ↪ Fin n
  time : Event m ↪ Event n
  mono : StrictMono seg
  left : ∀ i, (seg i).castSucc = time i.castSucc
  right : ∀ i, (seg i).succ = time i.succ
  same : ∀ i j, y i = y j → x (seg i) = x (seg j)

namespace Part

variable {x : Fin n → C} {y : Fin m → D} (h : Part x y)

omit [DecidableEq C] [DecidableEq D] in
@[simp] theorem up_iff (S : Done n) (i : Fin m) :
    h.seg i ∈ up S ↔ i ∈ up (pull h.time S) := by simp [h.left,h.right]

omit [DecidableEq C] [DecidableEq D] in
@[simp] theorem down_iff (S : Done n) (i : Fin m) :
    h.seg i ∈ down S ↔ i ∈ down (pull h.time S) := by simp [h.left,h.right]

theorem ok (S : Done n) (hs : allowed x S) : allowed y (pull h.time S) := by
  rw [allowed,decide_eq_true_eq] at hs ⊢
  intro i hi j hj he
  apply h.seg.injective
  apply hs (h.seg i) ((h.down_iff S i).mpr hi) (h.seg j) _ (h.same j i he)
  rw [mem_union,h.up_iff,h.down_iff,← mem_union]
  exact hj

theorem group_sub (S : Done n) (i : Fin m) :
    (group y (pull h.time S) i).map h.seg ⊆ group x S (h.seg i) := by
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
  obtain ⟨hu,he⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨(h.up_iff _ _).mpr hu,h.same _ _ he⟩

theorem count_le (S : Done n) (i : Fin m) :
    (group y (pull h.time S) i).card ≤ (group x S (h.seg i)).card := by
  simpa only [card_map] using card_le_card (h.group_sub S i)

theorem count_before_le (S : Done n) (i : Fin m) :
    ((group y (pull h.time S) i).filter (· < i)).card ≤
      ((group x S (h.seg i)).filter (· < h.seg i)).card := by
  rw [← card_map (f := h.seg)]
  apply card_le_card
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
  obtain ⟨hu,he⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨h.group_sub S i (mem_map.mpr ⟨_,hu,rfl⟩),h.mono he⟩

theorem launch_le (r : Rates) (S : Done n) (i : Fin m) (hi : h.seg i ∈ up S) :
    launch r x S (h.seg i) ≤ launch r y (pull h.time S) i := by
  have hu := (h.up_iff _ _).mp hi
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply endFactor_anti r _ (h.count_le S i)
  · simp only [startFlag,decide_eq_true_eq]
    rintro ⟨j,hj,he⟩
    exact ⟨h.seg j,h.group_sub S i (mem_map.mpr ⟨_,hj,rfl⟩),h.mono he⟩
  · simp only [startFlag,decide_eq_true_eq]
    exact start_multiple hu
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hu,rfl⟩⟩

theorem land_le (r : Rates) (S : Done n) (i : Fin m) :
    land r x S (h.seg i) ≤ land r y (pull h.time S) i := by
  apply endFactor_anti _ (Nat.succ_pos _) (Nat.succ_le_succ (h.count_le S i))
  · simp only [endFlag,decide_eq_true_eq]
    rintro ⟨j,hj,he⟩
    exact ⟨h.seg j,h.group_sub S i (mem_map.mpr ⟨_,hj,rfl⟩),h.mono he⟩
  simp only [endFlag,decide_eq_true_eq]
  exact end_multiple

end Part

def localRate (r : Rates) (x : Fin n → C) (S : Done n) (i : Fin n) : ℕ :=
  (if i ∈ up S then r.p + r.γ * ((group x S i).filter (· < i)).card else 0) +
    if i ∈ down S then 10000-r.p else 0

theorem sum_localRate (r : Rates) (x : Fin n → C) (S : Done n) :
    rate r x S = ∑ i, localRate r x S i := by
  simp only [localRate,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    rate,overlap,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum]
  ring

def localFactor (r : Rates) (x : Fin n → C) (S : Done n) (j : Event n) (i : Fin n) :=
  (if i ∈ departure S j then launch r x S i else 1) *
    if i ∈ arrival S j then land r x S i else 1

theorem localFactor_nn (r : Rates) (x : Fin n → C) (S : Done n) (j : Event n) (i : Fin n) :
    0 ≤ localFactor r x S j i := by
  unfold localFactor
  apply mul_nonneg
  · split
    · exact launch_nn _ _ _ _
    · norm_num
  split
  · exact land_nn _ _ _ _
  · norm_num

theorem prod_localFactor (r : Rates) (x : Fin n → C) (S : Done n) (j : Event n)
    (hs : allowed x S) : splitFactor r x S j = ∏ i, localFactor r x S j i := by
  simp only [splitFactor,ite_eq_left hs,localFactor,prod_mul_distrib,← prod_filter,
    filter_mem_eq_inter,univ_inter]

namespace Part
variable {x : Fin n → C} {y : Fin m → D} (h : Part x y)

theorem localRate_le (r : Rates) (S : Done n) (i : Fin m) :
    localRate r y (pull h.time S) i ≤ localRate r x S (h.seg i) := by
  simp only [localRate,h.up_iff,h.down_iff]
  apply Nat.add_le_add_right
  split
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (h.count_before_le _ _)) _
  exact le_rfl

theorem localFactor_le (r : Rates) (S : Done n) (j : Event m) (i : Fin m)
    (hj : h.time j ∈ S) :
    localFactor r x S (h.time j) (h.seg i) ≤ localFactor r y (pull h.time S) j i := by
  have hd : h.seg i ∈ departure S (h.time j) ↔ i ∈ departure (pull h.time S) j := by
    simp [h.left,h.right]
  have ha : h.seg i ∈ arrival S (h.time j) ↔ i ∈ arrival (pull h.time S) j := by
    simp [h.left,h.right]
  rw [localFactor,localFactor]
  apply mul_le_mul
  · by_cases he : h.seg i ∈ departure S (h.time j)
    · rw [ite_eq_left he,ite_eq_left (hd.mp he)]
      obtain ⟨e,ne⟩ := (mem_departure _ _ _).mp he
      exact h.launch_le r S i ((mem_up _ _).mpr ⟨e.symm ▸ hj,ne⟩)
    rw [ite_eq_right he,ite_eq_right (mt hd.mpr he)]
  · simp only [ha]
    split
    · exact h.land_le _ _ _
    · exact le_rfl
  · split
    · exact land_nn _ _ _ _
    · norm_num
  split
  · exact launch_nn _ _ _ _
  · norm_num

omit [DecidableEq D] in
theorem outside (r : Rates) (S : Done n) (j : Event n)
    (hj : ∀ k, h.time k ≠ j) (i : Fin m) : localFactor r x S j (h.seg i) = 1 := by
  simp [localFactor,h.left,h.right,hj]

theorem product (r : Rates) (S : Done n) (j : Event m) (hj : h.time j ∈ S)
    (hs : allowed x S) :
    (∏ i, localFactor r x S (h.time j) (h.seg i)) ≤ splitFactor r y (pull h.time S) j := by
  rw [prod_localFactor _ _ _ _ (h.ok S hs)]
  exact prod_le_prod₀ (fun _ _ => localFactor_nn _ _ _ _ _) (fun i _ => h.localFactor_le _ _ _ i hj)

end Part

end Mott.Walk
