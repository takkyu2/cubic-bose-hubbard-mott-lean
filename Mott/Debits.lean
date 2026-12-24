module

public import Mott.Charges

/-! A product telescoping proof of the reverse count, with earlier charges bounded before each exchange. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Finite product telescoping in the order induced by an injective key.
Only keys on the actual support have to be distinct. -/
theorem ordered_product {I J : Type} [LinearOrder J] (s : Finset I) (k : I → J) (f : I → ℝ)
    (hi : Set.InjOn k (s : Set I)) :
    (∏ i ∈ s, f i) - 1 =
      ∑ i ∈ s, (f i-1) * (∏ j ∈ s with k j < k i, f j) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨a,ha,hk⟩ := exists_max_image s k h
    have hlt (j : I) (hj : j ∈ s.erase a) : k j < k a := by
      obtain ⟨hn,hj⟩ := mem_erase.mp hj
      exact lt_of_le_of_ne (hk j hj) (fun e => hn (hi hj ha e))
    have he : s.filter (fun j => k j < k a) = s.erase a := by
      ext j
      exact ⟨fun hj => mem_erase.mpr
        ⟨fun h => (mem_filter.mp hj).2.ne (congrArg _ h),(mem_filter.mp hj).1⟩,
        fun hj => mem_filter.mpr ⟨mem_of_mem_erase hj,hlt j hj⟩⟩
    have hf (i : I) (hi : i ∈ s.erase a) : s.filter (fun j => k j < k i) =
        (s.erase a).filter (fun j => k j < k i) := by
      ext j
      simp only [mem_filter,mem_erase]
      exact ⟨fun ⟨hj,h⟩ => ⟨⟨fun he => (h.trans (hlt _ hi)).ne (congrArg _ he),hj⟩,h⟩,
        fun ⟨⟨_,hj⟩,h⟩ => ⟨hj,h⟩⟩
    have hg := ih (s.erase a) (erase_ssubset ha) (hi.mono (erase_subset _ _))
    rw [← mul_prod_erase s f ha]
    conv_rhs => rw [← add_sum_erase _ _ ha]
    rw [he]
    have hg' : (∑ i ∈ s.erase a, (f i-1)*(∏ j ∈ s with k j < k i, f j)) =
        (∏ i ∈ s.erase a, f i) - 1 := by
      rw [hg]
      exact sum_congr rfl fun i hi => by rw [hf _ hi]
    rw [hg']
    ring

variable {C : Type} {p a b v : V} {w : Wiring V} {F : Board V C} {e f : Port V}

def slots (F : Board V C) (p : V) (w : Wiring V) :=
  univ.filter (relevant F p w)
def chargeAt (F : Board V C) (p : V) (w : Wiring V) (e : Port V) :=
  if marked F p w e then 1 - Walk.speed (active F w e).card
  else 1 + (spare F p w e).card * Walk.speed (active F w e).card
def prior (F : Board V C) (p : V) (w : Wiring V) (e : Port V) :=
  (slots F p w).filter fun f => key F p w f < key F p w e
def partialWeight (F : Board V C) (p : V) (w : Wiring V) (e : Port V) :=
  ∏ f ∈ prior F p w e, chargeAt F p w f
def totalWeight (F : Board V C) (p : V) (w : Wiring V) :=
  ∏ e ∈ slots F p w, chargeAt F p w e

section
omit [DecidableEq V]

@[simp] theorem mem_slots : e ∈ slots F p w ↔ relevant F p w e := by simp [slots]

@[simp] theorem mem_prior :
    f ∈ prior F p w e ↔ relevant F p w f ∧ key F p w f < key F p w e := by simp [prior]

theorem speed_bounds (k : ℕ) : 0 ≤ Walk.speed k ∧ Walk.speed k ≤ 1 := by
  unfold Walk.speed
  split_ifs <;> norm_num

theorem charge_nn (F : Board V C) (p : V) (w : Wiring V) (e : Port V) :
    0 ≤ chargeAt F p w e := by
  unfold chargeAt
  split
  · exact sub_nonneg.mpr (speed_bounds _).2
  exact add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (speed_bounds _).1)

theorem partial_nn (F : Board V C) (p : V) (w : Wiring V) (e : Port V) :
    0 ≤ partialWeight F p w e := prod_nonneg fun _ _ => charge_nn _ _ _ _

theorem total_identity (F : Board V C) (p : V) (w : Wiring V) :
    totalWeight F p w - 1 =
      ∑ e ∈ slots F p w, (chargeAt F p w e - 1)*partialWeight F p w e :=
  ordered_product _ _ _ fun _ he _ hf => key_inj (mem_slots.mp he) (mem_slots.mp hf)

end

theorem Selection.mono (s : Selection F p w e a b) (hw : Good F w) :
    partialWeight F p w e ≤ partialWeight F p (shorten w a b) e := by
  have he (u : Wiring V) : partialWeight F p u e =
      ∏ i, if i ∈ prior F p u e then chargeAt F p u i else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]; rfl
  rw [he,he]
  apply prod_le_prod₀
  · intro i _
    split
    · exact charge_nn _ _ _ _
    exact zero_le_one
  intro i _
  by_cases hi : i ∈ prior F p w e
  · rw [ite_eq_left hi]
    obtain ⟨hf,hk⟩ := mem_prior.mp hi
    by_cases hm : marked F p w i
    · rw [chargeAt,ite_eq_left hm]
      split
      · rw [chargeAt,s.toChange.active_card]
        split
        · exact le_rfl
        have := (speed_bounds (active F w i).card).1
        linarith only [this,mul_nonneg
          (Nat.cast_nonneg (α := ℝ) (spare F p (shorten w a b) i).card) this]
      exact sub_le_self _ (speed_bounds _).1
    obtain ⟨h1,h2,h3⟩ := s.old_plain hw hf hk hm
    rw [ite_eq_left (mem_prior.mpr ⟨h1,h2⟩),chargeAt,chargeAt,ite_eq_right hm,ite_eq_right h3,
      s.toChange.active_card]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (s.toChange.spare_sub i))) (speed_bounds _).1)
  have hz : i ∉ prior F p (shorten w a b) e := by
    intro h
    obtain ⟨h1,h2⟩ := mem_prior.mp h
    exact hi (mem_prior.mpr ⟨s.live_old h1,s.old_key hw h1 h2⟩)
  rw [ite_eq_right hi,ite_eq_right hz]

end Mott.Switching
