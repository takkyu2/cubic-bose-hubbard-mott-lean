module

public import Mott.Rotation

/-! Positive color tests supported at balanced and neighboring numbers. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {ι : Type} [DecidableEq ι]

variable [Fintype ι] {n : ℕ}

def balanced (n : ℕ) (s : Finset ι) : ℝ := if s.card = n then 1 else 0

theorem balanced_eq {i j : ι} {s : Finset ι} (hi : i ∉ s) (hj : j ∉ s) (n : ℕ) :
    turn (balanced n) (flip i s) = turn (balanced n) (flip j s) := by
  by_cases he : i = j
  · rw [he]
  let perm := fun t : Finset ι => if z t i = z t j then t else both i j t
  have hp : Function.Involutive perm := by
    intro t
    by_cases ht : z t i = z t j
    · simp [perm,ht]
    · simp only [perm,ite_eq_right ht,pair_invariant he,both_both]
  refine Fintype.sum_equiv (Equiv.ofBijective perm hp.bijective) _ _ fun t => ?_
  change U (flip i s) t * balanced n t = U (flip j s) (perm t) * balanced n (perm t)
  rw [U_left,U_left,show z s i = 1 by simp [z,hi],show z s j = 1 by simp [z,hj]]
  by_cases ht : z t i = z t j
  · rw [show perm t = t by simp [perm,ht],ht]
  · have h1 : z (both i j t) j = z t i := by
      rw [both,z_flip_self,z_flip_ne _ (Ne.symm he)]
      rcases (z_ne_iff t i j).mp ht with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [z,ha,hb]
    rw [show perm t = both i j t by simp [perm,ht],h1,U_both_right,balanced,balanced,both_card ht]
    simp [z,hi,hj]

theorem balanced_recurrence (hι : Fintype.card ι = 2*n) (s : Finset ι) :
    ∑ i, z s i * turn (balanced n) (flip i s) = 0 := by
  simp only [turn,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  by_cases ht : t.card = n
  · have hh (i : ι) : z s i * (U (flip i s) t * balanced n t) =
        z t i * (parity s * U s t) := by
      rw [U_left,balanced,ite_eq_left ht]
      linear_combination (z t i * parity s * U s t) * z_sq s i
    simp only [hh,← sum_mul,z_total,hι,ht,Nat.cast_mul,Nat.cast_ofNat,sub_self,zero_mul]
  simp [balanced,ht]

theorem balanced_nn (hι : Fintype.card ι = 2*n) (s : Finset ι) :
    0 ≤ turn (balanced n) s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|⟨i,hi⟩
    · subst s
      apply sum_nonneg
      intro t _
      simp only [U,phase,chi,prod_empty,card_empty,Nat.zero_div,pow_zero,one_mul,balanced]
      split <;> norm_num
    let r := s.erase i
    have hir : i ∉ r := notMem_erase _ _
    have h := balanced_recurrence hι r
    rw [← sum_add_sum_compl r] at h
    have h1 : (∑ j ∈ r, z r j * turn (balanced n) (flip j r)) ≤ 0 := by
      apply sum_nonpos
      intro j hj
      have hsub : r.erase j ⊂ s := (erase_subset _ _).trans_ssubset (erase_ssubset hi)
      rw [z,ite_eq_left hj,flip,ite_eq_left hj,neg_one_mul]
      exact neg_nonpos.mpr (ih _ hsub)
    have he : flip i r = s := by rw [flip,ite_eq_right hir]; exact insert_erase hi
    have h2 : (∑ j ∈ rᶜ, z r j * turn (balanced n) (flip j r)) =
        (rᶜ : Finset ι).card * turn (balanced n) s := by
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun j hj => ?_
      rw [z,ite_eq_right (mem_compl.mp hj),one_mul,balanced_eq (mem_compl.mp hj) hir,he]
    have hp : (0:ℝ) < (rᶜ : Finset ι).card := by exact_mod_cast card_pos.mpr ⟨i,mem_compl.mpr hir⟩
    exact nonneg_of_mul_nonneg_right (by linarith only [h,h1,h2]) hp

def tilt (i : ι) (v : Finset ι → ℝ) (t : Finset ι) := z t i * v (flip i t)

theorem turn_tilt (i : ι) (v : Finset ι → ℝ) (s : Finset ι) :
    turn (tilt i v) s = -parity s * turn v (flip i s) := by
  rw [turn,turn,← Equiv.sum_comp (toggle i) (fun t => U s t * tilt i v t),mul_sum]
  refine sum_congr rfl fun t _ => ?_
  change U s (flip i t) * tilt i v (flip i t) = _
  rw [U_right,tilt,z_flip_self,flip_flip,U_left]
  linear_combination (z s i * z t i * U s t * v t) * parity_sq s

omit [DecidableEq ι] in
theorem exists_mask (h : n ≤ Fintype.card ι) : ∃ t : Finset ι, t.card = n := by
  let e := (Fin.castLEEmb h).trans (Fintype.equivFin ι).symm.toEmbedding
  exact ⟨univ.map e,by simp⟩

theorem balanced_zero_pos (hι : Fintype.card ι = 2*n) :
    0 < turn (ι := ι) (balanced n) ∅ := by
  have he (t : Finset ι) : U ∅ t = 1 := by simp [U,chi,phase]
  simp only [turn,he,one_mul]
  obtain ⟨t,ht⟩ := exists_mask (ι := ι) (n := n) (by omega)
  apply sum_pos' (fun i _ => by unfold balanced; split <;> norm_num)
  exact ⟨t,mem_univ _,by simp [balanced,ht]⟩

theorem overlap {p : ℝ} {w v : Finset ι → ℝ}
    (hw : ∀ s, 0 ≤ w s) (how : ∀ s, parity s ≠ p → w s = 0)
    (hp : ∀ s, parity s = p → 0 < w s)
    (hv : ∀ s, parity s = p → 0 ≤ turn v s)
    (hx : ∃ s, parity s = p ∧ 0 < turn v s) :
    ∃ t, v t ≠ 0 ∧ back w t ≠ 0 := by
  obtain ⟨s,hs,hx⟩ := hx
  have hh : 0 < ∑ u, turn v u * w u := by
    apply sum_pos' _ ⟨s,mem_univ _,mul_pos hx (hp s hs)⟩
    intro u _
    by_cases he : parity u = p
    · exact mul_nonneg (hv u he) (hw u)
    rw [how u he,mul_zero]
  rw [turn_pair] at hh
  by_contra! hn
  have he : ∑ u, v u * back w u = 0 := by
    refine sum_eq_zero fun u _ => ?_
    by_cases hu : v u = 0
    · rw [hu,zero_mul]
    rw [hn u hu,mul_zero]
  exact hh.ne he.symm

theorem hit_even (hι : Fintype.card ι = 2*n) {w : Finset ι → ℝ}
    (hw : ∀ s, 0 ≤ w s) (how : ∀ s, parity s ≠ 1 → w s = 0)
    (hp : ∀ s, parity s = 1 → 0 < w s) : ∃ t : Finset ι, t.card = n ∧ back w t ≠ 0 := by
  obtain ⟨t,ht,hv⟩ := overlap hw how hp (fun s _ => balanced_nn hι s)
    ⟨∅,by simp [parity],balanced_zero_pos hι⟩
  exact ⟨t,by by_contra he; exact ht (by simp [balanced,he]),hv⟩

theorem hit_odd (hι : Fintype.card ι = 2*n) (i : ι) {w : Finset ι → ℝ}
    (hw : ∀ s, 0 ≤ w s) (how : ∀ s, parity s ≠ -1 → w s = 0)
    (hp : ∀ s, parity s = -1 → 0 < w s) :
    ∃ t : Finset ι, (t.card = n+1 ∨ t.card+1 = n) ∧ back w t ≠ 0 := by
  have h1 : ∀ s, parity s = -1 → 0 ≤ turn (tilt i (balanced n)) s := by
    intro s hs
    rw [turn_tilt,hs,neg_neg,one_mul]
    exact balanced_nn hι _
  have hs : parity (flip i ∅) = -1 := by rw [parity_flip]; simp [parity]
  obtain ⟨t,ht,hv⟩ := overlap hw how hp h1 ⟨flip i ∅,hs,by
    rw [turn_tilt,hs,neg_neg,one_mul,flip_flip]; exact balanced_zero_pos hι⟩
  have he : (flip i t).card = n := by
    by_contra h
    exact ht (by simp [tilt,balanced,h])
  refine ⟨t,?_,hv⟩
  by_cases hi : i ∈ t
  · rw [flip,ite_eq_left hi] at he
    exact Or.inl ((card_erase_add_one hi).symm.trans (by rw [he]))
  · rw [flip,ite_eq_right hi,card_insert_of_notMem hi] at he
    exact Or.inr he

end Mott.Rep
