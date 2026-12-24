module

/- Adapted for periodic cubic side lengths starting at two from cubic-bose-hubbard-bec-lean. See NOTICE. -/

public import Mott.Equilibrium
@[expose] public section
noncomputable section

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace Mott

variable {L N : ℕ}

def sameSite (x y : Site L) : ℝ := if x = y then 1 else 0

theorem same_symm (x y : Site L) : sameSite x y = sameSite y x := by
  simp only [sameSite, eq_comm]

theorem B_nonneg (X : Labels L N) (m : Fock L N) : 0 ≤ B L N X m := by
  rw [B, of_apply]
  split <;> positivity

theorem hop_nonneg (x y : Site L) (m n : Fock L N) : 0 ≤ hop N x y m n := by
  rw [hop, Matrix.mul_apply]
  refine sum_nonneg fun X _ => mul_nonneg ?_ (B_nonneg _ _)
  rw [Matrix.mul_apply]
  refine sum_nonneg fun Y _ => mul_nonneg (B_nonneg _ _) ?_
  rw [Matrix.sum_apply]
  refine sum_nonneg fun i _ => ?_
  rw [Matrix.of_apply]
  split <;> norm_num

theorem forward_nonneg (j : Axis) (m n : Fock L N) :
    0 ≤ forward L N j m n := by
  rw [forward, Matrix.sum_apply]
  exact sum_nonneg fun _ _ => hop_nonneg _ _ _ _

theorem cons_cancel (x : Site L) (m n : Fock L N) : x ::ₛ m = x ::ₛ n ↔ m = n := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  apply Sym.ext
  simpa using congrArg
    (fun s : Fock L (N+1) => (s : Multiset (Site L))) h

theorem occ_cons (x z : Site L) (m : Fock L N) :
    (occ (x ::ₛ m) z : ℝ) = occ m z + sameSite z x := by
  simp only [occ,Sym.coe_cons,Multiset.count_cons,sameSite,Nat.cast_add]
  by_cases h : z = x <;> simp [h]

theorem no_cons (x : Site L) {m : Fock L (N+1)} (h : occ m x = 0) (n : Fock L N) :
    x ::ₛ n ≠ m := by
  rintro rfl
  simp [occ] at h

theorem occ_extract (x : Site L) {m : Fock L (N+1)} (h : occ m x ≠ 0) :
    ∃ n, m = x ::ₛ n :=
  Sym.exists_cons_of_mem (Multiset.count_pos.mp (Nat.pos_of_ne_zero h))

theorem ann_cre_entry (x y : Site L) (m n : Fock L N) :
    (ann N x * (ann N y)ᵀ) m n = if y ::ₛ n = x ::ₛ m then
      Real.sqrt ((occ m x + (1:ℝ)) * (occ n y + (1:ℝ))) else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_eq_single (x ::ₛ m)]
  · simp only [ann,of_apply,transpose_apply,ite_true,mul_ite,mul_zero,Real.sqrt_mul
      (show 0 ≤ (occ m x:ℝ) + 1 by positivity)]
  intro a ha
  simp [ann,Ne.symm ha]

theorem cre_ann (N : ℕ) (x y : Site L) : (ann N x)ᵀ * ann N y = hop (N+1) x y := by
  ext m n
  by_cases h : occ m x = 0
  · rw [Matrix.mul_apply, hop_empty x y m h]
    exact sum_eq_zero fun u _ => by simp [ann,no_cons x h u]
  obtain ⟨s,rfl⟩ := occ_extract x h
  rw [Matrix.mul_apply,Fintype.sum_eq_single s]
  · by_cases hn : n = y ::ₛ s
    · rw [hn,ladder_entry]
      simp [ann,Real.sqrt_mul (show 0 ≤ (occ s x:ℝ) + 1 by positivity)]
    simp [ann,Ne.symm hn,ladder_other x y s n hn]
  intro a ha
  simp [ann,ha]

theorem occ_pos_cons {m : Fock L N} {x : Site L} (h : occ m x ≠ 0) : 0 < N := by
  rw [← occupation_sum m]
  exact (Nat.pos_of_ne_zero h).trans_le (single_le_sum (f := occ m)
    (fun _ _ => Nat.zero_le _) (mem_univ x))

theorem ann_cre_diff (N : ℕ) {x y : Site L} (hxy : x ≠ y) :
    ann N x * (ann N y)ᵀ = hop N y x := by
  ext m n
  rw [ann_cre_entry]
  by_cases h : occ m y = 0
  · have he : y ::ₛ n ≠ x ::ₛ m := by
      intro e
      have he := congrArg (fun s => (occ s y : ℝ)) e
      simp only [occ_cons,sameSite,Ne.symm hxy,h,ite_false,ite_true,Nat.cast_zero] at he
      linarith only [he,Nat.cast_nonneg (α := ℝ) (occ n y)]
    rw [ite_eq_right he, hop_empty y x m h]
  have hn := occ_pos_cons h
  cases N with
  | zero => omega
  | succ N =>
    obtain ⟨s,rfl⟩ := occ_extract _ h
    rw [Sym.cons_swap x y s]
    simp only [cons_cancel]
    by_cases en : n = x ::ₛ s
    · rw [ite_eq_left en,en,ladder_entry]
      simp only [occ_cons,sameSite,hxy,Ne.symm hxy,ite_false,add_zero]
      rw [mul_comm]
    rw [ite_eq_right en,ladder_other y x s n en]

theorem ann_cre (N : ℕ) (x y : Site L) :
    ann N x * (ann N y)ᵀ = hop N y x + sameSite x y • 1 := by
  by_cases h : x = y
  · subst y
    ext m n
    rw [ann_cre_entry, number,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases hm : m = n
    · rw [hm]
      simp [sameSite, ← sq, Real.sqrt_sq (by positivity : 0 ≤ (occ n x:ℝ) + 1)]
    simp [hm, Ne.symm hm]
  simp [ann_cre_diff _ h,sameSite,h]

theorem ann_ann (N : ℕ) (x y : Site L) :
    ann N x * ann (N+1) y = ann N y * ann (N+1) x := by
  by_cases h : x = y
  · rw [h]
  ext m n
  rw [Matrix.mul_apply, Matrix.mul_apply,Fintype.sum_eq_single (x ::ₛ m),
    Fintype.sum_eq_single (y ::ₛ m)]
  · simp only [ann,of_apply,ite_true,occ_cons,sameSite,h,Ne.symm h,ite_false,add_zero,
      Sym.cons_swap x y m]
    rw [mul_ite,mul_ite,mul_comm (Real.sqrt _),mul_zero,mul_zero]
  · intro a ha
    simp [ann, Ne.symm ha]
  intro a ha
  simp [ann, Ne.symm ha]

theorem hop_zero (x y : Site L) : hop 0 x y = 0 := by simp [hop]

theorem ann_hop (N : ℕ) (x y z : Site L) :
    ann N z * hop (N+1) x y =
      hop N x y * ann N z + sameSite z x • ann N y := by
  rw [← cre_ann,← Matrix.mul_assoc,ann_cre,Matrix.add_mul,Matrix.smul_mul, Matrix.one_mul]
  refine congrArg (· + sameSite z x • ann N y) ?_
  cases N with
  | zero => rw [hop_zero,hop_zero,Matrix.zero_mul,Matrix.zero_mul]
  | succ N =>
    rw [← cre_ann,← cre_ann,Matrix.mul_assoc,Matrix.mul_assoc,ann_ann N z y]

theorem ann_forward (N : ℕ) (j : Axis) (z : Site L) :
    ann N z * forward L (N+1) j =
      forward L N j * ann N z + ann N (z + step L j) := by
  rw [forward,forward,Matrix.mul_sum,Matrix.sum_mul]
  simp [ann_hop,sameSite,sum_add_distrib,ite_smul]

theorem ann_backward (N : ℕ) (j : Axis) (z : Site L) :
    ann N z * (forward L (N+1) j)ᵀ =
      (forward L N j)ᵀ * ann N z + ann N (z - step L j) := by
  rw [forward,forward,transpose_sum,transpose_sum, Matrix.mul_sum,Matrix.sum_mul]
  simp only [hop_transpose,ann_hop,sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_single (z-step L j)]
  · simp [sameSite]
  intro x hx
  have he : z ≠ x+step L j := fun h => hx (eq_sub_of_add_eq h.symm)
  simp [sameSite,he]

theorem ann_dia (N : ℕ) (j : Axis) (z : Site L) :
    ann N z * dia L (N+1) j =
      dia L N j * ann N z + (ann N (z + step L j) + ann N (z - step L j)) := by
  rw [dia,dia, Matrix.mul_add,Matrix.add_mul,ann_forward,ann_backward]
  abel

theorem pairs_cons (x : Site L) (m : Fock L N) :
    pairs (x ::ₛ m) = pairs m + occ m x := by
  have he (y : Site L) :
      (occ (x ::ₛ m) y:ℝ) * (occ (x ::ₛ m) y - (1:ℝ)) =
      (occ m y:ℝ) * (occ m y - (1:ℝ)) + (if y = x then (2:ℝ) * occ m y else 0) := by
    rw [occ_cons,sameSite]
    split <;> ring
  simp only [pairs,he,sum_add_distrib, sum_ite_eq', mem_univ,ite_true]
  ring

theorem ann_nonneg (x : Site L) (m : Fock L N) (n : Fock L (N+1)) :
    0 ≤ ann N x m n := by
  simp only [ann,of_apply]
  split <;> positivity

end Mott
end
