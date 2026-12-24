module

public import Mott.Color

/-! Orthogonality, parity and the exact two-copy interaction in the rotated basis. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {ι : Type} [DecidableEq ι]

variable [Fintype ι]

def turn (v : Finset ι → ℝ) (s : Finset ι) := ∑ t, U s t * v t
def back (v : Finset ι → ℝ) (t : Finset ι) := ∑ s, U s t * v s

def complement : Equiv.Perm (Finset ι) where
  toFun t := tᶜ
  invFun t := tᶜ
  left_inv := compl_compl
  right_inv := compl_compl

theorem compl_sum (f : Finset ι → ℝ) : ∑ s, f sᶜ = ∑ s, f s := Equiv.sum_comp complement f

theorem turn_ne {s : Finset ι} {v : Finset ι → ℝ} {p : ℝ}
    (hv : ∀ t, v tᶜ = p * v t) (hp : parity s ≠ p) : turn v s = 0 := by
  apply (mul_eq_zero.mp (show (parity s-p)*turn v s = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hp)
  rw [sub_mul,turn,mul_sum]
  conv_lhs =>
    lhs
    arg 2
    ext t
    rw [← mul_assoc,← U_compl]
  rw [← compl_sum (fun t => U s tᶜ * v t)]
  simp only [compl_compl,hv,mul_left_comm (U _ _) p,← mul_sum,sub_self]

theorem z_separates {s t : Finset ι} (h : s ≠ t) : ∃ i, z s i * z t i = -1 := by
  by_contra! hn
  apply h
  ext i
  specialize hn i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> norm_num [z,hs,ht] at *

theorem row_ortho (s t : Finset ι) :
    ∑ u, U s u * U t u = if s = t then (Fintype.card (Finset ι) : ℝ) else 0 := by
  by_cases h : s = t
  · subst t; simp only [← sq,U_sq,ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
  obtain ⟨i,hi⟩ := z_separates h
  have he := Equiv.sum_comp (toggle i) (fun u => U s u * U t u)
  have hf (u : Finset ι) : U s (toggle i u) * U t (toggle i u) = -(U s u * U t u) := by
    change U s (flip i u) * U t (flip i u) = _
    rw [U_right,U_right,mul_mul_mul_comm,hi,neg_one_mul]
  rw [ite_eq_right h]
  simp only [hf,sum_neg_distrib] at he
  linarith only [he]

theorem col_ortho (s t : Finset ι) :
    ∑ u, U u s * U u t = if s = t then (Fintype.card (Finset ι) : ℝ) else 0 := by
  have h (u : Finset ι) : U u s * U u t = phase s * phase t * (U s u * U t u) := by
    simp only [U,chi_symm u s,chi_symm u t]
    calc
      _ = phase u ^ 2 * (chi s u * chi t u) := by ring
      _ = phase s ^ 2 * phase t ^ 2 * (chi s u * chi t u) := by simp
      _ = _ := by ring
  simp_rw [h,← mul_sum,row_ortho]
  split
  · subst t; rw [← sq,phase_sq,one_mul]
  · simp

theorem back_turn (v : Finset ι → ℝ) (t : Finset ι) :
    back (turn v) t = Fintype.card (Finset ι) * v t := by
  simp only [turn,back,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,col_ortho,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem turn_back (v : Finset ι → ℝ) (t : Finset ι) :
    turn (back v) t = Fintype.card (Finset ι) * v t := by
  simp only [turn,back,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,row_ortho,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem turn_pair (v w : Finset ι → ℝ) :
    ∑ s, turn v s * w s = ∑ s, v s * back w s := by
  simp only [turn,back,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem turn_dot (v w : Finset ι → ℝ) :
    ∑ s, turn v s * turn w s = Fintype.card (Finset ι) * ∑ s, v s * w s := by
  rw [turn_pair]
  simp only [back_turn,mul_sum,mul_left_comm]

theorem turn_injective : Function.Injective (turn (ι := ι)) := by
  intro u v h
  funext t
  exact mul_left_cancel₀ (by positivity : (Fintype.card (Finset ι) : ℝ) ≠ 0)
    (by rw [← back_turn,← back_turn,h])

theorem turn_zero (s : Finset ι) : turn 0 s = 0 := by simp [turn]

/-- The unlike-color exchange is zero for equal colors. Its subtraction from
the identity realizes the onsite interaction on symmetric labeled tensors. -/
def exchange (i j : ι) (v : Finset ι → ℝ) (t : Finset ι) :=
  if z t i = z t j then 0 else v (both i j t)

omit [Fintype ι] in
theorem pair_invariant {i j : ι} (h : i ≠ j) (t : Finset ι) :
    z (both i j t) i = z (both i j t) j ↔ z t i = z t j := by
  rw [both,z_flip_self,z_flip_ne _ h,z_flip_self,z_flip_ne _ h.symm,neg_inj]

omit [Fintype ι] in
theorem diff_factor (i j : ι) (t : Finset ι) :
    (if z t i = z t j then (0:ℝ) else 1) = (1-z t i*z t j)/2 := by
  by_cases hi : i ∈ t <;> by_cases hj : j ∈ t <;> norm_num [z,hi,hj]

theorem exchange_turn {i j : ι} (h : i ≠ j) (v : Finset ι → ℝ) (s : Finset ι) :
    turn (exchange i j v) s = (z s i*z s j * turn v s + turn v (both i j s))/2 := by
  unfold turn
  rw [← Equiv.sum_comp (togglePair i j) (fun t => U s t * exchange i j v t),
    mul_sum,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun t _ => ?_
  change U s (both i j t) * exchange i j v (both i j t) = _
  have he : exchange i j v (both i j t) = ((1-z t i*z t j)/2)*v t := by
    simp only [exchange,pair_invariant h,both_both,← diff_factor,ite_mul,zero_mul,one_mul]
  rw [he,U_both_left h,U_both_right]
  ring

end Mott.Rep
