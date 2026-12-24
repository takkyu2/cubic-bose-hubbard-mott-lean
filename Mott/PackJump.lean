module

public import Mott.BasisShift

/-! Bound the physical quadratic form by the displaced one on the exact canonical domain. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {x i j : Site L} {O C A P : Finset (Site L)} {r g : ℝ}

open Bath

variable {m a : Fock L N} {v : Fock L N → ℝ} {e : Edge L}

theorem step_nn (O P : Finset (Site L)) (i : Site L) : 0 ≤ stepScale O P i := by
  unfold stepScale
  split_ifs <;> first | exact boost_nn | norm_num

theorem pack_move (hv : ∀ m, 0 ≤ v m) (A P : Finset (Site L)) (m : Fock L N) (e : Edge L) :
    Bath.jump A P m e * v (occupied m e) ≤
      stepScale (A ∪ P)ᶜ P (src e) * stepScale (A ∪ P)ᶜ P (dst e) *
      ip ((c (dst e)*b (src e)) (ket (disp A P m))) (pack A P v) := by
  by_cases h : Bath.jump A P m e = 0
  · rw [h,zero_mul,mul_apply_eq_comp]
    exact mul_nonneg (mul_nonneg (step_nn _ _ _) (step_nn _ _ _))
      (ip_nn (c_pos _ (b_pos _ (ket_nn _))) (pack_nn _ _ hv))
  have he := congrArg (fun w => ip w (pack A P v)) (jump_action h)
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,ip_ket,
    pack_at v (jump_support h).2.1] at he
  exact he.ge

theorem pack_bond (hv : ∀ m, 0 ≤ v m) (A P : Finset (Site L)) (e : Edge L) :
    ∑ m ∈ domain N A P, v m * (Bath.jump A P m e * v (occupied m e)) ≤
      bond (A ∪ P)ᶜ P (pack A P v) e := by
  rw [bond,corr_comm,← cb_ev,ip_comm,← mul_apply_eq_comp,pack_apply,mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [mul_left_comm _ (v m)]
  exact mul_le_mul_of_nonneg_left (pack_move hv A P m e) (hv m)

theorem dot_form (g : ℝ) (A P : Finset (Site L)) (v : Fock L N → ℝ) :
    v ⬝ᵥ Bath.form g A P v =
      (∑ m ∈ domain N A P, v m * ((Bath.diag g P m - E L N g - bonus g A P)*v m)) -
      ∑ e, ∑ m ∈ domain N A P, v m * (Bath.jump A P m e * v (occupied m e)) := by
  rw [dotProduct,← sum_subset (subset_univ (domain N A P)) (by
    intro m _ h
    have hm := mt mem_domain.mpr h
    simp [Bath.form,energy,Bath.jump,hm])]
  rw [sum_comm (s := univ) (t := domain N A P),← sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [Bath.form,energy,ite_eq_left (mem_domain.mp hm),mul_sub,mul_sum]

theorem pull_back (hg : 0 < g) (hd : Disjoint A P) (hn : N = sites L)
    (hv : ∀ m, 0 ≤ v m) :
    wall g⁻¹ (A ∪ P)ᶜ P (pack A P v) -
      (g⁻¹*(E L N g + bonus g A P) - Refined.u*((A ∪ P)ᶜ).card) *
        ip (pack A P v) (pack A P v) ≤ g⁻¹ * (v ⬝ᵥ Bath.form g A P v) := by
  rw [wall,pack_site hg hd hn,pack_sq,dot_form,mul_sub,sub_right_comm]
  refine sub_le_sub (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (sum_le_sum fun e _ => pack_bond hv A P e) (by positivity))
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Mott.Gas
