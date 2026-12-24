module

public import Mott.Optical

/-! A positive sum of squares for finite-volume stiffness, including the multigraph at side two. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Response

variable {L N : ℕ}

def adjustment (p v : Fock L N → ℝ) := fun m => v m ^ 2 / p m

def cost (p v : Fock L N → ℝ) (j : Axis) (d : ℝ) :=
  ∑ m, ∑ n, forward L N j m n * p m * p n * (d + v m/p m - v n/p n)^2

theorem cost_nn (p v : Fock L N → ℝ) (hp : ∀ m, 0 < p m) (j : Axis) (d : ℝ) :
    0 ≤ cost p v j d :=
  sum_nonneg fun m _ => sum_nonneg fun n _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (forward_nonneg j m n) (hp _).le) (hp _).le)
      (sq_nonneg _)

/-- One particle can wind around each cycle while every other particle
is kept fixed. At a maximum of the potential, one step has cost at least one
before multiplication by its strictly positive weight. -/
theorem cost_pos (p v : Fock L (N+1) → ℝ) (hp : ∀ m, 0 < p m) (j : Axis) :
    0 < cost p v j 1 := by
  let a : Fock L N := pack (fun _ => 0)
  obtain ⟨x,_,hx⟩ := exists_max_image (univ : Finset (Site L))
    (fun y => v (y ::ₛ a) / p (y ::ₛ a)) univ_nonempty
  let y := x + step L j
  have hu : 0 < forward L (N+1) j (x ::ₛ a) (y ::ₛ a) := by
    rw [forward,Matrix.sum_apply]
    refine sum_pos' (fun _ _ => hop_nonneg _ _ _ _) ⟨x,mem_univ _,?_⟩
    unfold y
    rw [ladder_entry]
    positivity
  have he : 0 < 1 + v (x ::ₛ a)/p (x ::ₛ a) - v (y ::ₛ a)/p (y ::ₛ a) := by
    linarith only [hx y (mem_univ _)]
  have ht (m n : Fock L (N+1)) :
      0 ≤ forward L (N+1) j m n * p m * p n * (1 + v m/p m - v n/p n)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (forward_nonneg j m n) (hp _).le) (hp _).le)
      (sq_nonneg _)
  refine sum_pos' (fun m _ => sum_nonneg fun n _ => ht m n) ⟨x ::ₛ a,mem_univ _,?_⟩
  exact sum_pos' (fun n _ => ht _ n)
    ⟨y ::ₛ a,mem_univ _,mul_pos (mul_pos (mul_pos hu (hp _)) (hp _)) (pow_pos he _)⟩

theorem swap_forward (p v : Fock L N → ℝ) (j : Axis) :
    v ⬝ᵥ (forward L N j)ᵀ *ᵥ p = p ⬝ᵥ forward L N j *ᵥ v := by
  rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose,dotProduct_comm]

theorem cost_expand (p v : Fock L N → ℝ) (hp : ∀ m, 0 < p m) (j : Axis) (d : ℝ) :
    cost p v j d =
      d^2 / 2 * (p ⬝ᵥ dia L N j *ᵥ p) - 2*d * (v ⬝ᵥ skew L N j *ᵥ p)
      + (adjustment p v ⬝ᵥ dia L N j *ᵥ p) - (v ⬝ᵥ dia L N j *ᵥ v) := by
  simp only [dia,skew,add_mulVec,sub_mulVec,dotProduct_add,dotProduct_sub,swap_forward]
  simp only [cost,dotProduct,mulVec,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  have hm := hp m
  have hn := hp n
  unfold adjustment
  field_simp
  ring

theorem ground_transform (g : ℝ) (v : Fock L N → ℝ) :
    (adjustment (ψ L N g) v ⬝ᵥ (∑ j, dia L N j) *ᵥ ψ L N g) -
      (v ⬝ᵥ (∑ j, dia L N j) *ᵥ v) = v ⬝ᵥ (H L N g *ᵥ v - E L N g • v) := by
  have he := ψ_eig L N g
  rw [H,sub_mulVec,sub_eq_iff_eq_add',eq_comm,← eq_sub_iff_add_eq] at he
  rw [he,H,sub_mulVec]
  simp only [dotProduct,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec_diagonal,
    ← sum_sub_distrib,adjustment]
  refine sum_congr rfl fun m _ => ?_
  have hm := ψ_pos g m
  field_simp
  ring

theorem full_cost (g : ℝ) (v : Fock L N → ℝ) (j : Axis) :
    (∑ k, cost (ψ L N g) v k (if k = j then 1 else 0)) =
    (ψ L N g ⬝ᵥ dia L N j *ᵥ ψ L N g)/2 - 2 * (v ⬝ᵥ skew L N j *ᵥ ψ L N g)
      + v ⬝ᵥ (H L N g *ᵥ v - E L N g • v) := by
  rw [← ground_transform,← add_sub_assoc]
  simp only [cost_expand _ _ (ψ_pos g),sum_sub_distrib,sum_add_distrib,
    sum_mulVec,dotProduct_sum,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),
    ite_div,zero_div,ite_mul,mul_ite,zero_mul,mul_zero,sum_ite_eq',mem_univ,ite_true]
  ring

/-- A current has zero overlap with the ground state, so the reduced inverse
provides the corrector that makes the squares equal to the Drude weight. -/
theorem dirichlet (L N : ℕ) (g : ℝ) (j : Axis) :
    let p := ψ L N g
    let v := red L N g *ᵥ skew L N j *ᵥ p
    drude L N g 0 j = 2 * (∑ k, cost p v k (if k = j then 1 else 0)) / volume L := by
  intro p v
  have hz : p ⬝ᵥ skew L N j *ᵥ p = 0 := by linarith only [skew_pair j p p]
  have he : H L N g *ᵥ v - E L N g • v = skew L N j *ᵥ p := red_eq hz
  rw [drude_form,avg_ψ,full_cost g,he,dotProduct_comm v]
  unfold v p
  ring

theorem drude_pos (L : ℕ) {N : ℕ} (hn : 0 < N) (g : ℝ) (j : Axis) :
    0 < drude L N g 0 j := by
  cases N with
  | zero => exact False.elim (Nat.lt_irrefl _ hn)
  | succ n =>
    rw [dirichlet]
    apply div_pos (mul_pos (by norm_num : (0:ℝ)<2) _) (volume_pos _)
    refine sum_pos' (fun k _ => cost_nn _ _ (ψ_pos _) _ _) ⟨j,mem_univ _,?_⟩
    rw [ite_eq_left rfl]
    exact cost_pos _ _ (ψ_pos _) _

theorem stiffness_pos (L : ℕ) {N : ℕ} (hn : 0 < N) {t : ℝ} (ht : 0 < t) (U : ℝ) (j : Axis) :
    0 < stiffness L N t U 0 j := by
  have h := drude_pos L hn (U/t) j
  rw [ground_optical _ _ ht] at h
  simpa only [zero_mul] using (lt_div_iff₀ ht).mp h

end Mott.Response
