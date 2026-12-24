module

public import Mott.Spatial
public import Mott.Residue

/-! The particle and hole first moments add to the local double commutator. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

theorem incident_cancel (N : ℕ) (x : Site L) :
    incident (N+1) x * (ann (N+1) x)ᵀ = (ann N x)ᵀ * incident N x := by
  rw [incident,incident,Matrix.sum_mul,Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hp : x + step L i ≠ x := by simpa using step_ne_zero L i
  have hn : x - step L i ≠ x := by simpa using step_ne_zero L i
  rw [Matrix.add_mul,Matrix.mul_add,ann_cre,ann_cre,cre_ann,cre_ann]
  simp [sameSite,hp,hn]

theorem onsite_cancel (N : ℕ) (x : Site L) :
    (hop (N+1) x x * ann (N+1) x) * (ann (N+1) x)ᵀ -
      (ann N x)ᵀ * (hop N x x * ann N x) = (2:ℝ) • hop (N+1) x x := by
  have he : hop N x x * ann N x = ann N x * hop (N+1) x x - ann N x := by
    rw [ann_hop,sameSite,ite_eq_left rfl,one_smul,add_sub_cancel_right]
  rw [he,Matrix.mul_assoc,ann_cre,sameSite,ite_eq_left rfl,one_smul,Matrix.mul_add,
    Matrix.mul_one,Matrix.mul_sub,← Matrix.mul_assoc,cre_ann,two_smul]
  abel

theorem double_jump (N : ℕ) (g : ℝ) (x : Site L) :
    jump g (ann (N+1) x) * (ann (N+1) x)ᵀ - (ann N x)ᵀ * jump g (ann N x) =
      (2*g) • hop (N+1) x x := by
  rw [jump_ann,jump_ann,Matrix.sub_mul,Matrix.mul_sub,incident_cancel,sub_sub_sub_cancel_right,
    Matrix.smul_mul,Matrix.mul_smul,← smul_sub,onsite_cancel,smul_smul,mul_comm g]

def create (N : ℕ) (g : ℝ) (x : Site L) := (ann N x)ᵀ *ᵥ ψ L N g
def remove (N : ℕ) (g : ℝ) (x : Site L) := ann N x *ᵥ ψ L (N+1) g

theorem create_norm (N : ℕ) (g : ℝ) (x : Site L) :
    create N g x ⬝ᵥ create N g x = rho L N + 1 := by
  simpa only [create,plus,LinearMap.coe_mk,AddHom.coe_mk,evolve_zero,one_mulVec,
    gamma_diag,sameSite,ite_true] using plus_at_zero N g 0 x x

theorem remove_norm (N : ℕ) (g : ℝ) (x : Site L) :
    remove N g x ⬝ᵥ remove N g x = rho L (N+1) := by
  simpa only [remove,minus,LinearMap.coe_mk,AddHom.coe_mk,evolve_zero,one_mulVec,
    gamma_diag] using minus_at_zero N g 0 x x

def moment (g b : ℝ) (v : Fock L N → ℝ) := v ⬝ᵥ H L N g *ᵥ v - b * (v ⬝ᵥ v)

theorem create_moment (N : ℕ) (g : ℝ) (x : Site L) :
    moment g (E L N g) (create N g x) = avg g 0 (jump g (ann N x) * (ann N x)ᵀ) := by
  rw [avg_ψ,jump,← mulVec_mulVec,sub_mulVec,dotProduct_sub,← mulVec_mulVec,
    ← mulVec_mulVec]
  rw [dotProduct_mulVec (ψ L N g) (H L N g),← mulVec_transpose,H_symm,ψ_eig,smul_dotProduct,
    smul_eq_mul]
  simp only [moment,create,mulVec_transpose,← dotProduct_mulVec]

theorem remove_moment (N : ℕ) (g : ℝ) (x : Site L) :
    moment g (E L (N+1) g) (remove N g x) = -avg g 0 ((ann N x)ᵀ * jump g (ann N x)) := by
  rw [avg_ψ,jump,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose,
    sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,ψ_eig,mulVec_smul,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,neg_sub]
  rfl

theorem moment_sum (N : ℕ) (g μ : ℝ) (x : Site L) :
    moment g (E L (N+1) g + μ) (create (N+1) g x) +
      moment g (E L (N+1) g - μ) (remove N g x) =
        2*g*rho L (N+1) - μ := by
  have h : moment g (E L (N+1) g) (create (N+1) g x) +
      moment g (E L (N+1) g) (remove N g x) = 2*g*rho L (N+1) := by
    rw [create_moment,remove_moment,← sub_eq_add_neg,← avg_sub,double_jump,avg_smul,
      ← gamma,gamma_diag]
  simp only [moment,create_norm,remove_norm] at h ⊢
  linarith only [h]

theorem Interior.moment_le {g μ b : ℝ} (h : Interior L N g μ b) (x : Site L) :
    moment g (E L (N+1) g+μ) (create (N+1) g x) ≤ 2*g := by
  have hr : rho L (N+1) = 1 := by rw [h.filling,rho_one]
  have hh := h.left
  rw [addCost] at hh
  have he : E L (N+1) g-μ ≤ E L N g := by linarith only [hh,h.nonneg]
  have h0 : 0 ≤ moment g (E L (N+1) g-μ) (remove N g x) :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right he (norm_sq_nonneg _)).trans (rayleigh _ _))
  have hs := moment_sum N g μ x
  rw [hr] at hs
  linarith only [hs,h0,h.pos]

theorem moment_diag (g b : ℝ) (v : Fock L N → ℝ) :
    moment g b v = ∑ i, (energies L N g i - b) * (((modes L N g)ᵀ *ᵥ v) i)^2 := by
  rw [moment,spectral,diagonal_form,← parseval g v,Finset.mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (sub_mul _ _ _).symm

theorem resolvent_diag (g b δ : ℝ) (v w : Fock L N → ℝ) :
    v ⬝ᵥ resolvent L N g b δ *ᵥ w =
      ∑ i, (energies L N g i-b+δ)⁻¹ *
        (((modes L N g)ᵀ *ᵥ v) i * ((modes L N g)ᵀ *ᵥ w) i) := by
  rw [resolvent,frame,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose,dotProduct]
  exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

theorem cauchy_mass {D t : ℝ} (hd : 0 ≤ D) (ht : 0 < t) (v w : ℝ) :
    2*t*(v*w) ≤ 2*t*(t*((D+t)⁻¹*(v*w))) + D*v^2 + D*w^2 := by
  have hp : 0 < D+t := by positivity
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg hd ht.le) (sq_nonneg (v-w)),
    mul_nonneg (sq_nonneg D) (add_nonneg (sq_nonneg v) (sq_nonneg w))]

theorem mass_form {g b t : ℝ} (hb : b ≤ E L N g) (ht : 0 < t) (v w : Fock L N → ℝ) :
    2*t*(v ⬝ᵥ w) ≤ 2*t*(t*(v ⬝ᵥ resolvent L N g b t *ᵥ w)) +
      moment g b v + moment g b w := by
  have he : v ⬝ᵥ w = ∑ i, (((modes L N g)ᵀ *ᵥ v) i * ((modes L N g)ᵀ *ᵥ w) i) := by
    change _ = ((modes L N g)ᵀ *ᵥ v) ⬝ᵥ ((modes L N g)ᵀ *ᵥ w)
    rw [mulVec_transpose,← dotProduct_mulVec,mulVec_mulVec,
      modes_right,one_mulVec]
  rw [he,resolvent_diag,moment_diag,moment_diag,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => cauchy_mass (sub_nonneg.mpr (hb.trans (E_le _ _ _ i))) ht _ _

def integrated (N : ℕ) (g μ t : ℝ) (x y : Site L) :=
  create N g x ⬝ᵥ resolvent L (N+1) g (E L N g + μ) t *ᵥ create N g y

theorem Interior.equal_mass {g μ b : ℝ} (h : Interior L N g μ b) {t : ℝ} (ht : 0 < t)
    (x y : Site L) :
    gamma (N+1) g 0 x y ≤ t * integrated (N+1) g μ t x y + 2*g/t := by
  have hp := h.right
  rw [addCost] at hp
  have hm : E L (N+1) g+μ ≤ E L (N+1+1) g := by linarith only [hp,h.nonneg]
  have hc : create (N+1) g x ⬝ᵥ create (N+1) g y =
      gamma (N+1) g 0 x y + sameSite x y := by
    simpa only [create,plus,LinearMap.coe_mk,AddHom.coe_mk,evolve_zero,one_mulVec,
      gamma_symm (N+1) g 0 y x] using plus_at_zero (N+1) g μ x y
  have hi := mass_form hm ht (create (N+1) g x) (create (N+1) g y)
  rw [hc] at hi
  have hs : 0 ≤ sameSite x y := by unfold sameSite; split <;> norm_num
  unfold integrated
  field_simp
  linarith only [hi,h.moment_le x,h.moment_le y,mul_nonneg ht.le hs]

theorem Interior.from_integral {g μ b K r : ℝ} (h : Interior L N g μ b) (hr : 0 < r)
    (x y : Site L) (hi : ∀ t : ℝ, 0 < t → integrated (N+1) g μ t x y ≤ K * r^distance x y) :
    0 ≤ gamma (N+1) g 0 x y ∧ gamma (N+1) g 0 x y ≤ (K+2*g)*Real.sqrt r ^ distance x y := by
  have hu : 0 < Real.sqrt r ^ distance x y := by positivity
  have ht := inv_pos.mpr hu
  refine ⟨by rw [← minus_at_zero N g μ x y]; exact
    (minus_pos N g μ y le_rfl).nn (ann_nonneg x),?_⟩
  apply le_trans (h.equal_mass ht x y)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hi _ ht) ht.le) le_rfl)
  rw [show r ^ distance x y = (Real.sqrt r ^ distance x y)^2 by
    rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt hr.le]]
  exact le_of_eq (by field_simp)

end Mott
