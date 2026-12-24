module

public import Mott.Heat

/-! Green functions on adjacent particle-number sectors and the matching at time zero. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

/-- Upper-sector propagator tested on a rectangular operator at the open end. -/
def plus (N : ℕ) (g μ : ℝ) (y : Site L) (s : ℝ) : Down L N →ₗ[ℝ] ℝ where
  toFun A := (Aᵀ *ᵥ ψ L N g) ⬝ᵥ evolve L (N+1) g (E L N g + μ) s *ᵥ
    (ann N y)ᵀ *ᵥ ψ L N g
  map_add' A D := by rw [transpose_add,add_mulVec,add_dotProduct]
  map_smul' c A := by rw [transpose_smul,smul_mulVec,smul_dotProduct]; rfl

/-- Lower-sector propagator with the same sign of the chemical potential in H−μN. -/
def minus (N : ℕ) (g μ : ℝ) (y : Site L) (s : ℝ) : Down L N →ₗ[ℝ] ℝ where
  toFun A := (A *ᵥ ψ L (N+1) g) ⬝ᵥ evolve L N g (E L (N+1) g - μ) s *ᵥ
    ann N y *ᵥ ψ L (N+1) g
  map_add' A D := by rw [add_mulVec,add_dotProduct]
  map_smul' c A := by rw [smul_mulVec,smul_dotProduct]; rfl

def PosLine (f : Down L N →ₗ[ℝ] ℝ) : Prop := ∀ A D, (∀ m n, A m n ≤ D m n) → f A ≤ f D

theorem PosLine.nn {f : Down L N →ₗ[ℝ] ℝ} (h : PosLine f) {A : Down L N}
    (ha : ∀ m n, 0 ≤ A m n) : 0 ≤ f A := (map_zero f).symm.le.trans (h _ _ ha)

theorem plus_deriv (g μ : ℝ) (y : Site L) (s : ℝ) (A : Down L N) :
    HasDerivAt (fun t => plus N g μ y t A)
      (μ * plus N g μ y s A - plus N g μ y s (jump g A)) s := by
  convert dot_deriv g (E L N g + μ) s (Aᵀ *ᵥ ψ L N g) ((ann N y)ᵀ *ᵥ ψ L N g) using 1
  · rfl
  simp only [plus,LinearMap.coe_mk,AddHom.coe_mk,jump,transpose_sub,transpose_mul,
    H_symm,sub_mulVec,← mulVec_mulVec,ψ_eig,mulVec_smul,sub_dotProduct,
    smul_dotProduct,smul_eq_mul]
  ring

theorem minus_deriv (g μ : ℝ) (y : Site L) (s : ℝ) (A : Down L N) :
    HasDerivAt (fun t => minus N g μ y t A)
      (minus N g μ y s (jump g A) - μ * minus N g μ y s A) s := by
  convert dot_deriv g (E L (N+1) g - μ) s (A *ᵥ ψ L (N+1) g) (ann N y *ᵥ ψ L (N+1) g) using 1
  · rfl
  simp only [minus,LinearMap.coe_mk,AddHom.coe_mk,jump,sub_mulVec,
    ← mulVec_mulVec,ψ_eig,mulVec_smul,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

theorem product_nn {ι κ : Type} [Fintype κ] {A : Matrix ι κ ℝ} {v : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 ≤ v i) (i : ι) : 0 ≤ (A *ᵥ v) i :=
  sum_nonneg fun _ _ => mul_nonneg (hA i _) (hv _)

theorem plus_pos (N : ℕ) (g μ : ℝ) (y : Site L) {s : ℝ} (hs : 0 ≤ s) :
    PosLine (plus N g μ y s) := by
  intro A D hd
  simp only [plus,LinearMap.coe_mk,AddHom.coe_mk, mulVec_transpose,← dotProduct_mulVec]
  have hp : ∀ i, 0 ≤ (ψ L N g ᵥ* ann N y) i := by
    rw [← mulVec_transpose]
    exact product_nn (A := (ann N y)ᵀ) (fun _ _ => ann_nonneg _ _ _) (fun _ => (ψ_pos _ _).le)
  exact mat_mono (fun _ => (ψ_pos _ _).le) (product_nn (evolve_nn _ _ hs) hp) hd

theorem minus_pos (N : ℕ) (g μ : ℝ) (y : Site L) {s : ℝ} (hs : 0 ≤ s) :
    PosLine (minus N g μ y s) := by
  intro A D hd
  simp only [minus,LinearMap.coe_mk,AddHom.coe_mk]
  rw [dotProduct_comm, dotProduct_comm (D *ᵥ _)]
  exact mat_mono (product_nn (evolve_nn _ _ hs)
    (product_nn (ann_nonneg _) (fun _ => (ψ_pos _ _).le))) (fun _ => (ψ_pos _ _).le) hd

theorem plus_at_zero (N : ℕ) (g μ : ℝ) (x y : Site L) :
    plus N g μ y 0 (ann N x) = gamma N g 0 y x + sameSite x y := by
  simp only [plus,LinearMap.coe_mk,AddHom.coe_mk,evolve_zero,one_mulVec]
  rw [mulVec_transpose,← dotProduct_mulVec,mulVec_mulVec,ann_cre,add_mulVec,dotProduct_add,
    smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,ψ_unit,mul_one,gamma,avg_ψ]

theorem minus_at_zero (N : ℕ) (g μ : ℝ) (x y : Site L) :
    minus N g μ y 0 (ann N x) = gamma (N+1) g 0 x y := by
  simp only [minus,LinearMap.coe_mk,AddHom.coe_mk,evolve_zero,one_mulVec]
  rw [gamma,avg_ψ,← cre_ann,← mulVec_mulVec,dotProduct_mulVec _ (ann N x)ᵀ,← mulVec_transpose,
    transpose_transpose]

theorem plus_est {g μ b s : ℝ} (hs : 0 ≤ s) (hb : μ + b ≤ addCost L N g) (x y : Site L) :
    plus N g μ y s (ann N x) ≤ Real.exp ((-b)*s) * (rho L N + 1) := by
  have hv (z : Site L) : ((ann N z)ᵀ *ᵥ ψ L N g) ⬝ᵥ ((ann N z)ᵀ *ᵥ ψ L N g) = rho L N + 1 := by
    have hh := plus_at_zero N g μ z z
    simpa only [plus,LinearMap.coe_mk,AddHom.coe_mk,evolve_zero,one_mulVec,
      gamma_diag,sameSite,ite_true] using hh
  have h : E L N g + μ + b ≤ E L (N+1) g := by unfold addCost at hb; linarith
  refine (le_abs_self _).trans ((flow_bound hs h _ _).trans_eq ?_)
  rw [hv,hv]
  ring

theorem minus_est {g μ b s : ℝ} (hs : 0 ≤ s) (hb : addCost L N g + b ≤ μ) (x y : Site L) :
    minus N g μ y s (ann N x) ≤ Real.exp ((-b)*s) * rho L (N+1) := by
  have hv (z : Site L) : (ann N z *ᵥ ψ L (N+1) g) ⬝ᵥ (ann N z *ᵥ ψ L (N+1) g) =
      rho L (N+1) := by
    have hh := minus_at_zero N g μ z z
    simpa only [minus,LinearMap.coe_mk,AddHom.coe_mk,evolve_zero,one_mulVec,gamma_diag] using hh
  have h : E L (N+1) g - μ + b ≤ E L N g := by unfold addCost at hb; linarith
  refine (le_abs_self _).trans ((flow_bound hs h _ _).trans_eq ?_)
  rw [hv,hv]
  ring

theorem hole_exchange {x y : Site L} (hxy : x ≠ y) (N : ℕ) :
    hole (N+1) x * (ann (N+1) y)ᵀ = (ann N y)ᵀ * hole N x := by
  ext m n
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hx : occ m x = 0
  · have he : ∀ k : Fock L N, (ann N y)ᵀ m k * hole N x k n =
        (ann N y)ᵀ m k * ann N x k n := by
      intro k
      by_cases hy : y ::ₛ k = m
      · subst m
        rw [occ_cons_nat,ite_eq_right hxy,add_zero] at hx
        simp [hole,hx]
      simp [ann,hy]
    simp only [he]
    simp only [hole,of_apply,hx,ite_true]
    exact congrArg (fun A : Op L (N+1) => A m n) ((ann_cre_diff (N+1) hxy).trans
      (cre_ann N y x).symm)
  have hh (k : Fock L N) : (ann N y)ᵀ m k * hole N x k n = 0 := by
    by_cases hy : y ::ₛ k = m
    · subst m
      rw [occ_cons_nat,ite_eq_right hxy,add_zero] at hx
      simp [hole,hx]
    simp [ann,hy]
  simp only [hh]
  simp [hole,hx]

theorem join_hole (g μ : ℝ) {x y : Site L} (hxy : x ≠ y) (N : ℕ) :
    plus (N+1) g μ y 0 (hole (N+1) x) = minus N g μ y 0 (hole N x) := by
  simp only [plus,minus,LinearMap.coe_mk,AddHom.coe_mk,evolve_zero,one_mulVec]
  rw [mulVec_transpose,← dotProduct_mulVec,mulVec_mulVec,hole_exchange hxy,
    ← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose,
    dotProduct_comm]

theorem join_particle (g μ : ℝ) {x y : Site L} (hxy : x ≠ y) (N : ℕ) :
    plus (N+1) g μ y 0 (particle (N+1) x) = minus N g μ y 0 (particle N x) := by
  rw [particle,particle,map_sub,map_sub,plus_at_zero,minus_at_zero,join_hole g μ hxy,
    gamma_symm _ _ _ y x,sameSite,ite_eq_right hxy,add_zero]

end Mott
