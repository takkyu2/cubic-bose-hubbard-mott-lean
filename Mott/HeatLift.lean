module

public import Mott.Inner
public import Mott.Greens

/-! Odd-sector evolution intertwines with the tensor product of the two heat kernels. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

section
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem thermal_eigen {K : SqR ι} (h : K.IsHermitian)
    {v : ι → ℝ} {e : ℝ} (hv : K *ᵥ v = e • v) (s : ℝ) :
    thermal K s *ᵥ v = weight e s • v := by
  let Q : Matrix ι ι ℝ := h.eigenvectorUnitary
  let d := h.eigenvalues
  have hl : Qᵀ * Q = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.eigenvectorUnitary.property.1
  have hr : Q * Qᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.eigenvectorUnitary.property.2
  have hs : K = Q * diagonal d * Qᵀ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.spectral_theorem
  have hv' := congrArg (fun u => Qᵀ *ᵥ u) hv
  rw [hs,← mulVec_mulVec,← mulVec_mulVec,mulVec_mulVec,hl,one_mulVec,mulVec_smul] at hv'
  have hf : diagonal (fun i => Real.exp (-s * d i)) *ᵥ Qᵀ *ᵥ v = weight e s • (Qᵀ *ᵥ v) := by
    funext i
    have he := congrFun hv' i
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at he ⊢
    by_cases hz : (Qᵀ *ᵥ v) i = 0
    · simp [hz]
    rw [mul_right_cancel₀ hz he,weight]
  rw [thermal,hs,exp_spectral Q hl,← mulVec_mulVec,← mulVec_mulVec,hf,mulVec_smul,
    mulVec_mulVec,hr,one_mulVec]

theorem thermal_nn {K : SqR ι} (h : AtZero (fun v => K *ᵥ v))
    {s : ℝ} (hs : 0 ≤ s) (i k : ι) : 0 ≤ thermal K s i k := by
  have : Nonempty ι := ⟨i⟩
  apply thermal_nonneg _ hs
  intro a b he
  have hh := h (Pi.single b 1) (by intro j; by_cases hj : j = b <;> simp [hj]) a
    (by simp [he])
  simpa only [mulVec_single_one,col_apply] using hh

end

theorem heat_eigen {u : Fock L n → ℝ} {a : ℝ} (hu : H L n g *ᵥ u = a • u) (s : ℝ) :
    heat L n g s *ᵥ u = weight a s • u := by
  have he := thermal_eigen (H_hermitian _ _ _) hu s
  rw [thermal,spectral,exp_spectral _ (modes_left _ _ _)] at he
  exact he

theorem eigen_lift {u : Fock L n → ℝ} {v : Fock L m → ℝ} {a b : ℝ}
    (hu : H L n g *ᵥ u = a • u) (hv : H L m g *ᵥ v = b • v) :
    block L M (-1) g (lift M u v) = (a+b) • lift M u v := by
  have he := tensor_parity_eig (M := M) (-1) hu hv
  simp only [neg_one_smul,← sub_eq_add_neg] at he
  apply cut_eigen (alt_parity u v)
  rw [← rot_old,alt,he,rot_smul]

theorem piece_plus (u v : Fock L n → ℝ) (X : Labels L M) (t : Mask M) :
    piece (u+v) X t = piece u X t + piece v X t := by
  by_cases h : t.card = n <;> simp [piece,h,mulVec_add]

theorem piece_scale (c : ℝ) (u : Fock L n → ℝ) (X : Labels L M) (t : Mask M) :
    piece (c • u) X t = c * piece u X t := by
  by_cases h : t.card = n <;> simp [piece,h,mulVec_smul]

def lifting (M : ℕ) :
    (Fock L n → ℝ) →ₗ[ℝ] (Fock L m → ℝ) →ₗ[ℝ] (Part L M (-1) → ℝ) where
  toFun u :=
    { toFun := lift M u
      map_add' := by
        intro v w; funext a
        simp only [lift,cut,rot,turn,alt,Pi.sub_apply,tensor,piece_plus,Pi.add_apply,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      map_smul' := by
        intro c v; funext a
        simp only [lift,cut,rot,turn,alt,Pi.sub_apply,tensor,piece_scale,RingHom.id_apply,
          Pi.smul_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  map_add' := by
    intro u w; apply LinearMap.ext; intro v; funext a
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,lift,cut,rot,turn,alt,
      Pi.sub_apply,tensor,piece_plus,Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  map_smul' := by
    intro c u; apply LinearMap.ext; intro v; funext a
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,lift,cut,rot,turn,alt,
      Pi.sub_apply,tensor,piece_scale,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem expansion (g : ℝ) (u : Fock L n → ℝ) :
    (∑ i, ((modes L n g)ᵀ *ᵥ u) i • mode g i) = u := by
  have he : modes L n g *ᵥ (modes L n g)ᵀ *ᵥ u = u := by
    rw [mulVec_mulVec,modes_right,one_mulVec]
  refine Eq.trans ?_ he
  funext j
  simp [Finset.sum_apply,mode,mulVec,dotProduct,mul_comm]

variable {K : SqR (Part L M (-1))}

theorem thermal_lift (hk : K.IsHermitian) (hb : ∀ v, block L M (-1) g v = K *ᵥ v)
    (s : ℝ) (u : Fock L n → ℝ) (v : Fock L m → ℝ) :
    thermal K s *ᵥ lift M u v = lift M (heat L n g s *ᵥ u) (heat L m g s *ᵥ v) := by
  change thermal K s *ᵥ lifting M u v = lifting M (heat L n g s *ᵥ u) (heat L m g s *ᵥ v)
  rw [← expansion g u,← expansion g v]
  simp only [mulVec_sum,map_sum,LinearMap.sum_apply,mulVec_smul,map_smul,LinearMap.smul_apply,
    Finset.smul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have he := eigen_lift (M := M) (mode_eigen g i) (mode_eigen g j)
  rw [hb] at he
  have ht : thermal K s *ᵥ lifting M (mode g i) (mode g j) =
      weight (energies L n g i + energies L m g j) s • lifting M (mode g i) (mode g j) :=
    thermal_eigen hk he s
  rw [ht,heat_eigen (mode_eigen g i),heat_eigen (mode_eigen g j)]
  simp only [map_smul,LinearMap.smul_apply,weight,mul_add,Real.exp_add,smul_smul]
  congr 1
  ring

theorem joint_shift (hk : K.IsHermitian) (hb : ∀ v, block L M (-1) g v = K *ᵥ v)
    (s a b e : ℝ) (he : e = a + b) (u : Fock L n → ℝ) (v : Fock L m → ℝ) :
    (Real.exp (e*s) • thermal K s) *ᵥ lift M u v =
      lift M (evolve L n g a s *ᵥ u) (evolve L m g b s *ᵥ v) := by
  rw [smul_mulVec,thermal_lift hk hb,evolve,evolve,smul_mulVec,smul_mulVec,he,add_mul,Real.exp_add]
  change _ = lifting M (_ • _) (_ • _)
  rw [map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm (Real.exp (b*s))]
  rfl

theorem evolve_ψ (L n : ℕ) (g s : ℝ) : evolve L n g (E L n g) s *ᵥ ψ L n g = ψ L n g := by
  rw [evolve,smul_mulVec,heat_eigen (ψ_eig _ _ _),smul_smul,weight,← Real.exp_add,
    show E L n g * s + -s * E L n g = 0 by ring,Real.exp_zero,one_smul]

end Mott.Rep
