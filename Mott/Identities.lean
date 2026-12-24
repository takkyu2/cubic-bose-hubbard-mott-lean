module

public import Mott.Frequency
public import Mott.DominantMode

/-! Normalization checks for the two observables, at every positive particle number and every side. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

/-- Properties of the zero-temperature one-body density matrix for every `N > 0`: positive
semidefiniteness, trace `N`, strict entrywise positivity, and maximality of the constant mode
over all complex single-particle wavefunctions. -/
theorem condensate_mode (L N : ℕ) (hn : 0 < N) (g : ℝ) :
    let Γ := Matrix.of (gamma (L := L) N g 0)
    let u := fun _ : Site L => (Real.sqrt (volume L))⁻¹
    Γ.PosSemidef ∧ Γ.trace = N ∧ (∀ x y, 0 < Γ x y) ∧ q L N g 0 ∈ Set.Icc 0 1 ∧
    u ⬝ᵥ u = 1 ∧ Γ *ᵥ u = (q L N g 0 * N) • u ∧
    ∀ w : Site L → ℂ, (star w ⬝ᵥ Γ.map Complex.ofReal *ᵥ w).re ≤
      q L N g 0 * N * (star w ⬝ᵥ w).re := by
  exact ⟨gamma_psd _ _ _ _,gamma_trace _ _ _ _,gamma_positive hn g,q_bounds L hn _ _,
    (q_constant_mode L N g 0).1,constant_eigenvector L N g,one_body_complex hn g⟩

/-- Exact finite-volume linear-response identities at zero temperature for every `N > 0`:
strict positivity of the Peierls twist curvature and Drude atom, equality `D = Υ / t`,
the Cauchy representation of the complex conductivity, and the imaginary-axis pole limit. -/
theorem finite_optics (L N : ℕ) (hn : 0 < N) (t U : ℝ) (ht : 0 < t) (j : Axis) :
    let g := U/t
    let F := freePhysical L N t U 0 j
    let D := drude L N g 0 j
    let μ := optical L N g 0 j
    HasDerivAt F 0 0 ∧ HasDerivAt (deriv F) (t * D * volume L / (L+2:ℝ)^2) 0 ∧
    0 < stiffness L N t U 0 j ∧ 0 < D ∧ D = stiffness L N t U 0 j / t ∧
    μ {0} = ENNReal.ofReal D ∧
    (∀ z : ℂ, 0 < z.im → conductivity L N g 0 j z = ∫ w, Complex.I / (z - w) ∂μ) ∧
    Tendsto (fun r : ℝ => (r:ℂ) * conductivity L N g 0 j (r * Complex.I))
      (𝓝[>] 0) (𝓝 (D:ℂ)) := by
  obtain ⟨hd,he⟩ := physical_derivs L N t U le_rfl j
  refine ⟨hd,?_,Response.stiffness_pos _ hn ht _ _,Response.drude_pos _ hn _ _,
    ground_optical _ _ ht _ _,Response.optical_atom _ _ _ _,Response.transform _ _ _ _,
    Response.pole_weight _ _ _ _⟩
  rw [ground_optical _ _ ht,stiffness_eq _ _ ht _ le_rfl,mul_assoc t,
    div_mul_cancel₀ _ (volume_pos L).ne']
  exact he

end Mott
