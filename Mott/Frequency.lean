module

public import Mott.TwistCost

/-! Identify the zero-frequency optical atom with the pole of the current response for all sides. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Response

variable {L N : ℕ}

open MeasureTheory

theorem two_weight (N : ℕ) (g : ℝ) (j : Axis) :
    drude 0 N g 0 j = avg g 0 (dia 0 N j) / Mott.volume 0 := by
  rw [drude_form,skew_two,zero_mulVec,zero_dotProduct,mul_zero,sub_zero]

theorem two_transform (N : ℕ) (g : ℝ) (j : Axis) (z : ℂ) :
    conductivity 0 N g 0 j z = Complex.I / z * drude 0 N g 0 j := by
  simp [conductivity,skew_two,two_weight]

theorem two_mass (N : ℕ) (g : ℝ) (j : Axis) :
    optical 0 N g 0 j = ENNReal.ofReal (drude 0 N g 0 j) • Measure.dirac 0 := by
  simp [optical,strength,skew_two,line]

theorem transform (L N : ℕ) (g : ℝ) (j : Axis) (z : ℂ) (hz : 0 < z.im) :
    conductivity L N g 0 j z =
      ∫ w, Complex.I / (z - (w:ℝ)) ∂optical L N g 0 j := by
  cases L with
  | succ k => exact BH.response_transform k N g le_rfl j z hz
  | zero =>
    rw [two_transform,two_mass,integral_smul_measure,integral_dirac,
      ENNReal.toReal_ofReal (drude_nonneg _ _ _ _),Complex.ofReal_zero,sub_zero]
    simp [Complex.real_smul,mul_comm]

theorem pole_weight (L N : ℕ) (g : ℝ) (j : Axis) :
    Tendsto (fun r : ℝ => (r:ℂ) * conductivity L N g 0 j (r * Complex.I))
      (𝓝[>] 0) (𝓝 (drude L N g 0 j : ℂ)) := by
  cases L with
  | succ k => exact BH.conductivity_limit k N g le_rfl j
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hx : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    rw [two_transform]
    field_simp

end Mott.Response
