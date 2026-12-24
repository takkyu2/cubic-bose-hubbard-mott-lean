module

public import Mott.Strong
public import Mott.Generated.FarLow.Proof
public import Mott.Generated.FarHigh.Proof
public import Mott.Generated.Low.Proof
public import Mott.Generated.High.Proof

/-! Close the two interpolation windows with their four kernel-checked endpoints. -/

@[expose] public section
noncomputable section

namespace Mott

theorem checked_windows : Refined.Windows := by
  have h : ((321054 : ℕ)/10000 : ℝ) = Refined.G := by norm_num [Refined.G]
  have k : ((323000 : ℕ)/10000 : ℝ) = Refined.G₁ := by norm_num [Refined.G₁]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h]
    exact Walk.Plan.Grid.Low.certified
  · rw [← h]
    exact Walk.Plan.Grid.High.certified
  · rw [← k]
    exact Walk.Plan.Grid.FarLow.certified
  · rw [← k]
    exact Walk.Plan.Grid.FarHigh.certified

end Mott
