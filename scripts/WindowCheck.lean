module

import Mott.Rates

/-!
Verifies the exact rational width and affine shift of the chemical-potential
interval used in `Refined.Windows.mott_plateau`, independently of the open-line
bound and the four finite-window certificates.
-/

open Mott.Refined

private theorem interval_values (g : ℝ) :
    let s : ℝ := 34332295169665617 / 86275184450000000
    let a : ℝ := 854010465267924982011 / 69711687500000000000
    left g = a + s * (g - 1547/50) ∧
      right g = a + s * (g - 1547/50) + 0.1231855716281088 ∧
      right g - left g - 123181/10^6 = 178579223 / 39062500000000 := by
  dsimp only [right, left, total, xhi, xlo, excess, mix, blend, u, slack,
    gm, ap, ah, θ, ℓ, p, G, G₁, X, Y, cA, cP]
  constructor
  · ring
  constructor <;> ring

#print axioms interval_values
