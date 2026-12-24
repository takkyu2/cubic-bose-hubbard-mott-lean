module

public import Mott.Plateau

/-! Scalar comparison on the two open half-lines. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

section

variable {f d : ℝ → ℝ} {a b M : ℝ}

/-- Forward comparison with a constant source. -/
theorem flow_forward (hd : ∀ s, HasDerivAt f (d s) s)
    (hi : ∀ s, 0 ≤ s → d s ≤ a*(b-f s)) (h0 : f 0 ≤ b) :
    ∀ s, 0 ≤ s → f s ≤ b := by
  let F := fun s => Real.exp (a*s)*(f s-b)
  have hF (s : ℝ) : HasDerivAt F
      (Real.exp (a*s)*(a*(f s-b)+d s)) s := by
    convert (((hasDerivAt_id' s).const_mul a).exp).mul ((hd s).sub_const b) using 1
    ring
  have hf : AntitoneOn F (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun s _ => (hF s).continuousAt.continuousWithinAt)
      (fun s _ => (hF s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hF s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith only [hi s (interior_subset hs)])
  intro s hs
  have h : F s ≤ 0 := (hf le_rfl hs hs).trans (by simpa [F] using sub_nonpos.mpr h0)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (Real.exp_pos _))

/-- The backward characteristic receives its boundary condition from boundedness.
No time-periodic trace is being assumed. -/
theorem flow_backward (ha : 0 < a) (hd : ∀ s, HasDerivAt f (d s) s)
    (hi : ∀ s, 0 ≤ s → a*(f s-b) ≤ d s) (hb : ∀ s, 0 ≤ s → f s ≤ M) :
    ∀ s, 0 ≤ s → f s ≤ b := by
  let F := fun s => Real.exp ((-a)*s)*(f s-b)
  have hF (s : ℝ) : HasDerivAt F
      (Real.exp ((-a)*s)*(d s-a*(f s-b))) s := by
    convert (((hasDerivAt_id' s).const_mul (-a)).exp).mul ((hd s).sub_const b) using 1
    ring
  have hf : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun s _ => (hF s).continuousAt.continuousWithinAt)
      (fun s _ => (hF s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hF s).deriv]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hi s (interior_subset hs)))
  intro s hs
  have ht : Tendsto (fun t : ℝ => Real.exp ((-a)*t)*(M-b)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))).mul_const (M-b)
  have he : F s ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop s] with t ht'
    exact (hf hs (hs.trans ht') ht').trans
      (mul_le_mul_of_nonneg_left (sub_le_sub (hb t (hs.trans ht')) le_rfl) (Real.exp_pos _).le)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right he (Real.exp_pos _))

end

end Mott
