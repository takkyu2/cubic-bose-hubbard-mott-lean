module

import Solution

/-!
# Quantitative endpoint margin in the full Fock-space gap inequality

Trimming each edge of the certified interval `[left g, right g]` inward by half
the excess width yields a closed subinterval of exact width `123181 / 10⁶` on
which the grand-canonical excitation margin remains strictly above
`d = 0.0000022858140544` uniformly in volume for all particle numbers and all
normalized complex superpositions. This post-build corollary imports the full
`Solution` (including the four window certificates) and is not imported by
either `Challenge` or `Solution`.
-/

open Mott Mott.Refined

private theorem endpoint_check {g : ℝ} (hg : 1547/50 ≤ g) :
    let d : ℝ := 0.0000022858140544
    let a := left g + d
    let b := right g - d
    0 < a ∧ b < g ∧ a < b ∧ b - a = 123181/10^6 ∧
    ∀ L, 0.1231855716281088 < charge L g ∧ charge L g < neutral L g ∧
      ∀ m ∈ Set.Icc a b,
        d < Full.margin L g m ∧
        (∀ k : ℕ, E L (sites L) g - m * sites L + d * |(k:ℝ)-sites L| ≤ E L k g - m*k) ∧
        (∀ (z : (k : ℕ) → Fock L k → ℂ) e,
          HasSum (fun k => Full.weight (z k)) 1 →
          HasSum (fun k => Full.form g m (z k)) e →
          E L (sites L) g - m * sites L + d * (1-Full.proj g (z (sites L))) ≤ e) := by
  intro d a b
  have hg₀ : gm ≤ g := hg
  obtain ⟨_,_,h⟩ := Gas.of_windows checked_windows
  have hp := gm_pos.trans_le hg₀
  have hd : 0 < d := by norm_num [d]
  have hw : right g - left g = 0.1231855716281088 := by
    dsimp only [right, left, total, xhi, xlo, excess, mix, blend, u, slack,
      gm, ap, ah, θ, ℓ, p, G, G₁, X, Y, cA, cP]
    ring
  have hwidth : b - a = 123181/10^6 := by
    dsimp only [a,b,d]
    linarith only [hw]
  obtain ⟨ha,_,_,hb⟩ := R8_interior hg₀
  refine ⟨add_pos ha hd, (sub_lt_self _ hd).trans hb, ?_, hwidth, ?_⟩
  · linarith only [hwidth]
  intro L
  have hc := h.positive L hg₀
  refine ⟨?_, neutral_strict L hp, ?_⟩
  · linarith only [hw,hc,plateau_charge (StripBound.buffered hg₀ L)]
  intro m hm
  have hl : left g + d ≤ m := hm.1
  have hr : m ≤ right g - d := hm.2
  have hmar : d < Full.margin L g m := by
    rw [Full.margin_eq,lt_min_iff]
    rw [corridor,lt_min_iff] at hc
    constructor <;> linarith only [hl,hr,hc.1,hc.2]
  refine ⟨hmar, ?_, ?_⟩
  · intro k
    let w := (k:ℝ)-sites L
    have hm' : |m-(left g+right g)/2| ≤ (right g-left g)/2-d := by
      rw [abs_le]
      constructor
      · linear_combination hl
      · linear_combination hr
    have hmul := mul_le_mul_of_nonneg_right hm' (abs_nonneg w)
    rw [← abs_mul] at hmul
    have hh := (le_abs_self _).trans hmul
    dsimp only [w] at hh
    have hpl := (h.gaps hg₀ L).2.2 k
    linear_combination hh + hpl
  intro z e hn he
  have hz := sub_nonneg.mpr (Full.proj_bounds g hn).2
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hmar.le hz) _).trans
    (Full.lower hp (hd.trans hmar).le z hn he)

#print axioms endpoint_check
