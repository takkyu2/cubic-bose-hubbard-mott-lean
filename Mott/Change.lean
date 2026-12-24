module

public import Mott.Spatial
public import BH.Weak

/-! Comparison at zero temperature on the same integer sides and the same filling. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

/-- The same sector at side L+3 is definitionally the one used in the canonical proof. -/
theorem same_box (L N : ℕ) (g : ℝ) :
    H (L+1) N g = BH.H L N g ∧ state (L+1) N g 0 = BH.state L N g 0 ∧
    q (L+1) N g 0 = BH.q L N g 0 ∧
    (∀ x y : Site (L+1), gamma N g 0 x y = BH.gamma N g 0 x y) ∧
    ∀ j, drude (L+1) N g 0 j = BH.drude L N g 0 j ∧
      optical (L+1) N g 0 j = BH.optical L N g 0 j :=
  ⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem weak_zero (L : ℕ) (t U : ℝ) (ht : 0 < t) (hg : 0 < U/t) (hs : U/t ≤ 1/2^26) :
    let n := sites (L+1)
    4/5 ≤ q (L+1) n (U/t) 0 ∧ (∀ x y : Site (L+1), 3/5 ≤ gamma n (U/t) 0 x y) ∧
    ∀ j, 8/5 ≤ stiffness (L+1) n t U 0 j / t ∧
      stiffness (L+1) n t U 0 j / t = drude (L+1) n (U/t) 0 j ∧ drude (L+1) n (U/t) 0 j ≤ 2 := by
  let n := sites (L+1)
  have hr : BH.rho L n = 1 := BH.rho_unit L
  have hw := BH.uniform_order L n t U 0 ht (by rw [hr]; norm_num) (by rw [hr]; norm_num)
    hg hs le_rfl (by rw [hr]; positivity)
  rw [hr] at hw
  simp only [mul_one] at hw
  refine ⟨hw.1, hw.2.1, fun j => ?_⟩
  rw [← ground_optical _ _ ht]
  exact ⟨(hw.2.2 j).1.trans (hw.2.2 j).2.1,rfl,(hw.2.2 j).2.2⟩

def fraction (g : ℝ) :=
  liminf (fun L : ℕ => q (L+1) (sites (L+1)) g 0) atTop

theorem weak_fraction {g : ℝ} (hg : 0 < g) (hs : g ≤ 1/2^26) : 4/5 ≤ fraction g := by
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le _ (x := 1) fun L =>
    (q_bounds _ (sites_pos _) g 0).2) (Eventually.of_forall fun L => ?_)
  simpa only [div_one] using (weak_zero L 1 g one_pos (by simpa using hg) (by simpa only [div_one] using hs)).1

theorem strong_fraction {g : ℝ} (hg : threshold < g) : fraction g = 0 :=
  ((no_condensate_L12 hg).comp (tendsto_add_atTop_nat 1)).liminf_eq

/-- No assumptions about existence of limits or monotonicity at intermediate coupling. -/
theorem change_indicator {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (ha : 0 < f a) (hb : ∀ g, b < g → f g = 0) :
    ∃ c ∈ Set.Icc a b, ¬ AnalyticAt ℝ f c := by
  by_contra! hc
  have hf : AnalyticOnNhd ℝ f (Set.Icc a b) := hc
  have hi : ∃ᶠ x in 𝓝[≠] b, f x = (fun _ => (0 : ℝ)) x := by
    have hz : ∀ᶠ x in 𝓝[>] b, f x = 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hb x hx
    exact hz.frequently.filter_mono (nhdsWithin_mono b
      (show Set.Ioi b ⊆ {b}ᶜ from fun _ h => ne_of_gt h))
  have hz := hf.eqOn_of_preconnected_of_frequently_eq (g := fun _ => (0:ℝ))
    (fun _ _ => analyticAt_const) isPreconnected_Icc (Set.right_mem_Icc.mpr hab) hi
  exact ha.ne' (hz (Set.left_mem_Icc.mpr hab))

theorem fraction_change :
    ∃ c ∈ Set.Icc (1/2^26) threshold, ¬ AnalyticAt ℝ fraction c :=
  change_indicator ((by norm_num : (1:ℝ)/2^26 ≤ 18).trans threshold_gt.le) fraction
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<4/5) (weak_fraction (by norm_num) le_rfl))
    (fun _ => strong_fraction)

end Mott
