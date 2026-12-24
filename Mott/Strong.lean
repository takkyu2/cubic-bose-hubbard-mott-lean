module

public import Mott.Background
public import Mott.Uniform

/-! Consequences of the four finite window certificates. No assumption on any spectrum. -/

@[expose] public section
noncomputable section

open Classical Matrix Filter Topology

namespace Mott.Refined.Windows

variable (hw : Windows)
include hw

/-- Volume-uniform Mott plateau for all `U / t ≥ 1547 / 50`: a single closed chemical-potential
interval `[a, b] ⊂ (0, g)` of width strictly exceeding `123181 / 10⁶` lies strictly inside the
charge and neutral gaps at every periodic box of side length `L + 2 ≥ 2` and minimizes the grand
energy against every nonnegative total particle number. -/
theorem mott_plateau (t U : ℝ) (ht : 0 < t) (hg : 1547/50 ≤ U/t) :
    let g := U/t
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < g ∧ 123181/10^6 < b-a ∧ ∀ L : ℕ,
      b-a < charge L g ∧ charge L g < neutral L g ∧
      t*(123181/10^6) < t*charge L g ∧ t*charge L g < t*neutral L g ∧
      (∀ k : ℕ, (a+b)/2*((k:ℝ)-sites L) + (b-a)/2*|(k:ℝ)-sites L| ≤
        E L k g - E L (sites L) g) ∧
      ∀ m ∈ Set.Icc a b, ∀ k : ℕ, k ≠ sites L →
        E L (sites L) g - m * sites L < E L k g - m * k := by
  intro g
  obtain ⟨_,_,h⟩ := Gas.of_windows hw
  obtain ⟨ha,hab,hbc,hc⟩ := R8_interior (g := g) hg
  refine ⟨left g,right g,ha,hab.trans hbc,hc,R8_width g,?_⟩
  intro L
  have hn := neutral_strict L (gm_pos.trans_le (show gm ≤ g from hg))
  have hwid : right g-left g < charge L g :=
    (lt_add_of_pos_right _ (mul_pos (by norm_num : (0:ℝ)<2) (h.positive L hg))).trans_le
      (plateau_charge (StripBound.buffered hg L))
  exact ⟨hwid,hn,mul_lt_mul_of_pos_left ((R8_width g).trans hwid) ht,
    mul_lt_mul_of_pos_left hn ht,(h.gaps hg L).2.2,fun _ hm => h.endpoints hg L hm⟩

/-- Coupling- and volume-uniform exponential spatial decay of the zero-temperature one-body
density matrix across the entire half-line `g ≥ 1547 / 50`, together with vanishing condensate
fraction and Drude weight even along arbitrary box-dependent sequences `g L ≥ 1547 / 50` and
axes `j L`. -/
theorem mott_clustering :
    (∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ g : ℝ, 1547/50 ≤ g → ∀ L,
      (∀ x y : Site L, 0 ≤ gamma (sites L) g 0 x y ∧
        gamma (sites L) g 0 x y ≤ C * r^(∑ j, min (x j-y j).val (y j-x j).val)) ∧
      q L (sites L) g 0 ≤ C * (2/(1-r))^3 / volume L) ∧
    ∀ (g : ℕ → ℝ), (∀ L, 1547/50 ≤ g L) → ∀ j : ℕ → Axis,
      Tendsto (fun L => q L (sites L) (g L) 0) atTop (𝓝 0) ∧
      Tendsto (fun L => drude L (sites L) (g L) 0 (j L)) atTop (𝓝 0) := by
  obtain ⟨_,hk,h⟩ := Gas.of_windows hw
  exact ⟨h.uniform hk,h.uniform_limits hk⟩

/-- Zero-temperature insulating response for all `U / t ≥ 1547 / 50`: vanishing condensate
fraction, physical stiffness, and Drude weight, existence of a vaguely convergent subsequence of
optical measures, and an open optical gap `(-123181 / 10⁶, 123181 / 10⁶)` in every vague limit. -/
theorem mott_response {t U : ℝ} (ht : 0 < t) (hg : 1547/50 ≤ U/t) (j : ℕ → Axis) :
    let g := U/t
    let δ : ℝ := 123181/10^6
    let μ := fun L => optical L (sites L) g 0 (j L)
    (∀ L, 0 ≤ drude L (sites L) g 0 (j L) ∧
      drude L (sites L) g 0 (j L) = stiffness L (sites L) t U 0 (j L) / t ∧
      μ L {0} = ENNReal.ofReal (drude L (sites L) g 0 (j L)) ∧ μ L Set.univ ≤ 2) ∧
    Tendsto (fun L => q L (sites L) g 0) atTop (𝓝 0) ∧
    Tendsto (fun L => stiffness L (sites L) t U 0 (j L)) atTop (𝓝 0) ∧
    Tendsto (fun L => drude L (sites L) g 0 (j L)) atTop (𝓝 0) ∧
    (∃ ν : MeasureTheory.FiniteMeasure ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Spectra.Converges (μ ∘ φ) ν) ∧
    ∀ (ν : MeasureTheory.FiniteMeasure ℝ) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      Spectra.Converges (μ ∘ φ) ν → (ν : MeasureTheory.Measure ℝ) (Set.Ioo (-δ) δ) = 0 := by
  obtain ⟨_,hk,h⟩ := Gas.of_windows hw
  exact ⟨fun _ => ⟨Response.drude_nonneg _ _ _ _,ground_optical _ _ ht _ _,
    Response.optical_atom _ _ _ _,Response.optical_bound _ _ _⟩,
    h.no_q hk hg,h.stiffness_limit hk ht hg j,h.drude_limit hk hg j,h.optical_gap hk hg j⟩

/-- Zero-temperature unit-filling phase transition across the common boxes of side length
`L + 3`: weak coupling `0 < U / t ≤ 2⁻²⁶` exhibits uniform condensation and stiffness, strong
coupling `U / t ≥ 1547 / 50` is insulating, and the lower limit of the condensate fraction fails
to be real-analytic at some point in `[2⁻²⁶, 1547 / 50]`. Neither uniqueness of the critical
point nor nonanalyticity of the fixed-density energy is asserted. -/
theorem unit_filling_transition :
    (∀ (L : ℕ) (t U : ℝ), 0 < t → 0 < U/t → U/t ≤ 1/2^26 →
      let n := sites (L+1)
      4/5 ≤ q (L+1) n (U/t) 0 ∧ (∀ x y : Site (L+1), 3/5 ≤ gamma n (U/t) 0 x y) ∧
      ∀ j, 8/5 ≤ stiffness (L+1) n t U 0 j / t ∧
        stiffness (L+1) n t U 0 j / t = drude (L+1) n (U/t) 0 j ∧
        drude (L+1) n (U/t) 0 j ≤ 2) ∧
    (∀ (t U : ℝ), 0 < t → 1547/50 ≤ U/t → ∀ j : ℕ → Axis,
      Tendsto (fun L => q (L+1) (sites (L+1)) (U/t) 0) atTop (𝓝 0) ∧
      Tendsto (fun L => stiffness (L+1) (sites (L+1)) t U 0 (j L)) atTop (𝓝 0) ∧
      Tendsto (fun L => drude (L+1) (sites (L+1)) (U/t) 0 (j L)) atTop (𝓝 0)) ∧
    ∃ c ∈ Set.Icc (1/2^26) (1547/50),
      ¬ AnalyticAt ℝ (fun g => liminf (fun L : ℕ => q (L+1) (sites (L+1)) g 0) atTop) c := by
  obtain ⟨_,hk,h⟩ := Gas.of_windows hw
  refine ⟨weak_zero,?_,h.change hk⟩
  intro t U ht hg j
  let k := fun L : ℕ => j (L-1)
  have hd := (h.drude_limit hk hg k).comp (tendsto_add_atTop_nat 1)
  have hs := (h.stiffness_limit hk ht hg k).comp (tendsto_add_atTop_nat 1)
  exact ⟨(h.no_q hk hg).comp (tendsto_add_atTop_nat 1),
    by simpa only [Function.comp_def,k,Nat.add_sub_cancel] using hs,
    by simpa only [Function.comp_def,k,Nat.add_sub_cancel] using hd⟩

end Mott.Refined.Windows
