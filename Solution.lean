module

public import Mott.Consequences
public import Mott.Chronicle
public import Mott.Erasure
public import Mott.Comparison
public import Mott.Strong
public import Mott.PlainLimit
public import Mott.Identities
public import Mott.GrandGap
public import Mott.BridgeDP
public import Mott.Bundle
public import Mott.Threshold

@[expose] public section
noncomputable section

open Classical Matrix Filter Topology

namespace Mott

/-- Characterization of the exact `N`-particle bosonic sector without any local occupation cutoff,
including both directed bond labels at side length `2`, the physical Hamiltonian and ladder
operators, and the unique strictly positive normalized zero-temperature ground state. -/
theorem sector_model (L N : ℕ) (t U : ℝ) (ht : 0 < t) :
    (∀ f : Site L → ℕ, (∃ m : Fock L N, occ m = f) ↔ ∑ x, f x = N) ∧
    (∀ (m : Fock L N) x, occ m x ≤ N) ∧ (∀ x : Site L, ∃ m : Fock L N, occ m x = N) ∧
    (∀ j, step L j ≠ 0) ∧ (∀ (x : Site 0) j, x + step 0 j = x - step 0 j) ∧
    physical L N t U = -(t • ∑ j, dia L N j) +
      diagonal (fun m => U/2 * ∑ x, (occ m x : ℝ)*(occ m x - (1:ℝ))) ∧
    (∀ x y : Site L, (ann N x)ᵀ * ann N y = hop (N+1) x y) ∧
    ∃ v : Fock L N → ℝ, H L N (U/t) *ᵥ v = E L N (U/t) • v ∧
      v ⬝ᵥ v = 1 ∧ (∀ m, 0 < v m) ∧
      (∀ w, H L N (U/t) *ᵥ w = E L N (U/t) • w → ∃ r : ℝ, w = r • v) ∧
      ∀ m n, state L N (U/t) 0 m n = v m * v n := by
  refine ⟨fun f => exact_sector f N,occ_bound,all_on_one_site N,step_ne_zero L,
    double_edge,?_, cre_ann N,ψ L N (U/t),ψ_properties L N (U/t)⟩
  rw [physical,H,smul_sub,sub_eq_add_neg,add_comm]
  congr 1
  ext m n
  by_cases he : m = n
  · subst n
    rw [Matrix.smul_apply,diagonal_apply_eq,diagonal_apply_eq,smul_eq_mul,pairs]
    field_simp
  simp [he]

/-- Quadratic addition-cost bound in every particle-number sector for all `g ≥ 6`; whenever
`g > 6 (3 + 2 √2)`, this excludes a nonempty open interval around `(g - 6) / 2`. -/
theorem line_exclusion (L N : ℕ) {g : ℝ} (hg : 6 ≤ g) :
    g^2 - 36*g + 36 ≤ (2 * addCost L N g - (g-6))^2 := forbidden L N hg

/-- Enumeration-free Mott plateau at unit filling for `U / t > 6 (3 + 2 √2)`, establishing the
explicit gap bound `√(g² - 36 g + 36)` and strict grand-canonical minimality against every
nonnegative total particle number. -/
theorem unbounded_plateau (L : ℕ) (t U : ℝ) (ht : 0 < t) (hg : 6*(3+2*Real.sqrt 2) < U/t) :
    let g := U/t
    let b := Real.sqrt (g^2-36*g+36)
    let μ := (g-6)/2
    0 < b ∧ b ≤ charge L g ∧ t*b ≤ t*charge L g ∧
    (∀ k : ℕ, μ*((k:ℝ)-sites L) + b/2 * |(k:ℝ)-sites L| ≤ E L k g - E L (sites L) g) ∧
    ∀ m, |m-μ| < b/2 → ∀ k : ℕ, k ≠ sites L →
      E L (sites L) g - m * sites L < E L k g - m * k := by
  have h : threshold < U/t := hg
  obtain ⟨hp,hb,_,hall⟩ := Bath.Plain.L12 L h
  exact ⟨hp,hb,mul_le_mul_of_nonneg_left hb ht.le,hall,fun _ hm => plateau_unique hall hm⟩

/-- Exact finite-volume gap inequalities for all `g > 0`: strict monotonicity of the addition
costs, strict positivity of the charge gap, strict dominance of the neutral gap over the charge
gap, attainment of the first excited level, and the exact all-sector grand-canonical plateau. -/
theorem exact_gaps (L : ℕ) {g : ℝ} (hg : 0 < g) :
    let n := sites L
    let μ := (addCost L (n-1) g + addCost L n g)/2
    StrictMono (fun k => addCost L k g) ∧
    0 < charge L g ∧ charge L g < neutral L g ∧
    (∃ i, E L n g < energies L n g i ∧ neutral L g = energies L n g i - E L n g ∧
      ∀ j, E L n g < energies L n g j → energies L n g i ≤ energies L n g j) ∧
    (∀ k : ℕ, μ*((k:ℝ)-n) + charge L g/2 * |(k:ℝ)-n| ≤ E L k g - E L n g) ∧
    ∀ m, |m-μ| < charge L g/2 → ∀ k : ℕ, k ≠ n →
      E L n g - m * n < E L k g - m * k := by
  exact ⟨addCost_mono L hg,charge_pos L hg,neutral_strict L hg,neutral_attained L g,
    full_plateau L hg,fun _ hm => plateau_unique (full_plateau L hg) hm⟩

/-- Uniform exponential spatial decay of the zero-temperature one-body density matrix in periodic
graph distance and `O(V⁻¹)` vanishing of the condensate fraction for `g > 6 (3 + 2 √2)`. -/
theorem spatial_decay {g : ℝ} (hg : 6*(3+2*Real.sqrt 2) < g) :
    let μ := (g-6)/2
    let r := 12/(g-μ) + 6/μ
    0 < r ∧ r < 1 ∧
    (∀ L (x y : Site L), 0 ≤ gamma (sites L) g 0 x y ∧
      gamma (sites L) g 0 x y ≤ r^(∑ j, min (x j-y j).val (y j-x j).val) * 2) ∧
    (∀ L, q L (sites L) g 0 ≤ (2/(1-r))^3 * 2 / volume L) ∧
    Tendsto (fun L => q L (sites L) g 0) atTop (𝓝 0) := by
  exact ⟨ratio_pos hg,ratio_lt hg,fun _ => Bath.Plain.spatial hg,
    Bath.Plain.fraction hg,Bath.Plain.no_order hg⟩

/-- Zero-temperature unit-filling comparison across all periodic boxes of side length `L + 3`,
showing persistent order and stiffness for `0 < U / t ≤ 2⁻²⁶` and proving that the lower limit
of the condensate fraction fails to be real-analytic at some point in `[2⁻²⁶, 6 (3 + 2 √2)]`. -/
theorem phase_separation :
    (∀ (L : ℕ) (t U : ℝ), 0 < t → 0 < U/t → U/t ≤ 1/2^26 →
      let n := sites (L+1)
      4/5 ≤ q (L+1) n (U/t) 0 ∧ (∀ x y : Site (L+1), 3/5 ≤ gamma n (U/t) 0 x y) ∧
      ∀ j, 8/5 ≤ stiffness (L+1) n t U 0 j / t ∧
        stiffness (L+1) n t U 0 j / t = drude (L+1) n (U/t) 0 j ∧
        drude (L+1) n (U/t) 0 j ≤ 2) ∧
    ∃ c ∈ Set.Icc (1/2^26) (6*(3+2*Real.sqrt 2)),
      ¬ AnalyticAt ℝ (fun g => liminf (fun L : ℕ => q (L+1) (sites (L+1)) g 0) atTop) c := ⟨weak_zero,fraction_change⟩

/-- Zero-temperature insulating optical response for `U / t > 6 (3 + 2 √2)`: vanishing physical
stiffness and Drude weight, existence of a vaguely convergent subsequence of optical measures,
and absence of optical mass inside `(-δ, δ)` for every vague subsequential limit. -/
theorem insulating_response {t U : ℝ} (ht : 0 < t) (hg : 6*(3+2*Real.sqrt 2) < U/t)
    (j : ℕ → Axis) :
    let g := U/t
    let δ := Real.sqrt (g^2-36*g+36)
    let μ := fun L => optical L (sites L) g 0 (j L)
    (∀ L, 0 ≤ drude L (sites L) g 0 (j L) ∧
      drude L (sites L) g 0 (j L) = stiffness L (sites L) t U 0 (j L) / t ∧
      μ L {0} = ENNReal.ofReal (drude L (sites L) g 0 (j L)) ∧ μ L Set.univ ≤ 2) ∧
    Tendsto (fun L => stiffness L (sites L) t U 0 (j L)) atTop (𝓝 0) ∧
    Tendsto (fun L => drude L (sites L) g 0 (j L)) atTop (𝓝 0) ∧
    (∃ ν : MeasureTheory.FiniteMeasure ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Spectra.Converges (μ ∘ φ) ν) ∧
    ∀ (ν : MeasureTheory.FiniteMeasure ℝ) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      Spectra.Converges (μ ∘ φ) ν → (ν : MeasureTheory.Measure ℝ) (Set.Ioo (-δ) δ) = 0 := by
  have h : threshold < U/t := hg
  have hd := Bath.Plain.drude_zero h j
  refine ⟨fun L => ⟨Response.drude_nonneg _ _ _ _,ground_optical _ _ ht _ _,
    Response.optical_atom _ _ _ _,Response.optical_bound _ _ _⟩,
    Bath.Plain.stiffness_zero ht h j,hd,Response.optical_limit (δ := width (U/t)) ?_ j hd⟩
  intro L
  obtain ⟨_,hc,hn,_⟩ := Bath.Plain.L12 L h
  exact hc.trans hn.le

/-- Zero-temperature conducting optical response on the weak-coupling side `0 < g ≤ 2⁻²⁶`:
existence of a vaguely convergent subsequence of optical measures and persistence of a
zero-frequency Drude atom of weight at least `8 / 5` in every vague limit. -/
theorem conducting_response {g : ℝ} (hg : 0 < g) (hs : g ≤ 1/2^26) (j : ℕ → Axis) :
    let μ := fun L => optical (L+1) (sites (L+1)) g 0 (j L)
    (∃ ν : MeasureTheory.FiniteMeasure ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Spectra.Converges (μ ∘ φ) ν) ∧
    ∀ (ν : MeasureTheory.FiniteMeasure ℝ) (φ : ℕ → ℕ), Spectra.Converges (μ ∘ φ) ν →
      ENNReal.ofReal (8/5) ≤ (ν : MeasureTheory.Measure ℝ) {0} := by
  intro μ
  have hm (L : ℕ) : μ L Set.univ ≤ 2 := Response.optical_bound _ _ _
  have ha (L : ℕ) : ENNReal.ofReal (8/5) ≤ μ L {0} := by
    unfold μ
    rw [Response.optical_atom]
    apply ENNReal.ofReal_le_ofReal
    have hw := (weak_zero L 1 g one_pos (by simpa using hg) (by simpa only [div_one] using hs)).2.2 (j L)
    simpa only [div_one] using hw.1.trans_eq hw.2.1
  obtain ⟨ν,φ,hφ,hv,-⟩ := BH.Spectra.subsequence hm ha
  exact ⟨⟨ν,φ,hφ,hv⟩,fun P σ h => BH.Spectra.survives (fun i => hm (σ i)) (fun i => ha (σ i)) P h⟩

/-! ## Sharp strong-coupling threshold `g ≥ 1547 / 50` -/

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
        E L (sites L) g - m * sites L < E L k g - m * k :=
  Refined.Windows.mott_plateau checked_windows t U ht hg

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
      Tendsto (fun L => drude L (sites L) (g L) 0 (j L)) atTop (𝓝 0) :=
  Refined.Windows.mott_clustering checked_windows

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
      Spectra.Converges (μ ∘ φ) ν → (ν : MeasureTheory.Measure ℝ) (Set.Ioo (-δ) δ) = 0 :=
  Refined.Windows.mott_response checked_windows ht hg j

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
      ¬ AnalyticAt ℝ (fun g => liminf (fun L : ℕ => q (L+1) (sites (L+1)) g 0) atTop) c :=
  Refined.Windows.unit_filling_transition checked_windows

end Mott
