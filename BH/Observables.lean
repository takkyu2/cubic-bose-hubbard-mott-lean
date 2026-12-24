module

public import BH.Winding

/-!
# Optical weights, model fidelity and thermodynamic limits
-/

@[expose] public section
noncomputable section

/-!
## The optical measure, its Cauchy transform and its exact atom at zero frequency
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

open MeasureTheory

variable {g T : ℝ}

theorem stiffness_nonneg (L N : ℕ) {t : ℝ} (ht : 0 < t) (U : ℝ) (hT : 0 ≤ T) (j : Axis) :
    0 ≤ stiffness L N t U T j / t := by
  rw [stiffness_eq _ _ ht _ hT]
  exact div_nonneg (static_nonneg _ _ _ hT _) (volume_pos _).le

theorem drude_nonneg (L N : ℕ) (g : ℝ) (hT : 0 ≤ T) (j : Axis) :
    0 ≤ drude L N g T j := by
  simpa only [div_one] using (stiffness_nonneg L N one_pos g hT j).trans
    (optical_chain L N one_pos g hT j).1

theorem strength_nonneg (g : ℝ) (hT : 0 ≤ T) (j : Axis) (i k : Fock L N) :
    0 ≤ strength g T j i k :=
  div_nonneg (line_nonneg _ hT _ _ _) (volume_pos _).le

theorem strength_zero {i k : Fock L N} (h : transition g i k = 0) (T : ℝ) (j : Axis) :
    strength g T j i k = 0 := by
  rw [strength,line,ite_eq_left (sub_eq_zero.mp h).symm,zero_div]

theorem oscillator_sum (L N : ℕ) (g T : ℝ) (j : Axis) :
    drude L N g T j + ∑ i : Fock L N, ∑ k, strength g T j i k =
    avg g T (dia L N j) / volume L := by
  simp only [drude,strength,← sum_div,← add_div,sub_add_cancel]

end

section

open MeasureTheory

variable {g T : ℝ}

theorem optical_atom (L N : ℕ) (g T : ℝ) (j : Axis) :
    optical L N g T j {0} = ENNReal.ofReal (drude L N g T j) := by
  rw [optical,_root_.add_apply,_root_.smul_apply,Measure.dirac_apply_of_mem
    (Set.mem_singleton _),smul_eq_mul,mul_one]
  refine Eq.trans (congrArg (_ + ·) ?_) (add_zero _)
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro k _
  by_cases h : transition g i k = 0
  · rw [strength_zero h,ENNReal.ofReal_zero,zero_mul]
  simp [h]

theorem optical_mass (L N : ℕ) (g : ℝ) (hT : 0 ≤ T) (j : Axis) :
    optical L N g T j Set.univ = ENNReal.ofReal (avg g T (dia L N j) / volume L) := by
  rw [← oscillator_sum,ENNReal.ofReal_add (drude_nonneg _ _ _ hT _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => strength_nonneg _ hT _ _ _)]
  simp only [optical,_root_.add_apply,_root_.smul_apply,_root_.sum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => strength_nonneg _ hT _ _ _)]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => (ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => strength_nonneg _ hT _ _ _)).symm)

theorem optical_bound (L N : ℕ) (g : ℝ) (hT : 0 ≤ T) (j : Axis) :
    optical L N g T j Set.univ ≤ ENNReal.ofReal (2*rho L N) := by
  rw [optical_mass _ _ _ hT,rho,← mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (dia_le _ _ _ _ _) (volume_pos _).le)

end

section

open MeasureTheory

variable {g T : ℝ}

theorem optical_integral (L N : ℕ) (g : ℝ) (hT : 0 ≤ T) (j : Axis) (f : ℝ → ℂ) :
    (∫ w, f w ∂optical L N g T j) =
      ↑(drude L N g T j) * f 0 +
        ∑ i : Fock L N, ∑ k, ↑(strength g T j i k) * f (transition g i k) := by
  have hm (r x : ℝ) : Integrable f (ENNReal.ofReal r • Measure.dirac x) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hu (i : Fock L N) : Integrable f
      (∑ k, ENNReal.ofReal (strength g T j i k) • Measure.dirac (transition g i k)) :=
    integrable_finsetSum_measure.mpr fun _ _ => hm _ _
  rw [optical,integral_add_measure (hm _ _)
    (integrable_finsetSum_measure.mpr fun i _ => hu i),integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal (drude_nonneg _ _ _ hT _),Complex.real_smul,
    integral_finsetSum_measure (fun i _ => hu i)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum_measure (fun k _ => hm _ _)]
  apply sum_congr rfl
  intro k _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (strength_nonneg _ hT _ _ _),
    Complex.real_smul]

theorem strength_identity (g T : ℝ) (j : Axis) (i k : Fock L N) :
    strength g T j i k * transition g i k =
      (prob (energies L N g) T i - prob (energies L N g) T k) *
        (((modes L N g)ᵀ * skew L N j * modes L N g) i k)^2 / volume L := by
  unfold strength line transition
  split
  next h =>
    have he : prob (energies L N g) T i = prob (energies L N g) T k := by
      simp only [prob,factor,h]
    simp [he]
  next h =>
    have hz := sub_ne_zero.mpr (Ne.symm h)
    have hv := volume_pos L
    field_simp

end

section

open MeasureTheory

variable {g T : ℝ}

theorem upper_half_ne {z : ℂ} (hz : 0 < z.im) (a : ℝ) : z - a ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h,Complex.ofReal_im] at hz
  exact lt_irrefl _ hz

theorem response_transform (L N : ℕ) (g : ℝ) (hT : 0 ≤ T) (j : Axis)
    (z : ℂ) (hz : 0 < z.im) :
    conductivity L N g T j z = ∫ w, Complex.I / (z-w) ∂optical L N g T j := by
  have h₀ : z ≠ 0 := by simpa using upper_half_ne hz 0
  rw [optical_integral _ _ _ hT,conductivity]
  simp only [← strength_identity,← oscillator_sum,Complex.ofReal_sum,Complex.ofReal_add,
    Complex.ofReal_zero,sub_zero]
  rw [add_assoc,mul_add,mul_comm _ (↑(drude L N g T j) : ℂ)]
  congr 1
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [Complex.ofReal_mul]
  have h₁ := upper_half_ne hz (transition g i k)
  field_simp
  ring

end

section

open MeasureTheory

variable {g T : ℝ}

theorem conductivity_limit (L N : ℕ) (g : ℝ) (hT : 0 ≤ T) (j : Axis) :
    Tendsto (fun r : ℝ => (r : ℂ) * conductivity L N g T j (r * Complex.I))
      (𝓝[>] 0) (𝓝 (drude L N g T j : ℂ)) := by
  let f (i k : Fock L N) (r : ℝ) : ℂ :=
    (r : ℂ) * (↑(strength g T j i k) * (Complex.I / (r * Complex.I - transition g i k)))
  have he (i k) : ContinuousAt (f i k) 0 := by
    by_cases hc : transition g i k = 0
    · simp only [f,strength_zero hc,Complex.ofReal_zero,zero_mul,mul_zero]
      exact continuousAt_const
    have hu : ((↑(0:ℝ) : ℂ) * Complex.I - transition g i k) ≠ 0 := by simp [hc]
    unfold f
    fun_prop
  let F (r : ℝ) := ↑(drude L N g T j) + ∑ i, ∑ k, f i k r
  have hF : ContinuousAt F 0 :=
    tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun k _ => (he i k).tendsto)
  have hh := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) hF.tendsto
  rw [show F 0 = ↑(drude L N g T j) by simp [F,f]] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  rw [response_transform _ _ _ hT _ _ (by simpa using hp),optical_integral _ _ _ hT]
  simp only [F,f,Complex.ofReal_zero,sub_zero,mul_add,mul_sum]
  have hn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  congr 1
  field_simp

end

end BH

end

/-!
## Optical limit points and persistence of the Drude atom at unit filling
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

open MeasureTheory

namespace Spectra

def extended (f : CompactlySupportedContinuousMap ℝ ℝ) (x : EReal) :=
  (Set.range Real.toEReal).indicator (fun y : EReal => f y.toReal) x

theorem extended_at (f : CompactlySupportedContinuousMap ℝ ℝ) (x : ℝ) :
    extended f x = f x := by
  rw [extended,Set.indicator_of_mem (Set.mem_range_self _),EReal.toReal_coe]

theorem extended_out (f : CompactlySupportedContinuousMap ℝ ℝ) {x : EReal}
    (hx : x ∉ Real.toEReal '' tsupport f) : extended f x = 0 := by
  by_cases h : x ∈ Set.range Real.toEReal
  · obtain ⟨a,rfl⟩ := h
    rw [extended_at]
    exact Function.notMem_support.mp fun he =>
      hx ⟨a,subset_tsupport f he,rfl⟩
  exact Set.indicator_of_notMem h _

theorem extended_cont (f : CompactlySupportedContinuousMap ℝ ℝ) : Continuous (extended f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x ∈ Set.range Real.toEReal
  · obtain ⟨a,rfl⟩ := h
    apply EReal.isOpenEmbedding_coe.continuousAt_iff.mp
    rw [show extended f ∘ Real.toEReal = f from funext (extended_at f)]
    exact f.continuous.continuousAt
  have hm := (f.hasCompactSupport.isCompact.image EReal.isOpenEmbedding_coe.continuous).isClosed
  apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [hm.isOpen_compl.mem_nhds (x := x) (fun h' => h (Set.image_subset_range _ _ h'))]
    with y hy
  exact extended_out f hy

def extendTest (f : CompactlySupportedContinuousMap ℝ ℝ) :=
  BoundedContinuousFunction.mkOfCompact ⟨extended f, extended_cont f⟩

end Spectra

end

section

open MeasureTheory

namespace Spectra

def compactify (μ : Measure ℝ) (h : μ Set.univ ≤ 2) : ProbabilityMeasure EReal :=
  ⟨(2:ENNReal)⁻¹ • μ.map Real.toEReal +
    (1 - μ Set.univ / 2) • Measure.dirac (⊤:EReal), by
      constructor
      rw [_root_.add_apply,_root_.smul_apply,_root_.smul_apply,Measure.map_apply
        EReal.isOpenEmbedding_coe.continuous.measurable MeasurableSet.univ,Set.preimage_univ,
        Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,smul_eq_mul,mul_one,
        ← ENNReal.div_eq_inv_mul,add_tsub_cancel_of_le]
      rwa [ENNReal.div_le_iff (by norm_num) (by norm_num),one_mul]⟩

def recover (P : ProbabilityMeasure EReal) : FiniteMeasure ℝ :=
  ⟨(2:ENNReal) • (P : Measure EReal).comap Real.toEReal, by
    rw [isFiniteMeasure_iff,_root_.smul_apply,smul_eq_mul,
      EReal.isOpenEmbedding_coe.measurableEmbedding.comap_apply]
    exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩

theorem compactify_atom (μ : Measure ℝ) (h : μ Set.univ ≤ 2) :
    (compactify μ h : Measure EReal) {0} = μ {0} / 2 := by
  change ((2:ENNReal)⁻¹ • μ.map Real.toEReal + _ • Measure.dirac (⊤:EReal)) _ = _
  rw [_root_.add_apply,_root_.smul_apply,_root_.smul_apply,Measure.map_apply
    EReal.isOpenEmbedding_coe.continuous.measurable (measurableSet_singleton _),
    show Real.toEReal ⁻¹' {(0:EReal)} = {(0:ℝ)} by ext x;simp]
  simp [ENNReal.div_eq_inv_mul]

theorem recover_atom (P : ProbabilityMeasure EReal) :
    (recover P : Measure ℝ) {0} = 2 * (P : Measure EReal) {0} := by
  change ((2:ENNReal) • (P : Measure EReal).comap Real.toEReal) _ = _
  rw [_root_.smul_apply,smul_eq_mul,EReal.isOpenEmbedding_coe.measurableEmbedding.comap_apply,
    Set.image_singleton,EReal.coe_zero]

end Spectra

end

section

open MeasureTheory

namespace Spectra

theorem compactify_test (μ : Measure ℝ) (h : μ Set.univ ≤ 2)
    (f : CompactlySupportedContinuousMap ℝ ℝ) :
    (2:ℝ) * (∫ x, extendTest f x ∂(compactify μ h : Measure EReal)) =
      ∫ x, f x ∂μ := by
  have : IsFiniteMeasure μ := ⟨h.trans_lt (by norm_num)⟩
  have hi := (extendTest f).integrable (compactify μ h : Measure EReal)
  change Integrable _ ((2:ENNReal)⁻¹ • μ.map Real.toEReal +
    (1-μ Set.univ/2) • Measure.dirac (⊤:EReal)) at hi
  rw [integrable_add_measure] at hi
  have he : extendTest f ⊤ = 0 := extended_out f fun ⟨x,_,hx⟩ => EReal.coe_ne_top x hx
  change 2 * (∫ x, extendTest f x ∂((2:ENNReal)⁻¹ • μ.map Real.toEReal +
    (1-μ Set.univ/2) • Measure.dirac (⊤:EReal))) = _
  rw [integral_add_measure hi.1 hi.2,integral_smul_measure,integral_smul_measure,
    integral_dirac,he,smul_zero,add_zero,
    integral_map EReal.isOpenEmbedding_coe.continuous.measurable.aemeasurable
      (extendTest f).continuous.aestronglyMeasurable,smul_eq_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  simp only [extendTest,BoundedContinuousFunction.mkOfCompact_apply,
    ContinuousMap.coe_mk,extended_at]
  ring

theorem recover_test (P : ProbabilityMeasure EReal) (f : CompactlySupportedContinuousMap ℝ ℝ) :
    (2:ℝ) * (∫ x, extendTest f x ∂(P : Measure EReal)) =
      ∫ x, f x ∂(recover P : Measure ℝ) := by
  have he : (Set.range Real.toEReal).indicator (extendTest f) = extendTest f := by
    ext x
    by_cases h : x ∈ Set.range Real.toEReal
    · exact Set.indicator_of_mem h _
    rw [Set.indicator_of_notMem h]
    exact (extended_out f fun hx => h (Set.image_subset_range _ _ hx)).symm
  change _ = ∫ x, f x ∂(2:ENNReal) • (P : Measure EReal).comap Real.toEReal
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofNat]
  congr 1
  conv_lhs => rw [← he,integral_indicator EReal.isOpenEmbedding_coe.measurableEmbedding.measurableSet_range,
    ← EReal.isOpenEmbedding_coe.measurableEmbedding.map_comap,
    integral_map EReal.isOpenEmbedding_coe.continuous.measurable.aemeasurable
      (extendTest f).continuous.aestronglyMeasurable]
  simp only [extendTest,BoundedContinuousFunction.mkOfCompact_apply,
    ContinuousMap.coe_mk,extended_at]

end Spectra

end

section

open MeasureTheory

namespace Spectra

theorem subsequence {μ : ℕ → Measure ℝ} {c : ENNReal}
    (hm : ∀ n, μ n Set.univ ≤ 2) (hc : ∀ n, c ≤ μ n {0}) :
    ∃ ν : FiniteMeasure ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Converges (μ ∘ φ) ν ∧ c ≤ (ν : Measure ℝ) {0} := by
  let x (n) := compactify (μ n) (hm n)
  obtain ⟨P,φ,hs,ht⟩ := CompactSpace.tendsto_subseq x
  refine ⟨recover P,φ,hs,?_,?_⟩
  · intro f
    have hu := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
      (extendTest f)).const_mul 2
    simp only [Function.comp_apply,x,compactify_test] at hu
    rw [recover_test] at hu
    exact hu
  have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht
    (isClosed_singleton (x := (0:EReal)))
  have hl : c/2 ≤ (P : Measure EReal) {0} := by
    apply le_trans _ hb
    apply le_limsup_of_le (by isBoundedDefault)
    intro b h
    obtain ⟨n,hn⟩ := h.exists
    simp only [Function.comp_apply,x,compactify_atom] at hn
    exact (ENNReal.div_le_div_right (hc (φ n)) 2).trans hn
  rw [recover_atom,mul_comm]
  exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).mp hl

theorem survives {μ : ℕ → Measure ℝ} {c : ENNReal}
    (hm : ∀ n, μ n Set.univ ≤ 2) (hc : ∀ n, c ≤ μ n {0})
    (ν : FiniteMeasure ℝ) (hν : Converges μ ν) : c ≤ (ν : Measure ℝ) {0} := by
  obtain ⟨P,φ,hs,hφ,hc'⟩ := subsequence hm hc
  have he : (P : Measure ℝ) = ν := Measure.ext_of_integral_eq_on_compactlySupported
    fun f => tendsto_nhds_unique (hφ f) ((hν f).comp hs.tendsto_atTop)
  rwa [← he]

end Spectra

end

section

open MeasureTheory

namespace Spectra

theorem unit_optical {g : ℝ} (hg : 0 < g) (hs : g ≤ 1/2^26) (j : ℕ → Axis) :
    let μ := fun L => optical L ((L+3)^3) g (g^2/2) (j L)
    (∃ ν : FiniteMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Converges (μ ∘ φ) ν) ∧
    ∀ (ν : FiniteMeasure ℝ) (φ : ℕ → ℕ), Converges (μ ∘ φ) ν →
      ENNReal.ofReal (8/5) ≤ (ν : Measure ℝ) {0} := by
  intro μ
  have hm (n) : μ n Set.univ ≤ 2 := by
    apply (optical_bound _ _ _ (by positivity) _).trans
    rw [rho_unit,mul_one]
    norm_num
  have hc (n) : ENNReal.ofReal (8/5) ≤ μ n {0} := by
    unfold μ
    rw [optical_atom]
    have hu := (all_unit one_pos hg hs n).2.2.2 (j n)
    apply ENNReal.ofReal_le_ofReal
    simpa only [rho_unit,mul_one] using hu.1.trans hu.2.1
  obtain ⟨ν,φ,ha,hb,-⟩ := subsequence hm hc
  exact ⟨⟨ν,φ,ha,hb⟩,fun P ψ h => survives (fun i => hm (ψ i)) (fun i => hc (ψ i)) P h⟩

end Spectra

end

end BH

end

/-!
## Complex symmetric tensors, Gibbs normalization and the response operators
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

theorem symmetric_isometry (L N : ℕ) :
    ((B L N).map Complex.ofReal)ᴴ * (B L N).map Complex.ofReal = 1 := by
  have he : ((B L N).map Complex.ofReal)ᴴ = (B L N)ᵀ.map Complex.ofReal := by
    ext
    simp
  rw [he]
  change ((B L N)ᵀ.map Complex.ofRealHom) * (B L N).map Complex.ofRealHom = _
  rw [← Matrix.map_mul,B_isometry,Matrix.map_one _ (map_zero _) (map_one _)]

theorem complex_orbit (v : Fock L N → ℂ) (X : Labels L N) :
    ((B L N).map Complex.ofReal *ᵥ v) X =
      v (pack X) / ↑(Real.sqrt (copies (pack X))) := by
  simp [Matrix.mulVec,dotProduct,B,apply_ite Complex.ofReal,div_eq_mul_inv,mul_comm]

theorem complex_symmetric (f : Labels L N → ℂ) :
    (∃ v, (B L N).map Complex.ofReal *ᵥ v = f) ↔
    ∀ (σ : Equiv.Perm (Fin N)) X, f (X ∘ σ) = f X := by
  constructor
  · rintro ⟨v,rfl⟩ σ X
    rw [complex_orbit,complex_orbit,pack_perm]
  intro hs
  choose r hr using pack_surjective L N
  refine ⟨fun m => f (r m) * ↑(Real.sqrt (copies m)),?_⟩
  funext X
  obtain ⟨σ,hσ⟩ := (pack_eq_iff X (r (pack X))).mp (hr _).symm
  rw [complex_orbit,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (copies_pos _)).ne'),hσ,hs]

end

section

theorem positive_entries (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (m n : Fock L N) :
    0 < state L N g T m n := by
  rcases hT.eq_or_lt with rfl|hp
  · obtain ⟨_,_,_,_,_,h,_,he⟩ := unit_ground_state L N g
    rw [he]
    exact mul_pos (h _) (h _)
  have h := heat_pos g (inv_pos.mpr hp) m n
  rw [heat_gibbs L N g (inv_pos.mpr hp),inv_inv,Matrix.smul_apply,smul_eq_mul] at h
  exact pos_of_mul_pos_right h (Z_strict _ _ _ _).le

theorem gamma_positive (hN : 0 < N) (g : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x y : Site L) : 0 < gamma N g T x y := by
  cases N
  · omega
  next n =>
    let v : Fock L n := pack (fun _ => x)
    have hp (m k : Fock L (n+1)) :
        0 ≤ state L (n+1) g T m k * hop (n+1) x y k m :=
      mul_nonneg (positive_entries _ hT m k).le (hop_nonneg _ _ _ _)
    simp only [gamma,avg,Matrix.trace,diag_apply,Matrix.mul_apply]
    refine sum_pos' (fun m _ => sum_nonneg (fun k _ => hp m k)) ⟨y ::ₛ v,mem_univ _,?_⟩
    refine sum_pos' (fun k _ => hp _ k) ⟨x ::ₛ v,mem_univ _,?_⟩
    rw [ladder_entry]
    exact mul_pos (positive_entries _ hT _ _) (by positivity)

theorem gamma_psd (L N : ℕ) (g T : ℝ) :
    (Matrix.of (gamma (L := L) N g T)).PosSemidef := by
  let V : Matrix (Site L) (Tag L N) ℝ := Matrix.of (vector N g T)
  have he : Matrix.of (gamma (L := L) N g T) = V * Vᴴ := by
    ext x y
    rw [of_apply,gamma_gram,conjTranspose_eq_transpose_of_trivial];rfl
  exact he ▸ Matrix.posSemidef_self_mul_conjTranspose V

end

section

theorem one_body_max (hN : 0 < N) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (u : Site L → ℝ) :
    u ⬝ᵥ (Matrix.of (gamma N g T)) *ᵥ u ≤ q L N g T * N * (u ⬝ᵥ u) := by
  let Γ := gamma (L := L) N g T
  let a := q L N g T * N
  have he : (∑ x, ∑ y, Γ x y * (u x * u x)) = a * (u ⬝ᵥ u) := by
    simp only [Γ,← sum_mul,gamma_rowsum,← mul_sum,dotProduct,a]
  have hh : (∑ x, ∑ y, Γ x y * (u y * u y)) = a * (u ⬝ᵥ u) := by
    rw [sum_comm,← he]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
      congrArg (· * (u y*u y)) (gamma_symm _ _ _ x y)
  have hs (x y) : 2 * (u x * (Γ x y * u y)) ≤
      Γ x y * (u x * u x) + Γ x y * (u y * u y) := by
    have hp : 0 < Γ x y := gamma_positive hN _ hT x y
    linarith only [mul_nonneg hp.le (sq_nonneg (u x-u y))]
  have ht := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => hs x y
  rw [show u ⬝ᵥ (Matrix.of (gamma N g T)) *ᵥ u =
    ∑ x, ∑ y, u x * (Γ x y * u y) by simp only [Matrix.mulVec,dotProduct,of_apply,mul_sum,Γ]]
  simp only [sum_add_distrib,← mul_sum,he,hh] at ht
  change _ ≤ a * (u ⬝ᵥ u)
  simp only [← mul_sum]
  linarith only [ht]

end

section

theorem peierls_phase (L N : ℕ) (g : ℝ) (j : Axis) (a : ℝ) :
    twisted L N g j a = (H L N g).map Complex.ofReal -
      ((Complex.exp (a * Complex.I) - 1) • (forward L N j).map Complex.ofReal +
       (Complex.exp (-(a:ℂ) * Complex.I) - 1) • (forward L N j)ᵀ.map Complex.ofReal) := by
  ext x y
  simp only [twisted,dia,skew,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.map_apply,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.exp_mul_I,Complex.ofReal_sin,Complex.ofReal_cos,Complex.sin_neg,Complex.cos_neg]
  ring

open scoped Matrix.Norms.L2Operator in
theorem twisted_current (L N : ℕ) (g : ℝ) (j : Axis) :
    HasDerivAt (twisted L N g j) (Complex.I • (skew L N j).map Complex.ofReal) 0 ∧
    HasDerivAt (deriv (twisted L N g j)) ((dia L N j).map Complex.ofReal) 0 := by
  have he (a : ℝ) : HasDerivAt (twisted L N g j) (velocity (dia L N j) (skew L N j) a) a := by
    have h := (((Real.hasDerivAt_cos a).const_sub 1).ofReal_comp.smul_const
      (complexify (dia L N j))).const_add (complexify (H L N g))
    simpa only [twisted,velocity,neg_neg,Pi.add_def] using!
      h.add (((Real.hasDerivAt_sin a).ofReal_comp.mul_const Complex.I).smul_const
        (complexify (skew L N j)))
  rw [show deriv (twisted L N g j) = velocity (dia L N j) (skew L N j)
    from funext fun a => (he a).deriv]
  exact ⟨by simpa only [velocity_zero] using he 0,velocity_deriv _ _⟩

end

section

theorem hermitian_partition {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (ha : A.IsHermitian) :
    ∃ z : ℝ, 0 < z ∧ (NormedSpace.exp A).trace = ↑z := by
  let U : Matrix ι ι ℂ := ha.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := ha.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := ha.eigenvectorUnitary.property.2
  have hi : IsUnit U := ⟨⟨U,Uᴴ,hv,hu⟩,rfl⟩
  have he : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hu
  refine ⟨∑ i, Real.exp (ha.eigenvalues i),
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty,?_⟩
  have hd : A = U * diagonal (Complex.ofReal ∘ ha.eigenvalues) * U⁻¹ := by
    rw [he]
    have hf := ha.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,RCLike.ofReal_eq_complex_ofReal] at hf
    exact hf
  conv_lhs => rw [hd]
  rw [Matrix.exp_conj _ _ hi,trace_mul_cycle,he,hu,one_mul,Matrix.exp_diagonal,
    trace_diagonal,Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => by rw [Pi.coe_exp,Function.comp_apply,
    Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]

theorem twist_partition (L N : ℕ) (g T : ℝ) (j : Axis) (a : ℝ) :
    ∃ z : ℝ, 0 < z ∧
      (NormedSpace.exp ((-(T:ℂ))⁻¹ • twisted L N g j a)).trace = ↑z :=
  hermitian_partition ((twisted_hermitian _ _ _ _ _).smul
    (show IsSelfAdjoint ((-(T:ℂ))⁻¹) by simp [IsSelfAdjoint]))

end

section

theorem gibbs_free (L N : ℕ) (t U : ℝ) {T : ℝ} (hT : 0 < T) (j : Axis) :
    freePhysical L N t U T j 0 = -(t*T) * Real.log
      (NormedSpace.exp ((-T⁻¹) • H L N (U/t))).trace := by
  rw [freePhysical,zero_div,rotated_free,free,ite_eq_right hT.ne',
    boltzmann L N (U/t) hT,trace_mul_cycle,modes_left,one_mul,trace_diagonal]
  have hh := tr_thermal_zero (energies L N (U/t)) hT
    (rotate (U/t) (dia L N j)) (rotate (U/t) (skew L N j))
  unfold thermalMatrix at hh
  rw [hh]
  ring

theorem ground_free {g : ℝ} {i : Fock L N} (hi : ∀ k, energies L N g i ≤ energies L N g k)
    (j : Axis) : free 0 (twisted L N g j 0) = energies L N g i := by
  rw [rotated_free,pert_zero,free,ite_eq_left rfl,bottom_diagonal _ hi]

theorem ground_value {g e : ℝ} {v : Fock L N → ℝ}
    (hi : ∀ w, e * (w ⬝ᵥ w) ≤ w ⬝ᵥ H L N g *ᵥ w)
    (he : H L N g *ᵥ v = e • v) (hu : v ⬝ᵥ v = 1) (j : Axis) :
    free 0 (twisted L N g j 0) = e := by
  obtain ⟨i,hmin,-⟩ := unique_ground L N g
  rw [ground_free hmin]
  have hh := min_energy hmin v
  rw [he,dotProduct_smul,smul_eq_mul,hu,mul_one,mul_one] at hh
  have hc := hi (mode g i)
  rw [mode_eigen,dotProduct_smul,smul_eq_mul,mode_unit,mul_one,mul_one] at hc
  exact hh.antisymm hc

end

section

theorem real_matrix_mul {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (w : ι → ℂ) (i : ι) :
    ((A.map Complex.ofReal *ᵥ w) i).re = (A *ᵥ (Complex.re ∘ w)) i ∧
    ((A.map Complex.ofReal *ᵥ w) i).im = (A *ᵥ (Complex.im ∘ w)) i := by
  simp [Matrix.mulVec,dotProduct,Complex.re_sum,Complex.im_sum]

theorem real_rayleigh {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (w : ι → ℂ) :
    (star w ⬝ᵥ A.map Complex.ofReal *ᵥ w).re =
      ((Complex.re ∘ w) ⬝ᵥ A *ᵥ (Complex.re ∘ w)) +
        ((Complex.im ∘ w) ⬝ᵥ A *ᵥ (Complex.im ∘ w)) := by
  simp only [dotProduct,Complex.re_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.star_apply,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    neg_mul,sub_neg_eq_add,(real_matrix_mul A w i).1,(real_matrix_mul A w i).2,Function.comp_apply]

theorem real_size {ι : Type} [Fintype ι] (w : ι → ℂ) :
    (star w ⬝ᵥ w).re =
      ((Complex.re ∘ w) ⬝ᵥ (Complex.re ∘ w)) +
        ((Complex.im ∘ w) ⬝ᵥ (Complex.im ∘ w)) := by
  simp only [dotProduct,Complex.re_sum,← sum_add_distrib,Pi.star_apply,Complex.star_def,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add,Function.comp_apply]

theorem complex_unique {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {v : ι → ℝ} {e : ℝ}
    (h : ∀ w, A *ᵥ w = e • w → ∃ r : ℝ, w = r • v)
    (w : ι → ℂ) (hw : A.map Complex.ofReal *ᵥ w = (e:ℂ) • w) :
    ∃ r : ℂ, w = r • (Complex.ofReal ∘ v) := by
  obtain ⟨r,hr⟩ := h (Complex.re ∘ w) (by
    ext i;rw [← (real_matrix_mul A w i).1,hw];simp)
  obtain ⟨s,hs⟩ := h (Complex.im ∘ w) (by
    ext i;rw [← (real_matrix_mul A w i).2,hw];simp)
  refine ⟨⟨r,s⟩,?_⟩
  funext i
  apply Complex.ext
  · simpa using congrFun hr i
  simpa using congrFun hs i

end

section

theorem complex_ground_state (L N : ℕ) (g : ℝ) :
    ∃ e : ℝ, ∃ v : Fock L N → ℝ,
      (∀ j, free 0 (twisted L N g j 0) = e) ∧
      H L N g *ᵥ v = e • v ∧ v ⬝ᵥ v = 1 ∧ (∀ m, 0 < v m) ∧
      (∀ w : Fock L N → ℂ, e * (star w ⬝ᵥ w).re ≤
        (star w ⬝ᵥ (H L N g).map Complex.ofReal *ᵥ w).re) ∧
      (∀ w, (H L N g).map Complex.ofReal *ᵥ w = (e:ℂ) • w →
        ∃ r : ℂ, w = r • (Complex.ofReal ∘ v)) ∧
      ∀ m n, state L N g 0 m n = v m * v n := by
  obtain ⟨e,v,hi,hv,hu,hp,hs,he⟩ := unit_ground_state L N g
  refine ⟨e,v,ground_value hi hv hu,hv,hu,hp,?_,complex_unique hs,he⟩
  intro w
  rw [real_size,real_rayleigh,mul_add]
  exact add_le_add (hi _) (hi _)

theorem ideal_free_ground (L N : ℕ) (j : Axis) : free 0 (twisted L N 0 j 0) = -(6*N) := by
  obtain ⟨i,hi,-⟩ := unique_ground L N 0
  exact (ground_free hi j).trans (constant_ground_energy hi)

end

end BH

end

/-!
## Linearized von Neumann equation and the optical boundary measure
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

theorem complex_one_body (hn : 0 < N) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (w : Site L → ℂ) :
    (star w ⬝ᵥ (Matrix.of (gamma N g T)).map Complex.ofReal *ᵥ w).re ≤
      q L N g T * N * (star w ⬝ᵥ w).re := by
  rw [real_rayleigh, real_size, mul_add]
  exact add_le_add (one_body_max hn g hT _) (one_body_max hn g hT _)

namespace Kubo

def changeBasis (L N : ℕ) (g : ℝ) : COp L N ≃⋆ₐ[ℂ] COp L N :=
  (Unitary.conjStarAlgAut ℂ _ ⟨complexify (modes L N g),by
    constructor
    · change (complexify _)ᴴ * complexify _ = _
      rw [complexify_star,← complexify_mul,modes_left,complexify_one]
    · change complexify _ * (complexify _)ᴴ = _
      rw [complexify_star,← complexify_mul,modes_right,complexify_one]⟩).symm

theorem trace_invariant (g : ℝ) (M : COp L N) : (changeBasis L N g M).trace = M.trace := by
  change ((complexify (modes L N g))ᴴ * M * complexify (modes L N g)).trace = M.trace
  rw [trace_mul_cycle,complexify_star,← complexify_mul,modes_right,complexify_one,one_mul]

theorem entry (g : ℝ) (M : Op L N) :
    changeBasis L N g (complexify M) = complexify (rotate g M) := by
  change (complexify (modes L N g))ᴴ * complexify M * complexify (modes L N g) = _
  rw [complexify_star,← complexify_mul,← complexify_mul]
  rfl

theorem energy_basis (L N : ℕ) (g : ℝ) :
    changeBasis L N g (complexify (H L N g)) = diagonal (fun i => (energies L N g i:ℂ)) := by
  rw [entry,rotate,diag_H]
  exact diagonal_map Complex.ofReal_zero

theorem state_basis (L N : ℕ) (g T : ℝ) :
    changeBasis L N g (complexify (state L N g T)) =
      diagonal (fun i => (prob (energies L N g) T i:ℂ)) := by
  rw [entry,rotate,state,← Matrix.mul_assoc,← Matrix.mul_assoc,modes_left,one_mul,
    Matrix.mul_assoc,modes_left,mul_one]
  exact diagonal_map Complex.ofReal_zero

end Kubo

end

section

namespace Kubo

def current (L N : ℕ) (j : Axis) := Complex.I • complexify (skew L N j)

/-- Linearized von Neumann equation at frequency z, unit phase amplitude. -/
def Liouville (g T : ℝ) (j : Axis) (z : ℂ) (R : COp L N) : Prop :=
  let A := complexify (H L N g)
  let P := complexify (state L N g T)
  let J := current L N j
  z • R = A * R - R * A + (J * P - P * J)

def kernel (L N : ℕ) (g T : ℝ) (j : Axis) (z : ℂ) : COp L N :=
  let p := prob (energies L N g) T
  let S := rotate g (skew L N j)
  Matrix.of fun k i =>
    (↑(p i) - ↑(p k)) * Complex.I * ↑(S k i) / (z - transition g i k)

theorem liouville_iff (g T : ℝ) (j : Axis) {z : ℂ} (hz : 0 < z.im) (R : COp L N) :
    Liouville g T j z R ↔ changeBasis L N g R = kernel L N g T j z := by
  unfold Liouville
  dsimp only [current]
  have hu : Function.Injective (changeBasis L N g) := (changeBasis L N g).injective
  rw [← hu.eq_iff]
  simp only [map_smul, map_add, map_sub, map_mul, energy_basis, state_basis, entry g (skew L N j)]
  rw [← Matrix.ext_iff, ← Matrix.ext_iff (M := changeBasis L N g R)]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro i
  rw [kernel,of_apply,eq_div_iff (upper_half_ne hz (transition g i k))]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    diagonal_mul, mul_diagonal, complexify, Matrix.map_apply, transition,Complex.ofReal_sub]
  constructor <;> intro he <;> linear_combination he

end Kubo

end

section

namespace Kubo

theorem resolvent (L N : ℕ) (g T : ℝ) (j : Axis) {z : ℂ} (hz : 0 < z.im) :
    ∃! R : COp L N, Liouville g T j z R := by
  have hu : Function.Bijective (changeBasis L N g) := (changeBasis L N g).bijective
  obtain ⟨r,hr⟩ := hu.2 (kernel L N g T j z)
  refine ⟨r,(liouville_iff g T j hz r).mpr hr,fun s hs => hu.1 ?_⟩
  exact ((liouville_iff g T j hz s).mp hs).trans hr.symm

theorem current_entry (g T : ℝ) (j : Axis) (z : ℂ) (i k : Fock L N) :
    let S := rotate g (skew L N j)
    let p := prob (energies L N g) T
    changeBasis L N g (current L N j) i k * kernel L N g T j z k i / ↑(volume L) =
      ↑((p i - p k) * (S i k)^2 / volume L) / (z - transition g i k) := by
  dsimp only [kernel,current]
  have hh : rotate g (skew L N j) k i = -rotate g (skew L N j) i k := by
    exact congrArg (fun A : Op L N => A i k) (rotate_skew L N g j)
  rw [map_smul,entry,Matrix.smul_apply,of_apply,hh]
  simp only [complexify,Matrix.map_apply,smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_neg,div_eq_mul_inv]
  generalize (prob (energies L N g) T i : ℂ) = a
  generalize (prob (energies L N g) T k : ℂ) = b
  generalize (rotate g (skew L N j) i k : ℂ) = c
  linear_combination -(a-b)*c^2 * (z - transition g i k)⁻¹ * (volume L:ℂ)⁻¹ * Complex.I_mul_I

end Kubo

end

section

namespace Kubo

theorem optical_current {g T : ℝ} {j : Axis} {z : ℂ} (hz : 0 < z.im) {R : COp L N}
    (hR : Liouville g T j z R) :
    conductivity L N g T j z =
      Complex.I / z * ((↑(avg g T (dia L N j)) + (current L N j * R).trace) / ↑(volume L)) := by
  rw [← trace_invariant g (current L N j * R),map_mul,(liouville_iff g T j hz R).mp hR,
    add_div,← Complex.ofReal_div,conductivity]
  congr 2
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => (current_entry g T j z i k).symm

end Kubo

end

section

open MeasureTheory

namespace Kubo

def poisson (a r x : ℝ) := r / ((x-a)^2+r^2)

theorem real_kernel (a r x : ℝ) :
    (Complex.I / ((x:ℂ) + r * Complex.I - a)).re = poisson a r x := by
  simp [poisson,Complex.div_re,Complex.normSq_apply,pow_two]

variable (f : CompactlySupportedContinuousMap ℝ ℝ)

theorem scaled (a : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x, f x * poisson a r x) =
      ∫ y, f (r*y+a) * (1+y^2)⁻¹ := by
  let F := fun x => f x * poisson a r x
  have he := Measure.integral_comp_mul_left (fun t => F (t+a)) r
  rw [integral_add_right_eq_self,abs_of_pos (inv_pos.mpr hr),smul_eq_mul] at he
  have hh := congrArg (r * ·) he
  rw [mul_inv_cancel_left₀ hr.ne',← integral_const_mul] at hh
  refine hh.symm.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
  simp only [F,poisson, add_sub_cancel_right]
  field_simp
  ring

theorem poisson_integrable (a : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => f x * poisson a r x) := by
  have hp : Continuous (poisson a r) := by
    unfold poisson
    fun_prop (disch := intros; positivity)
  exact (f.continuous.mul hp).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right

end Kubo

end

section

open MeasureTheory

namespace Kubo

theorem poisson_limit (f : CompactlySupportedContinuousMap ℝ ℝ) (a : ℝ) :
    Tendsto (fun r => ∫ x, f x * poisson a r x) (𝓝[>] 0) (𝓝 (Real.pi * f a)) := by
  let F (r y : ℝ) := f (r*y+a) * (1+y^2)⁻¹
  have hF (r : ℝ) : Continuous (F r) := by
    exact (f.continuous.comp (show Continuous (fun y => r*y+a) by fun_prop)).mul
      (by fun_prop (disch := intros; positivity))
  let b := ‖f.toBoundedContinuousFunction‖
  have hb : Integrable (fun y : ℝ => b * (1+y^2)⁻¹) := integrable_inv_one_add_sq.const_mul b
  have hu (r y : ℝ) : ‖F r y‖ ≤ b * (1+y^2)⁻¹ := by
    unfold F
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ (1+y^2)⁻¹ by positivity)]
    exact mul_le_mul_of_nonneg_right
      (f.toBoundedContinuousFunction.norm_coe_le_norm _) (by positivity)
  have hl (y : ℝ) : Tendsto (fun r => F r y) (𝓝[>] 0) (𝓝 (f a * (1+y^2)⁻¹)) := by
    have hc := (f.continuous.comp (show Continuous (fun r => r*y+a) by fun_prop)).continuousAt
      (x := 0)
    simpa only [Function.comp_def,zero_mul,zero_add] using!
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) hc.tendsto).mul_const (1+y^2)⁻¹
  have hh := tendsto_integral_filter_of_dominated_convergence (F := F)
    (f := fun y => f a * (1+y^2)⁻¹) (l := 𝓝[>] 0) _ (Eventually.of_forall fun r =>
      (hF r).aestronglyMeasurable) (Eventually.of_forall fun r => Eventually.of_forall (hu r))
        hb (Eventually.of_forall hl)
  rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm (f a)] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (scaled f a hr).symm

end Kubo

end

section

open MeasureTheory

namespace Kubo

theorem absorptive (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (j : Axis) (x : ℝ)
    {r : ℝ} (hr : 0 < r) :
    (conductivity L N g T j (x + r * Complex.I)).re =
      drude L N g T j * poisson 0 r x +
        ∑ i : Fock L N, ∑ k, strength g T j i k * poisson (transition g i k) r x := by
  rw [response_transform L N g hT j _ (by simpa using hr), optical_integral _ _ _ hT]
  simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, real_kernel]

theorem real_measure (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (j : Axis) (f : ℝ → ℝ) :
    (∫ w, f w ∂optical L N g T j) = drude L N g T j * f 0 +
      ∑ i : Fock L N, ∑ k, strength g T j i k * f (transition g i k) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, optical_integral _ _ _ hT]
  simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]

end Kubo

end

section

open MeasureTheory

namespace Kubo

theorem tested (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (j : Axis)
    (f : CompactlySupportedContinuousMap ℝ ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, f x * (conductivity L N g T j (x + r * Complex.I)).re) =
      drude L N g T j * (∫ x, f x * poisson 0 r x) +
        ∑ i : Fock L N, ∑ k, strength g T j i k *
          ∫ x, f x * poisson (transition g i k) r x := by
  have hu (a c : ℝ) : Integrable (fun x => c * (f x * poisson a r x)) :=
    (poisson_integrable f a hr).const_mul c
  have he (i : Fock L N) : Integrable (fun x => ∑ k, strength g T j i k *
      (f x * poisson (transition g i k) r x)) :=
    integrable_finsetSum _ fun _ _ => hu _ _
  simp only [absorptive L N g hT j _ hr, mul_add, mul_sum, mul_left_comm (f _)]
  rw [integral_add (hu _ _) (integrable_finsetSum _ fun i _ => he i),
    integral_const_mul, integral_finsetSum _ (fun i _ => he i)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun k _ => hu _ _)]
  exact sum_congr rfl fun k _ => integral_const_mul _ _

theorem boundary_value (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (j : Axis)
    (f : CompactlySupportedContinuousMap ℝ ℝ) :
    Tendsto (fun r : ℝ => ∫ x : ℝ, f x * (conductivity L N g T j (x + r * Complex.I)).re)
      (𝓝[>] 0) (𝓝 (Real.pi * ∫ w, f w ∂optical L N g T j)) := by
  rw [real_measure L N g hT]
  simp only [mul_add, mul_sum, mul_left_comm Real.pi]
  have hh := ((poisson_limit f 0).const_mul (drude L N g T j)).add
    (tendsto_finsetSum (univ : Finset (Fock L N)) fun i _ => tendsto_finsetSum univ
      fun k _ => (poisson_limit f (transition g i k)).const_mul (strength g T j i k))
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (tested L N g hT j f hr).symm

end Kubo

end

end BH

end

/-!
## Thermodynamic bounds at arbitrary fixed target density
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

/-- The ceiling keeps the actual density above the target even at the upper
temperature endpoint, and never exceeds the maximum allowed density. -/
theorem canonical_rounding {r : ℝ} (hr : 0 < r) (hu : r ≤ 2) :
    let n := fun L => ⌈r * volume L⌉₊
    (∀ L, 0 < n L ∧ r ≤ rho L (n L) ∧ rho L (n L) ≤ 2) ∧
    Tendsto (fun L => rho L (n L)) atTop (𝓝 r) := by
  intro n
  have hl (L : ℕ) : r ≤ rho L (n L) :=
    (le_div_iff₀ (volume_pos L)).mpr (Nat.le_ceil _)
  constructor
  · intro L
    have hp := volume_pos L
    refine ⟨Nat.ceil_pos.mpr (mul_pos hr hp),hl L,(div_le_iff₀ hp).mpr ?_⟩
    have hc : n L ≤ 2 * Fintype.card (Site L) :=
      Nat.ceil_le.mpr (by push_cast; exact mul_le_mul_of_nonneg_right hu hp.le)
    unfold volume
    exact_mod_cast hc
  have hv : Tendsto volume atTop atTop := by
    rw [show volume = fun L : ℕ => ((L:ℝ)+3)^3 from funext volume_eq]
    exact (tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have he := (tendsto_inv_atTop_zero.comp hv).const_add r
  rw [add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he hl fun L => ?_
  have hp := volume_pos L
  apply (div_le_iff₀ hp).mpr
  simp only [Function.comp_apply,add_mul,inv_mul_cancel₀ hp.ne']
  exact (Nat.ceil_lt_add_one (mul_pos hr hp).le).le

end

section

theorem rounded_limit {t g T r : ℝ} (ht : 0 < t) (hg : 0 < g) (hs : g ≤ 1/2^26)
    (hr : 0 < r) (hu : r ≤ 2) (hT : 0 ≤ T) (hw : T ≤ g*r/2^18)
    (x y : (L : ℕ) → Site L) (j : ℕ → Axis) :
    let n := fun L => ⌈r * volume L⌉₊
    let S := fun L => stiffness L (n L) t (t*g) T (j L) / t
    let D := fun L => drude L (n L) g T (j L)
    Tendsto (fun L => rho L (n L)) atTop (𝓝 r) ∧
      4/5 ≤ liminf (fun L => q L (n L) g T) atTop ∧
      3*r/5 ≤ liminf (fun L => gamma (n L) g T (x L) (y L)) atTop ∧
      8*r/5 ≤ liminf S atTop ∧ liminf S atTop ≤ liminf D atTop ∧ limsup D atTop ≤ 2*r := by
  intro n S D
  obtain ⟨h,hv⟩ := canonical_rounding hr hu
  have hb (L : ℕ) : orderBounds L (n L) t g T :=
    all_sides (h L).1 (h L).2.2 ht hg hs hT (hw.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h L).2.1 hg.le) (by positivity)))
  have hl (L) : 8*r/5 ≤ S L :=
    le_trans (by gcongr; exact (h L).2.1) ((hb L).2.2 _).1
  have hm (L) : S L ≤ D L := ((hb L).2.2 _).2.1
  have hd (L) : D L ≤ 2*rho L (n L) := ((hb L).2.2 _).2.2
  have hh (L) : D L ≤ 4 := (hd L).trans (by linarith only [(h L).2.2])
  have ha := isBoundedUnder_of_eventually_ge (f := atTop) (Eventually.of_forall hl)
  have hc := isBoundedUnder_of_eventually_le (f := atTop) (Eventually.of_forall hh)
  have he := isBoundedUnder_of_eventually_ge (f := atTop) (Eventually.of_forall
    fun L => (hl L).trans (hm L))
  have hf := hv.const_mul 2
  refine ⟨hv, lower_along (fun L => (hb L).1) (fun L => (q_bounds L (h L).1 _ _).2),
    lower_along (fun L => le_trans ?_ ((hb L).2.1 _ _))
      (fun L => (gamma_le _ _ _ _ _).trans (h L).2.2),
    lower_along hl (fun L => (hm L).trans (hh L)),
    liminf_le_liminf (Eventually.of_forall hm) ha hc.isCoboundedUnder_ge,
    (limsup_le_limsup (Eventually.of_forall hd) he.isCoboundedUnder_le
      hf.isBoundedUnder_le).trans_eq hf.limsup_eq⟩
  gcongr
  exact (h L).2.1

end

end BH

end
