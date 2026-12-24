module

public import Mott.Separated
public import Mott.Change

/-! The zero-frequency atom and the regular spectrum in the thermodynamic limit. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Response

variable {L N : ℕ}

open MeasureTheory

theorem skew_two (N : ℕ) (j : Axis) : skew 0 N j = 0 := by
  rw [skew,sub_eq_zero,forward,transpose_sum]
  apply Fintype.sum_equiv (Equiv.addRight (step 0 j))
  intro x
  change (hop N x (x + step 0 j))ᵀ = hop N (x + step 0 j) (x + step 0 j + step 0 j)
  have he : x + step 0 j + step 0 j = x := by rw [double_edge x j,sub_add_cancel]
  rw [hop_transpose,he]

theorem drude_nonneg (L N : ℕ) (g : ℝ) (j : Axis) : 0 ≤ drude L N g 0 j := by
  cases L with
  | succ k => exact BH.drude_nonneg k N g le_rfl j
  | zero =>
    rw [drude_form,skew_two,zero_mulVec,zero_dotProduct,mul_zero,sub_zero,avg_ψ]
    apply div_nonneg _ (volume_pos _).le
    rw [dotProduct]
    refine sum_nonneg fun i _ => mul_nonneg (ψ_pos _ _).le
      (product_nn (A := dia _ _ j) ?_ (fun _ => (ψ_pos _ _).le) i)
    intro m n
    exact add_nonneg (forward_nonneg j m n) (forward_nonneg j n m)

theorem oscillator (L N : ℕ) (g : ℝ) (j : Axis) :
    drude L N g 0 j + ∑ i : Fock L N, ∑ k, strength g 0 j i k =
      avg g 0 (dia L N j) / Mott.volume L := by
  simp only [drude,strength,← sum_div,← add_div,sub_add_cancel]

theorem strength_nn (g : ℝ) (j : Axis) (i k : Fock L N) : 0 ≤ strength g 0 j i k :=
  div_nonneg (line_nonneg _ le_rfl _ _ _) (volume_pos _).le

theorem optical_bound (L : ℕ) (g : ℝ) (j : Axis) :
    optical L (sites L) g 0 j Set.univ ≤ 2 := by
  have hm : optical L (sites L) g 0 j Set.univ =
      ENNReal.ofReal (avg g 0 (dia L (sites L) j) / Mott.volume L) := by
    rw [← oscillator,ENNReal.ofReal_add (drude_nonneg _ _ _ _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => strength_nn _ _ _ _)]
    simp only [optical,_root_.add_apply,_root_.smul_apply,_root_.sum_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => strength_nn _ _ _ _)]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => (ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => strength_nn _ _ _ _)).symm)
  rw [hm]
  have he := div_le_div_of_nonneg_right (dia_le L (sites L) g 0 j) (volume_pos L).le
  rw [mul_div_assoc,show (sites L:ℝ)/Mott.volume L = 1 from rho_one _,mul_one] at he
  simpa using ENNReal.ofReal_le_ofReal he

theorem oscillator_gap (L : ℕ) (g : ℝ) (j : Axis) (i k : Fock L (sites L)) :
    strength g 0 j i k = 0 ∨ neutral L g ≤ |transition g i k| := by
  let m := ground L (sites L) g
  obtain ⟨a,_,he,hle⟩ := neutral_attained L g
  by_cases hi : i = m
  · subst i
    by_cases hk : k = m
    · subst k; left; simp [strength,line]
    right
    rw [he,transition,← show E L (sites L) g = energies L (sites L) g m from E_ground _ _ _]
    exact (sub_le_sub (hle k (mode_gt g hk)) le_rfl).trans (le_abs_self _)
  by_cases hk : k = m
  · subst k
    right
    rw [he,transition,abs_sub_comm,← show E L (sites L) g = energies L (sites L) g m from E_ground _ _ _]
    exact (sub_le_sub (hle i (mode_gt g hi)) le_rfl).trans (le_abs_self _)
  left
  simp [strength,line,prob_ground (ground_le L (sites L) g),show i ≠ ground L (sites L) g from hi,
    show k ≠ ground L (sites L) g from hk]

theorem optical_atom (L N : ℕ) (g : ℝ) (j : Axis) :
    optical L N g 0 j {0} = ENNReal.ofReal (drude L N g 0 j) := by
  rw [optical,_root_.add_apply,_root_.smul_apply,Measure.dirac_apply_of_mem
    (Set.mem_singleton _),smul_eq_mul,mul_one]
  refine Eq.trans (congrArg (_ + ·) ?_) (add_zero _)
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  refine sum_eq_zero fun i _ => sum_eq_zero fun k _ => ?_
  by_cases h : transition g i k = 0
  · rw [strength,line,ite_eq_left (sub_eq_zero.mp h).symm,zero_div,ENNReal.ofReal_zero,zero_mul]
  simp [h]

theorem inside_gap (L : ℕ) (g : ℝ) (j : Axis) (f : ℝ → ℝ)
    (h : ∀ x, neutral L g ≤ |x| → f x = 0) :
    (∫ x, f x ∂optical L (sites L) g 0 j) = drude L (sites L) g 0 j * f 0 := by
  have hm (r x : ℝ) : Integrable f (ENNReal.ofReal r • Measure.dirac x) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hu (i : Fock L (sites L)) : Integrable f
      (∑ k, ENNReal.ofReal (strength g 0 j i k) • Measure.dirac (transition g i k)) :=
    integrable_finsetSum_measure.mpr fun _ _ => hm _ _
  rw [optical,integral_add_measure (hm _ _)
    (integrable_finsetSum_measure.mpr fun i _ => hu i),integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal (drude_nonneg _ _ _ _),smul_eq_mul,
    integral_finsetSum_measure (fun i _ => hu i),add_eq_left]
  refine sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum_measure (fun k _ => hm _ _)]
  refine sum_eq_zero fun k _ => ?_
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (strength_nn _ _ _ _),smul_eq_mul]
  exact mul_eq_zero.mpr ((oscillator_gap _ _ _ i k).imp_right (h _))

def tent (δ : ℝ) : CompactlySupportedContinuousMap ℝ ℝ where
  toFun x := max 0 (δ - |x|)
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    apply HasCompactSupport.intro (isCompact_Icc (a := -δ) (b := δ))
    intro x hx
    exact max_eq_left (sub_nonpos.mpr (le_of_not_ge (fun he => hx (abs_le.mp he))))

theorem optical_limit {g δ : ℝ} (hgap : ∀ L, δ ≤ neutral L g) (j : ℕ → Axis)
    (hd : Tendsto (fun L => drude L (sites L) g 0 (j L)) atTop (𝓝 0)) :
    let μ := fun L => optical L (sites L) g 0 (j L)
    (∃ ν : FiniteMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Spectra.Converges (μ ∘ φ) ν) ∧
    ∀ (ν : FiniteMeasure ℝ) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      Spectra.Converges (μ ∘ φ) ν → (ν : Measure ℝ) (Set.Ioo (-δ) δ) = 0 := by
  intro μ
  have hm (L : ℕ) : μ L Set.univ ≤ 2 := optical_bound _ _ _
  obtain ⟨ν,φ,hs,hv,-⟩ := BH.Spectra.subsequence (c := 0) hm (fun _ => bot_le)
  refine ⟨⟨ν,φ,hs,hv⟩,?_⟩
  intro ν φ hφ hν
  have he (L : ℕ) : (∫ x, tent δ x ∂μ L) = drude L (sites L) g 0 (j L) * tent δ 0 :=
    inside_gap L g _ _ (fun x hx => max_eq_left (sub_nonpos.mpr ((hgap _).trans hx)))
  have h0 := hν (tent δ)
  simp only [Function.comp_apply,he] at h0
  have h1 : (∫ x, tent δ x ∂(ν : Measure ℝ)) = 0 := by
    have hx := tendsto_nhds_unique h0 ((hd.comp hφ).mul_const (tent δ 0))
    rwa [zero_mul] at hx
  have ha := (integral_eq_zero_iff_of_nonneg (fun x => le_max_left _ _) (tent δ).integrable).mp h1
  refine measure_mono_null ?_ (ae_iff.mp ha)
  intro x hx
  change max 0 (δ - |x|) ≠ 0
  exact (lt_of_lt_of_le (sub_pos.mpr (abs_lt.mpr hx)) (le_max_right _ _)).ne'

end Mott.Response
