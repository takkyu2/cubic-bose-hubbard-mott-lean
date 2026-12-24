module

public import Mott.Strip
public import Mott.Optical

/-! Consequences of the regulated comparison for the same thermodynamic observables as on the weak side. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

open Refined

theorem q_of_decay {g r K : ℝ} (hr : 0 ≤ r) (ht : r < 1) (hk : 0 ≤ K)
    (h : ∀ L, ∀ x y : Site L, gamma (sites L) g 0 x y ≤ K * r^distance x y) :
    Tendsto (fun L => q L (sites L) g 0) atTop (𝓝 0) := by
  apply squeeze_zero (fun L => (q_bounds L (sites_pos L) g 0).1) _
    (tendsto_const_nhds (x := K * (2/(1-r))^3) |>.div_atTop volume_atTop)
  intro L
  have hv := volume_pos L
  have he : (sites L : ℝ) = volume L := (volume_sites _).symm
  rw [q,he,div_le_div_iff₀ (by positivity) hv]
  have hs (x : Site L) : ∑ y, gamma (sites L) g 0 x y ≤ K * (2/(1-r))^3 := by
    apply le_trans (sum_le_sum fun y _ => h L x y)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (distance_sum hr ht x) hk
  have hu := sum_le_sum (s := univ) fun x _ => hs x
  rw [sum_const,card_univ,nsmul_eq_mul,← show volume L = (Fintype.card (Site L) : ℝ) by rfl] at hu
  exact (mul_le_mul_of_nonneg_right hu hv.le).trans_eq (by ring)

namespace StripBound

variable {K g : ℝ}

theorem spatial (h : StripBound K) (hk : 0 < K) (hg : gm ≤ g) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ L, ∀ x y : Site L, 0 ≤ gamma (sites L) g 0 x y ∧
        gamma (sites L) g 0 x y ≤ C * r^distance x y := by
  have := gm_pos.trans_le hg
  refine ⟨K+2*g,Real.sqrt Walk.Advance.ratio,by positivity,
    Real.sqrt_pos.mpr Walk.Advance.ratio_pos,
    (Real.sqrt_lt' one_pos).mpr (by simpa using Walk.Advance.ratio_lt),?_⟩
  intro L x y
  have hf := Nat.sub_add_cancel (sites_pos L)
  simpa only [hf] using h.decay hf hg x y

theorem no_q (h : StripBound K) (hk : 0 < K) (hg : gm ≤ g) :
    Tendsto (fun L => q L (sites L) g 0) atTop (𝓝 0) := by
  obtain ⟨C,r,hc,hr,ht,hd⟩ := h.spatial hk hg
  exact q_of_decay hr.le ht hc.le fun L x y => (hd L x y).2

theorem change (h : StripBound K) (hk : 0 < K) :
    ∃ c ∈ Set.Icc (1/2^26) gm, ¬ AnalyticAt ℝ fraction c :=
  change_indicator (by norm_num [gm]) fraction
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<4/5) (weak_fraction (by norm_num) le_rfl))
    (fun _ hg => ((h.no_q hk hg.le).comp (tendsto_add_atTop_nat 1)).liminf_eq)

theorem gaps (h : StripBound K) (hg : gm ≤ g) (L : ℕ) :
    123181/10^6 < charge L g ∧ charge L g < neutral L g ∧
      plateau L g ((left g + right g)/2) (right g-left g) := by
  obtain ⟨hc,ha⟩ := control_gap (h.pole L) hg
  exact ⟨hc,neutral_strict L (gm_pos.trans_le hg),ha⟩

theorem optical_gap (h : StripBound K) (hk : 0 < K) (hg : gm ≤ g) (j : ℕ → Axis) :
    let μ := fun L => optical L (sites L) g 0 (j L)
    (∃ ν : MeasureTheory.FiniteMeasure ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Spectra.Converges (μ ∘ φ) ν) ∧
    ∀ (ν : MeasureTheory.FiniteMeasure ℝ) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      Spectra.Converges (μ ∘ φ) ν →
      (ν : MeasureTheory.Measure ℝ) (Set.Ioo (-(123181/10^6)) (123181/10^6)) = 0 := by
  apply Response.optical_limit _ j (h.drude_limit hk hg j)
  exact fun L => ((h.gaps hg L).1.trans (h.gaps hg L).2.1).le

end StripBound

end Mott
