module

public import Mott.Envelope

/-! Control the two contact poles by integrated propagators with local insertions. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

open Walk Walk.Advance Refined

/-- Both orientations of the integrated propagator on the entire strip. -/
def StripBound (K : ℝ) : Prop :=
  ∀ {L N : ℕ}, N+1 = sites L → ∀ g μ : ℝ, gm ≤ g → 0 ≤ corridor L g →
    μ ∈ Set.Icc (left g) (right g) → ∀ x y : Site L, ∀ t : ℝ, 0 < t →
      integrated (N+1) g μ t x y ≤ K * Advance.ratio^distance x y ∧
      tested N g μ t x y ≤ K * Advance.ratio^distance x y

theorem LineComparison.strip (hl : LineComparison) (hw : Windows) :
    ∃ K : ℝ, 0 < K ∧ StripBound K := by
  obtain ⟨K,hk,h⟩ := sum_bound hw
  refine ⟨K,hk,?_⟩
  intro L N hf g μ hg hh hm x y t ht
  obtain ⟨a,ha,hb⟩ := h g hg μ hm
  obtain ⟨w,hc⟩ := hl L N hf g μ hh hm a ha x y (hb L x y).1
  rw [← upper_value,← lower_value]
  exact ⟨(residue_comparison g w _ (hc t ht).1).trans (hb L x y).2,
    (residue_comparison g w _ (hc t ht).2).trans (hb L x y).2⟩

namespace StripBound

variable {K : ℝ}

theorem pole (h : StripBound K) (L : ℕ) : PoleControl L := by
  intro g hg hh
  have hf := Nat.sub_add_cancel (sites_pos L)
  obtain ⟨_,h1,h2,_⟩ := R8_interior hg
  have hm := (h1.trans h2).le
  have hb := h hf g (right g) hg hh ⟨hm,le_rfl⟩ 0 0
  have ha := h hf g (left g) hg hh ⟨le_rfl,hm⟩ 0 0
  have he : ∀ t, 0 < t → integrated (sites L) g (right g) t (0 : Site L) 0 ≤ K := by
    intro t ht
    simpa only [hf,distance_self,pow_zero,mul_one] using (hb t ht).1
  have hd : ∀ t, 0 < t → remove (sites L-1) g (0 : Site L) ⬝ᵥ
      resolvent L (sites L-1) g (E L (sites L) g-left g) t *ᵥ remove (sites L-1) g (0 : Site L) ≤ K := by
    intro t ht
    have ht' := (ha t ht).2
    rw [tested,hf,distance_self,pow_zero,mul_one] at ht'
    exact ht'
  rw [corridor,le_min_iff,addCost,addCost,hf] at hh
  constructor
  · refine bound_diagonal (by linarith only [hh.1]) _ (remove_nn _ _ _) ?_ hd
    rw [remove_norm,hf,rho_one]; norm_num
  refine bound_diagonal (by linarith only [hh.2]) (create (sites L) g 0)
    (create_nn _ _ _) ?_ he
  rw [create_norm,rho_one]; norm_num

theorem positive (h : StripBound K) (L : ℕ) {g : ℝ} (hg : gm ≤ g) : 0 < corridor L g := by
  exact (h.pole L).positive hg

theorem interior (h : StripBound K) (hf : N+1 = sites L) {g : ℝ} (hg : gm ≤ g) :
    Interior L N g ((left g + right g)/2) ((right g-left g)/2) := by
  have hh := h.positive L hg
  have he : N = sites L - 1 := by omega
  rw [corridor,lt_min_iff,← he,← hf] at hh
  obtain ⟨h1,h2,h3,h4⟩ := R8_interior hg
  exact ⟨hf,by linarith,by linarith only [hh.1],by linarith only [hh.2],by linarith,by linarith⟩

theorem green (h : StripBound K) (hf : N+1 = sites L) {g : ℝ} (hg : gm ≤ g)
    (x y : Site L) (t : ℝ) (ht : 0 < t) :
    integrated (N+1) g ((left g + right g)/2) t x y ≤ K*Advance.ratio^distance x y := by
  have he := R8_width g
  exact (h hf g _ hg (h.positive L hg).le ⟨by linarith only [he],by linarith only [he]⟩ x y t ht).1

theorem decay (h : StripBound K) (hf : N+1 = sites L) {g : ℝ} (hg : gm ≤ g) (x y : Site L) :
    0 ≤ gamma (N+1) g 0 x y ∧
      gamma (N+1) g 0 x y ≤ (K+2*g) * Real.sqrt Advance.ratio ^ distance x y :=
  (h.interior hf hg).from_integral Advance.ratio_pos x y (h.green hf hg x y)

theorem green_zero (h : StripBound K) (hf : N+1 = sites L) {g : ℝ} (hg : gm ≤ g)
    (x y : Site L) :
    Response.integratedPlus (N+1) g ((left g + right g)/2) x y ≤ K*Advance.ratio^distance x y := by
  let μ := (left g + right g)/2
  have hu : 0 < (right g-left g)/2 := by linarith only [R8_width g]
  have hm := (h.interior hf hg).right
  rw [addCost] at hm
  have he : E L (N+1) g + μ < E L (N+1+1) g := by unfold μ; linarith only [hu,hm]
  have ht : ContinuousAt (fun t => integrated (N+1) g μ t x y) 0 := by
    simp only [integrated,resolvent_diag]
    unfold ContinuousAt
    apply tendsto_finsetSum
    intro i _
    have hd : energies L (N+1+1) g i-(E L (N+1) g+μ) + 0 ≠ 0 := by
      rw [add_zero]; exact (sub_pos.mpr (he.trans_le (E_le _ _ _ _))).ne'
    exact ((continuousAt_const.add continuousAt_id).inv₀ hd).mul continuousAt_const
  apply le_of_tendsto (ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact h.green hf hg x y t ht'

theorem separated (h : StripBound K) (hk : 0 < K) (hf : N+1 = sites L)
    {g : ℝ} (hg : gm ≤ g) : Response.Separated L (N+1) g (K*Advance.ratio^(L/2)) := by
  apply Response.separated_of_integrated (h.interior hf hg) (gm_pos.trans_le hg)
    (by linarith only [R8_width g])
  intro x y hd
  exact (h.green_zero hf hg x y).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one Advance.ratio_pos.le Advance.ratio_lt.le hd) hk.le)

theorem drude_limit (h : StripBound K) (hk : 0 < K) {g : ℝ} (hg : gm ≤ g) (j : ℕ → Axis) :
    Tendsto (fun L => drude L (sites L) g 0 (j L)) atTop (𝓝 0) := by
  apply Response.drude_tendsto (C := K) Advance.ratio_pos.le Advance.ratio_lt _ j
  intro L
  have hf := Nat.sub_add_cancel (sites_pos L)
  simpa only [hf] using h.separated hk hf hg

theorem stiffness_limit (h : StripBound K) (hk : 0 < K) {t U : ℝ}
    (ht : 0 < t) (hg : gm ≤ U/t) (j : ℕ → Axis) :
    Tendsto (fun L => stiffness L (sites L) t U 0 (j L)) atTop (𝓝 0) := by
  simpa only [ground_optical _ _ ht,div_mul_cancel₀ _ ht.ne',zero_mul] using
    (h.drude_limit hk hg j).mul_const t

end StripBound

end Mott
