module

public import Mott.Consequences

/-! Closed chemical interval and uniform bounds on the unbounded coupling half-line. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.StripBound

open Refined

variable {g K : ℝ}

/-- Keep the margin in the nearest two addition costs when summing the steps. -/
theorem buffered (hg : gm ≤ g) (L : ℕ) :
    plateau L g ((left g + right g)/2) (right g-left g + 2*corridor L g) := by
  have hl := min_le_left (left g - addCost L (sites L-1) g) (addCost L (sites L) g - right g)
  have hr := min_le_right (left g - addCost L (sites L-1) g) (addCost L (sites L) g - right g)
  have hm := (addCost_mono L (gm_pos.trans_le hg)).monotone
  unfold corridor
  apply from_steps (F := fun n => E L n g)
  · intro k hk
    change addCost L k g ≤ _
    apply (hm (show k ≤ sites L-1 by omega)).trans
    linarith only [hl]
  intro k hk
  change _ ≤ addCost L k g
  apply le_trans _ (hm hk)
  linarith only [hr]

/-- Both edges of the common closed interval lie strictly inside each box's plateau. -/
theorem endpoints (h : StripBound K) (hg : gm ≤ g) (L : ℕ) {m : ℝ}
    (hm : m ∈ Set.Icc (left g) (right g)) (k : ℕ) (hne : k ≠ sites L) :
    E L (sites L) g - m * sites L < E L k g - m * k := by
  apply plateau_unique (buffered hg L) _ _ hne
  rw [abs_lt]
  constructor <;> linarith only [hm.1,hm.2,h.positive L hg]

theorem q_estimate {C r : ℝ} (hr : 0 ≤ r) (ht : r < 1) (hc : 0 ≤ C) (L : ℕ)
    (h : ∀ x y : Site L, gamma (sites L) g 0 x y ≤ C * r^distance x y) :
    q L (sites L) g 0 ≤ C * (2/(1-r))^3 / volume L := by
  have hv := volume_pos L
  rw [q,← volume_sites,div_le_div_iff₀ (by positivity) hv]
  have hs (x : Site L) : ∑ y, gamma (sites L) g 0 x y ≤ C * (2/(1-r))^3 := by
    apply le_trans (sum_le_sum fun y _ => h x y)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (distance_sum hr ht x) hc
  have hu := sum_le_sum (s := univ) fun x _ => hs x
  rw [sum_const,card_univ,nsmul_eq_mul,← show volume L = (Fintype.card (Site L) : ℝ) by rfl] at hu
  exact (mul_le_mul_of_nonneg_right hu hv.le).trans_eq (by ring)

/-- A single decay rate valid for all couplings in the half-line `g ≥ 1547 / 50`.
For `g ≥ 36` the elementary line bound applies directly, avoiding growth in the prefactor. -/
theorem uniform (h : StripBound K) (hk : 0 < K) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ g ≥ gm, ∀ L,
      (∀ x y : Site L, 0 ≤ gamma (sites L) g 0 x y ∧
        gamma (sites L) g 0 x y ≤ C * r^distance x y) ∧
      q L (sites L) g 0 ≤ C * (2/(1-r))^3 / volume L := by
  let s := Real.sqrt Walk.Advance.ratio
  let r := max s (34/35)
  have hs : 0 < s := Real.sqrt_pos.mpr Walk.Advance.ratio_pos
  have hsr : s ≤ r := le_max_left _ _
  have hr := hs.trans_le hsr
  have ht : r < 1 := max_lt ((Real.sqrt_lt' one_pos).mpr
    (by simpa using Walk.Advance.ratio_lt)) (by norm_num)
  have hc : 0 < K + 72 := by positivity
  refine ⟨K+72,r,hc,hr,ht,?_⟩
  intro g hg L
  suffices hd : ∀ x y : Site L, 0 ≤ gamma (sites L) g 0 x y ∧
      gamma (sites L) g 0 x y ≤ (K+72) * r^distance x y from
    ⟨hd,q_estimate hr.le ht hc.le L fun x y => (hd x y).2⟩
  intro x y
  rcases le_total g 36 with he | he
  · have hf := Nat.sub_add_cancel (sites_pos L)
    have hh := h.decay hf hg x y
    rw [hf] at hh
    refine ⟨hh.1,hh.2.trans ?_⟩
    exact mul_le_mul (by linarith only [he]) (pow_le_pow_left₀ hs.le hsr _)
      (pow_nonneg hs.le _) hc.le
  have ht' : threshold < g := by
    have hb : Real.sqrt 2 < 3/2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    unfold threshold
    linarith only [hb,he]
  have ha : ratio g (centre g) ≤ 34/35 := by
    have h1 : 12/(g-centre g) ≤ 12/21 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by unfold centre; linarith only [he])
    have h2 : 6/centre g ≤ 6/15 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by unfold centre; linarith only [he])
    unfold ratio
    linarith only [h1,h2]
  have hi := spatial_L12 ht' x y
  refine ⟨hi.1,hi.2.trans ?_⟩
  rw [mul_comm _ (2:ℝ)]
  have hp := (ratio_pos ht').le
  exact mul_le_mul (by linarith only [hk]) (pow_le_pow_left₀ hp (ha.trans (le_max_right _ _)) _)
    (pow_nonneg hp _) hc.le

/-- The surface cut estimate is uniform in g without the large-g split. -/
theorem finite_response (h : StripBound K) (hk : 0 < K) (hg : gm ≤ g) (L : ℕ) (j : Axis) :
    0 ≤ drude L (sites L) g 0 j ∧
    drude L (sites L) g 0 j ≤ 8*K * (volume L * Walk.Advance.ratio^(L/2)) := by
  have hf := Nat.sub_add_cancel (sites_pos L)
  have hm := (h.separated hk hf hg).drude_bound j
  rw [hf] at hm
  exact ⟨Response.drude_nonneg _ _ _ _,((le_abs_self _).trans hm).trans_eq (by ring)⟩

theorem uniform_limits (h : StripBound K) (hk : 0 < K) (g : ℕ → ℝ)
    (hg : ∀ L, gm ≤ g L) (j : ℕ → Axis) :
    Tendsto (fun L => q L (sites L) (g L) 0) atTop (𝓝 0) ∧
    Tendsto (fun L => drude L (sites L) (g L) 0 (j L)) atTop (𝓝 0) := by
  obtain ⟨C,r,_,_,_,hd⟩ := h.uniform hk
  constructor
  · exact squeeze_zero (fun L => (q_bounds L (sites_pos L) (g L) 0).1)
      (fun L => (hd (g L) (hg L) L).2) (tendsto_const_nhds.div_atTop volume_atTop)
  refine squeeze_zero (fun L => (h.finite_response hk (hg L) L (j L)).1)
    (fun L => (h.finite_response hk (hg L) L (j L)).2) ?_
  simpa only [mul_zero] using (Response.volume_decay Walk.Advance.ratio_pos.le
    Walk.Advance.ratio_lt).const_mul (8*K)

end Mott.StripBound
