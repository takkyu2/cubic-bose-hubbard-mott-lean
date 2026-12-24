module

public import Mott.Distance
public import Mott.Contraction

/-! Volume-uniform exponential decay on the torus and the zero condensate limit. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

/-- A base sector with exactly one boson per site and an interior chemical potential. -/
structure Interior (L N : ℕ) (g μ b : ℝ) : Prop where
  filling : N+1 = sites L
  nonneg : 0 ≤ b
  left : addCost L N g + b ≤ μ
  right : μ + b ≤ addCost L (N+1) g
  pos : 0 < μ
  sub : 0 < g-μ

variable {g μ b : ℝ}

theorem interior_L12 (hN : N+1 = sites L) (hg : threshold < g) :
    Interior L N g (centre g) (width g / 2) where
  filling := hN
  nonneg := by have := width_pos hg; positivity
  left := by linarith only [below (show N < sites L by omega) hg]
  right := above (ge_of_eq hN) hg
  pos := by unfold centre; linarith only [threshold_gt,hg]
  sub := by unfold centre; linarith only [threshold_gt,hg]

def BoundedAt (N : ℕ) (g μ : ℝ) (x y : Site L) (D : ℝ) : Prop :=
  ∀ s, 0 ≤ s → plus (N+1) g μ y s (ann (N+1) x) ≤ D ∧ minus N g μ y s (ann N x) ≤ D

theorem Interior.time (h : Interior L N g μ b) (x y : Site L) {s : ℝ} (hs : 0 ≤ s) :
    plus (N+1) g μ y s (ann (N+1) x) ≤ 2*Real.exp (-b*s) ∧
    minus N g μ y s (ann N x) ≤ Real.exp (-b*s) := by
  have hr : rho L (N+1) = 1 := by rw [h.filling,rho_one]
  have hu := plus_est hs h.right x y
  have hl := minus_est hs h.left x y
  rw [hr] at hu hl
  constructor <;> linarith

theorem Interior.flat (h : Interior L N g μ b) (x y : Site L) : BoundedAt N g μ x y 2 := by
  intro s hs
  have ht := h.time x y hs
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr h.nonneg) hs)
  constructor <;> linarith

theorem Interior.decay (h : Interior L N g μ b) (y : Site L) (n : ℕ) :
    ∀ x : Site L, n ≤ distance x y → BoundedAt N g μ x y (ratio g μ ^ n * 2) := by
  induction n with
  | zero => intro x _; simpa using h.flat x y
  | succ n ih =>
    intro x hx
    have hd : x ≠ y := by rintro rfl; rw [distance_self] at hx; omega
    have h1 (j : Axis) := ih (x+step L j) (by have := (distance_move x y j).1; omega)
    have h2 (j : Axis) := ih (x-step L j) (by have := (distance_move x y j).2; omega)
    rw [pow_succ',mul_assoc]
    intro s hs
    refine contract hd h.pos h.sub (fun t ht => (h.flat x y t ht).1)
      (fun t ht => (h.flat x y t ht).2) ?_ ?_ s hs
    · exact fun t ht => incident_le _ _ fun j => ⟨(h1 j t ht).1,(h2 j t ht).1⟩
    · exact fun t ht => incident_le _ _ fun j => ⟨(h1 j t ht).2,(h2 j t ht).2⟩

theorem Interior.equal_time (h : Interior L N g μ b) (x y : Site L) :
    0 ≤ gamma (N+1) g 0 x y ∧ gamma (N+1) g 0 x y ≤ ratio g μ ^ distance x y * 2 := by
  rw [← minus_at_zero N g μ x y]
  exact ⟨(minus_pos N g μ y le_rfl).nn (ann_nonneg x),
    (h.decay y _ x le_rfl 0 le_rfl).2⟩

theorem spatial_L12 {g : ℝ} (hg : threshold < g) (x y : Site L) :
    0 ≤ gamma (sites L) g 0 x y ∧
    gamma (sites L) g 0 x y ≤ ratio g (centre g) ^ distance x y * 2 := by
  have hf := Nat.sub_add_cancel (sites_pos L)
  simpa only [hf] using (interior_L12 hf hg).equal_time x y

theorem q_L12 (L : ℕ) {g : ℝ} (hg : threshold < g) :
    q L (sites L) g 0 ≤ (2/(1-ratio g (centre g)))^3 * 2 / volume L := by
  have hv := volume_pos L
  have he : (sites L : ℝ) = volume L := (volume_sites _).symm
  rw [q,he]
  rw [div_le_div_iff₀ (by positivity) hv]
  have hs (x : Site L) : ∑ y, gamma (sites L) g 0 x y ≤ (2/(1-ratio g (centre g)))^3 * 2 := by
    refine (sum_le_sum fun y _ => (spatial_L12 hg x y).2).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (distance_sum (ratio_pos hg).le (ratio_lt hg) x)
      (by norm_num)
  have ht := sum_le_sum (s := univ) (fun x _ => hs x)
  rw [sum_const,card_univ,nsmul_eq_mul,← show volume L = (Fintype.card (Site L) : ℝ) by rfl] at ht
  exact (mul_le_mul_of_nonneg_right ht hv.le).trans_eq (by ring)

theorem volume_atTop : Tendsto volume atTop atTop := by
  have h : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono _ h
  intro L
  rw [volume_eq]
  nlinarith [Nat.cast_nonneg (α := ℝ) L,sq_nonneg (L:ℝ),
    pow_nonneg (Nat.cast_nonneg (α := ℝ) L) 3]

theorem no_condensate_L12 {g : ℝ} (hg : threshold < g) :
    Tendsto (fun L => q L (sites L) g 0) atTop (𝓝 0) :=
  squeeze_zero (fun L => (q_bounds L (sites_pos L) g 0).1) (fun L => q_L12 L hg)
    (tendsto_const_nhds.div_atTop volume_atTop)

end Mott
