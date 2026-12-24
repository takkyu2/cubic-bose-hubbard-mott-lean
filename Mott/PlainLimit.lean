module

public import Mott.Ordinary
public import Mott.Uniform

/-! Enumeration-free plateau and decay consequences (`L12`) downstream of the regulated open-line comparison, with an independent direct insertion check. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Bath.Plain

open Walk Walk.Advance Kernel

variable {L n m : ℕ} {a : Costs}

open Filter Topology
variable {g t U : ℝ}

theorem spatial (hg : threshold < g) (x y : Site L) :
    0 ≤ gamma (sites L) g 0 x y ∧
      gamma (sites L) g 0 x y ≤ Mott.ratio g (centre g)^distance x y * 2 := by
  have hf := Nat.sub_add_cancel (sites_pos L)
  simpa only [hf] using (interior hf hg).equal_time x y

theorem fraction (hg : threshold < g) (L : ℕ) :
    q L (sites L) g 0 ≤ (2/(1-Mott.ratio g (centre g)))^3 * 2 / volume L := by
  rw [mul_comm _ (2:ℝ)]
  apply StripBound.q_estimate (Mott.ratio_pos hg).le (Mott.ratio_lt hg) (by norm_num)
  intro x y
  rw [mul_comm (2:ℝ)]
  exact (spatial hg x y).2

theorem no_order (hg : threshold < g) :
    Tendsto (fun L => q L (sites L) g 0) atTop (𝓝 0) :=
  squeeze_zero (fun L => (q_bounds L (sites_pos L) g 0).1) (fraction hg)
    (tendsto_const_nhds.div_atTop volume_atTop)

theorem drude_zero (hg : threshold < g) (j : ℕ → Axis) :
    Tendsto (fun L => drude L (sites L) g 0 (j L)) atTop (𝓝 0) := by
  apply Response.drude_tendsto (C := 2/(width g/2))
    (Mott.ratio_pos hg).le (Mott.ratio_lt hg) _ j
  intro L
  have hn := Nat.sub_add_cancel (sites_pos L)
  have h := interior hn hg
  rw [← hn]
  apply Response.Separated.estimate h (by linarith only [threshold_gt,hg])
  intro x u hu
  have hw : 0 < width g/2 := by have := width_pos hg; positivity
  refine ⟨_,_,Response.integrate_decay hw (Mott.ratio g (centre g)^(L/2) * 2),
    le_of_eq (by ring),?_⟩
  intro s hs
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (h.decay u _ x hu s hs).1 (Real.exp_pos _).le

theorem stiffness_zero (ht : 0 < t) (hg : threshold < U/t) (j : ℕ → Axis) :
    Tendsto (fun L => stiffness L (sites L) t U 0 (j L)) atTop (𝓝 0) := by
  simpa only [ground_optical _ _ ht,div_mul_cancel₀ _ ht.ne',zero_mul] using
    (drude_zero hg j).mul_const t

end Mott.Bath.Plain
