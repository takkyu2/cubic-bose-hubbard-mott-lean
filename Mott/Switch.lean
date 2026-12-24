module

public import Mathlib

/-! Pointwise bosonic edge factors for arbitrary occupancies, including the marked switching bounds (`R2_plain`, `R2_marked`). -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

def height (m : ℕ) : ℝ := (m+1 : ℝ) / (2*m)
/-- A positive switching probability up to height six. Heights above
six are handled by monotonicity, with no cutoff on the occupancy. -/
def speed (m : ℕ) : ℝ :=
  if m = 2 then 15470/100000 else if m = 3 then 6066/100000 else
  if m = 4 then 3279/100000 else if m = 5 then 2062/100000 else
  if m = 6 then 1418/100000 else 0
def saving (m : ℕ) : ℝ :=
  if m = 2 then 8857/10000 else if m = 3 then 9394/10000 else
  if m = 4 then 9673/10000 else if m = 5 then 9794/10000 else
  if m = 6 then 9898/10000 else 1

/-- Marked endpoint upper factors after fractional scaling. -/
def heldMark (m : ℕ) : ℝ :=
  if m = 2 then 8799/10000 else if m = 3 then 9332/10000 else
  if m = 4 then 9607/10000 else if m = 5 then 9760/10000 else
  if m = 6 then 9898/10000 else 1

theorem height_anti {k m : ℕ} (hm : 0 < m) (hk : m ≤ k) : height k ≤ height m := by
  have hk' := hm.trans_le hk
  unfold height
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show (m:ℝ) ≤ k by exact_mod_cast hk]

theorem height_pos {m : ℕ} (hm : 0 < m) : 0 < height m := by unfold height; positivity

theorem saving_bounds (m : ℕ) : 0 < saving m ∧ saving m ≤ 1 := by
  unfold saving
  split_ifs <;> norm_num

theorem held_bounds (m : ℕ) : 0 < heldMark m ∧ heldMark m ≤ 1 := by
  unfold heldMark
  split_ifs <;> norm_num

theorem saving_plain {m : ℕ} (h : 6 < m) : saving m = 1 := by
  unfold saving; split_ifs <;> first | rfl | omega

theorem heldMark_plain {m : ℕ} (h : 6 < m) : heldMark m = 1 := by
  unfold heldMark; split_ifs <;> first | rfl | omega

theorem speed_plain {m : ℕ} (h : 6 < m) : speed m = 0 := by
  unfold speed; split_ifs <;> first | rfl | omega

theorem R2_plain {k m : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) :
    height k * (1+((k:ℝ)-m)*speed k)^2 ≤ height m := by
  by_cases h : k ≤ 6
  · have hh := hm.trans hk
    interval_cases k <;> interval_cases m <;> norm_num [height,speed]
  simpa [speed_plain (show 6 < k by omega)] using height_anti hm hk

theorem mark_monotone {k m : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) :
    height k * (saving k)^2 ≤ height m * (saving m)^2 := by
  by_cases h : k ≤ 6
  · have hh := hm.trans hk
    interval_cases k <;> interval_cases m <;> norm_num [height,saving]
  rw [saving_plain (show 6 < k by omega),one_pow,mul_one]
  by_cases h' : m ≤ 6
  · refine (height_anti (m := 7) (by decide) (by omega : 7 ≤ k)).trans ?_
    interval_cases m <;> norm_num [height,saving]
  rw [saving_plain (show 6 < m by omega),one_pow,mul_one]
  exact height_anti (by omega) hk

theorem held_monotone {k m : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) :
    height k * (heldMark k)^2 ≤ height m * (heldMark m)^2 := by
  by_cases h : k ≤ 6
  · have hh := hm.trans hk
    interval_cases k <;> interval_cases m <;> norm_num [height,heldMark]
  rw [heldMark_plain (show 6 < k by omega),one_pow,mul_one]
  by_cases h' : m ≤ 6
  · refine (height_anti (m := 7) (by decide) (by omega : 7 ≤ k)).trans ?_
    interval_cases m <;> norm_num [height,heldMark]
  rw [heldMark_plain (show 6 < m by omega),one_pow,mul_one]
  exact height_anti (by omega) hk

theorem R2_marked {k m : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) :
    height k * (1-speed k)^2 ≤ height m * (saving m)^2 := by
  apply le_trans _ (mark_monotone hm hk)
  apply mul_le_mul_of_nonneg_left _ (height_pos (by omega)).le
  by_cases h : k ≤ 6
  · have hh := hm.trans hk
    interval_cases k <;> norm_num [speed,saving]
  simp [speed_plain (show 6 < k by omega),saving_plain (show 6 < k by omega)]

theorem height_times {k : ℕ} (hk : 1 ≤ k) (j : ℕ) : 0 < height (k+j) :=
  height_pos (by omega)

/-- Wall-retaining background-jump factor when an open particle line is already present. -/
theorem remainder_hop {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    ((k:ℝ)+1) * height (k+j) / height k ≤ (3/2) * k := by
  have he : 2 ≤ k+j := by omega
  have hd : height (k+j) ≤ 3/4 :=
    (height_anti (by decide) he).trans_eq (by norm_num [height])
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ (height_pos hk)]
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (k:ℝ)+1)).trans_eq
    (by unfold height; field_simp; ring)

theorem saved_norm {k m : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) :
    Real.sqrt (height k) * (1+((k:ℝ)-m)*speed k) ≤ Real.sqrt (height m) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,Real.sq_sqrt (height_pos (hm.trans hk)).le,Real.sq_sqrt (height_pos hm).le]
  exact R2_plain hm hk

theorem saved_norm_marked {k m : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) :
    Real.sqrt (height k) * (1-speed k) ≤ Real.sqrt (height m)*saving m := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (saving_bounds _).1.le)
  rw [mul_pow,mul_pow,Real.sq_sqrt (height_pos (by omega : 0 < k)).le,
    Real.sq_sqrt (height_pos (by omega : 0 < m)).le]
  exact R2_marked hm hk

end Mott.Walk
