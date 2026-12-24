module

public import Mott.Blockage

/-! Control the exact height and the switching mark at each end by the two Hölder factors. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Advance

open Kernel Refined

variable {L n : ℕ}

def fullHeight : Rates := ⟨5935,9982,10000,true,by decide,by decide,by decide⟩

theorem saved_beta : (3/4:ℝ)^θ ≤ β^ℓ := by
  have hb : 0 ≤ β := by norm_num [β]
  apply le_of_pow_le_pow_left₀ (show 250 ≠ 0 by decide) (Real.rpow_nonneg hb _)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/4),← Real.rpow_mul_natCast hb,
    show θ*(250:ℕ)=(13:ℕ) by norm_num [θ],show ℓ*(250:ℕ)=(237:ℕ) by norm_num [ℓ],
    Real.rpow_natCast,Real.rpow_natCast]
  exact R7_power

theorem height_bound (k : ℕ) : load fullHeight k ≤ (load lower k)^ℓ := by
  by_cases h : k ≤ 1
  · rw [load,load,ite_eq_left h,ite_eq_left h,Real.one_rpow]
  have hh := (height_pos (m := k) (by omega)).le
  have hb : 0 ≤ β := by norm_num [β]
  have h1 : (height k)^θ ≤ β^ℓ := by
    apply le_trans _ saved_beta
    apply Real.rpow_le_rpow hh _ (by norm_num [θ])
    apply le_trans (height_anti (by decide : 0 < 2) (by omega))
    norm_num [height]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hh ℓ)
  rw [← Real.rpow_add_of_nonneg hh (by norm_num [θ]) (by norm_num [ℓ]),
    show θ+ℓ=1 by norm_num [θ,ℓ],Real.rpow_one,← Real.mul_rpow hb hh] at h2
  rw [load,load,ite_eq_right h,ite_eq_right h,
    show (fullHeight.β:ℝ)/10000 = 1 by norm_num [fullHeight],
    show (lower.β:ℝ)/10000 = β by norm_num [lower,β],one_mul]
  exact h2

theorem leg_cost (m : ℕ) : leg fullHeight m ≤ (leg lower m)^ℓ := by
  apply le_of_sq_le_sq _ (Real.rpow_nonneg (leg_nn _ _) _)
  rw [load_square,← Real.rpow_mul_natCast (leg_nn _ _),mul_comm ℓ,
    Real.rpow_natCast_mul (leg_nn _ _),load_square]
  exact height_bound m

theorem full_mark (m : ℕ) (b : Bool) :
    rebate fullHeight m b = if b then saving m else 1 := by
  rw [rebate_eq]
  simp [selectedMark,fullHeight]

theorem held_mark (m : ℕ) (b : Bool) :
    rebate lower m b = if b then heldMark m else 1 := by
  rw [rebate_eq]
  simp [selectedMark,lower]

set_option maxHeartbeats 3000000 in
theorem marked_power (m : ℕ) (hm : 2 ≤ m) (hk : m ≤ 6) :
    (load fullHeight m * saving m ^ 2)^250 ≤
      (load lower m * heldMark m ^ 2)^237 := by
  interval_cases m <;> norm_num [load,height,fullHeight,lower,saving,heldMark]

theorem marked_leg (m : ℕ) (hm : 2 ≤ m) (hk : m ≤ 6) :
    endFactor fullHeight m true ≤ (endFactor lower m true)^ℓ := by
  apply le_of_sq_le_sq _ (Real.rpow_nonneg (endFactor_nn _ _ _) _)
  rw [← Real.rpow_mul_natCast (endFactor_nn _ _ _),mul_comm ℓ,
    Real.rpow_natCast_mul (endFactor_nn _ _ _)]
  apply le_of_pow_le_pow_left₀ (show 250 ≠ 0 by decide) (Real.rpow_nonneg (sq_nonneg _) _)
  rw [← Real.rpow_mul_natCast (sq_nonneg _),
    show ℓ*(250:ℕ)=(237:ℕ) by norm_num [ℓ],Real.rpow_natCast]
  simp only [endFactor,mul_pow _ _ 2,load_square,full_mark,held_mark,ite_true]
  exact marked_power m hm hk

theorem end_cost (m : ℕ) (b : Bool) :
    endFactor fullHeight m b ≤ slowFast.geo (endFactor lower m b) 1 := by
  simp only [slowFast,Pair.geo,Real.one_rpow,mul_one]
  by_cases h : b = true ∧ 2 ≤ m ∧ m ≤ 6
  · rw [h.1]
    exact marked_leg _ h.2.1 h.2.2
  have he : rebate fullHeight m b = 1 ∧ rebate lower m b = 1 := by
    rw [full_mark,held_mark]
    by_cases hb : b = true
    · by_cases hm : m ≤ 1
      · interval_cases m <;> simp [saving,heldMark]
      have hg : 6 < m := by
        by_contra! hk
        exact h ⟨hb,by omega,hk⟩
      simp [saving_plain hg,heldMark_plain hg]
    simp [hb]
  rw [endFactor,endFactor,he.1,he.2,mul_one,mul_one]
  exact leg_cost m

theorem launch_cost (x : Route L n) (S : Done n) (i : Fin n) :
    launch fullHeight x S i ≤ slowFast.geo (launch lower x S i) 2 := by
  have h := mul_le_mul_of_nonneg_left
    (end_cost (group x S i).card (startFlag x S i)) (by norm_num : (0:ℝ) ≤ 2)
  rw [launch,launch]
  apply le_trans h
  have e := slowFast.times (show (0:ℝ) ≤ 2 by norm_num) (show (0:ℝ) ≤ 2 by norm_num)
    (endFactor_nn lower (group x S i).card (startFlag x S i)) zero_le_one
  rw [mul_one,slowFast.diag (by norm_num : (0:ℝ) ≤ 2)] at e
  exact e.ge

theorem envelope (x : Route L n) (S : Done n) (i : Event n)
    (h : allowed x S) :
    splitFactor fullHeight x (insert i S) i ≤
      slowFast.geo (splitFactor lower x (insert i S) i) (raw x S i) := by
  let T := insert i S
  by_cases ht : allowed x T
  · have hd := prod_le_prod₀ (s := departure T i) (fun j _ => launch_nn fullHeight x T j)
      (fun j _ => launch_cost x T j)
    have ha := prod_le_prod₀ (s := arrival T i) (fun j _ => land_nn fullHeight x T j)
      (fun j _ => show land fullHeight x T j ≤ slowFast.geo (land lower x T j) 1 from end_cost _ _)
    rw [slowFast.product _ (launch lower x T) (fun _ => 2) (launch_nn _ _ _) (by intros; norm_num),
      prod_const] at hd
    rw [slowFast.product _ (land lower x T) (fun _ => 1) (land_nn _ _ _) (by intros; norm_num),
      prod_const_one] at ha
    have he : departure T i = departure S i := by
      ext j; rw [mem_departure,mem_departure]
      by_cases hj : j.castSucc = i
      · subst i; simp [T,show j.succ ≠ j.castSucc by intro e; have := congrArg Fin.val e; simp at this]
      simp [hj]
    rw [raw,ite_eq_left ⟨h,ht⟩,arise_power,← he,splitFactor,splitFactor,ite_eq_left ht,ite_eq_left ht]
    have hx := slowFast.times (prod_nonneg fun j (_ : j ∈ departure T i) => launch_nn lower x T j)
      (by positivity : (0:ℝ) ≤ 2^(departure T i).card)
      (prod_nonneg fun j (_ : j ∈ arrival T i) => land_nn lower x T j) zero_le_one
    rw [mul_one] at hx
    rw [hx]
    exact mul_le_mul hd ha (prod_nonneg fun j _ => land_nn _ _ _ _)
      (slowFast.nonneg (prod_nonneg fun j _ => launch_nn _ _ _ _) (by positivity))
  rw [splitFactor,ite_eq_right ht]
  exact slowFast.nonneg (splitFactor_nn _ _ _ _) (raw_nn _ _ _)

end Mott.Walk.Advance
