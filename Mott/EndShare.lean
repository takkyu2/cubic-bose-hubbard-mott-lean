module

public import Mott.Funds
public import Mott.LegCost

/-! Wiring switching (`R1`) and the high-side occupation bounds (`R2_plain`, `R2_marked`) before summing over background histories. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

open Walk Walk.Advance

variable {C : Type} {p a b v : V} {w : Wiring V} {F : Board V C} {e f : Port V}

section
omit [DecidableEq V]

theorem line_pos (hw : Good F w) (he : relevant F p w e) : 1 ≤ (line F p w e).card :=
  card_pos.mpr ⟨_,hw.mem he⟩

theorem mark_multiple (hw : Good F w) (he : relevant F p w e) (hm : marked F p w e) :
    2 ≤ (line F p w e).card := by
  have h : ∃ i ∈ line F p w e, i ≠ owner w e := by
    cases e with
    | inl x =>
      obtain ⟨i,hi,hx⟩ := (show ∃ i ∈ line F p w (.inl x), rank p w x < rank p w i from hm)
      exact ⟨i,hi,fun eq => hx.ne (congrArg _ eq.symm)⟩
    | inr y =>
      obtain ⟨i,hi,hy⟩ := (marked_end y hw he).mp hm
      exact ⟨i,hi,fun eq => hy.ne (congrArg _ eq)⟩
  obtain ⟨i,hi,hne⟩ := h
  exact one_lt_card.mpr ⟨_,hi,_,hw.mem he,hne⟩

theorem full_cost {m : ℕ} (hm : 1 ≤ m) (flag : Bool) :
    endFactor fullHeight m flag = Real.sqrt (height m) * (if flag then saving m else 1) := by
  have h : load fullHeight m = height m := by
    rw [load]
    split
    · rw [show m=1 by omega]; norm_num [height]
    rw [show (fullHeight.β:ℝ)/10000 = 1 by norm_num [fullHeight],one_mul]
  rw [endFactor,leg,h,full_mark]

def endShare (F : Board V C) (p : V) (w : Wiring V) (e : Port V) :=
  endFactor fullHeight (line F p w e).card (decide (marked F p w e))

theorem endShare_bound (hw : Good F w) (he : relevant F p w e) :
    Real.sqrt (height (active F w e).card) * chargeAt F p w e ≤ endShare F p w e := by
  have hp := line_pos hw he
  have hk : (line F p w e).card ≤ (active F w e).card := by
    rw [← balance F p]; omega
  rw [endShare,full_cost hp,chargeAt]
  by_cases hm : marked F p w e
  · simp only [hm,decide_true,ite_true]
    exact saved_norm_marked (mark_multiple hw he hm) hk
  simp only [hm,decide_false,Bool.false_eq_true,ite_false,mul_one]
  have h : ((spare F p w e).card:ℝ) =
      (active F w e).card - ((line F p w e).card:ℝ) := by
    rw [eq_sub_iff_add_eq,add_comm]; exact_mod_cast balance F p w e
  rw [h]
  exact saved_norm hp hk

theorem shrink (hw : Good F w) (p : V) :
    (∏ e ∈ slots F p w, Real.sqrt (height (active F w e).card)) * totalWeight F p w ≤
      ∏ e ∈ slots F p w, endShare F p w e := by
  rw [totalWeight,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (charge_nn _ _ _ _))
    (fun _ hi => endShare_bound hw (mem_slots.mp hi))

end

/-- Static version of the redistribution. Each matching has the same
original amplitude, so wiring switching (`R1`) and the endpoint bounds apply before any summation
over hopping histories. -/
theorem redistribute (F : Board V C) (p : V) (A : ℝ) (ha : 0 ≤ A)
    (f : Wiring V → ℝ) (hf : ∀ w, Good F w → 0 ≤ f w)
    (split : ∀ w, Good F w → A = f w * ∏ e ∈ slots F p w, Real.sqrt (height (active F w e).card)) :
    (assignments F).card * A ≤ ∑ w ∈ assignments F, f w * ∏ e ∈ slots F p w, endShare F p w e := by
  apply le_trans (mul_le_mul_of_nonneg_right (R1 F p) ha)
  rw [sum_mul]
  refine sum_le_sum fun w hw => ?_
  have h := mem_assignments.mp hw
  rw [split _ h,mul_comm (totalWeight _ _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (shrink h p) (hf w h)

end Mott.Switching
