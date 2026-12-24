module

public import Mott.Debits

/-! The inverse operation is determined by the port and one spare line. Sum over its fibers to bound every debit. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {p a b v : V} {w : Wiring V} {F : Board V C} {e f : Port V}
def assignments (F : Board V C) := univ.filter (Good F)

def debts (F : Board V C) (p : V) (e : Port V) :=
  (assignments F).filter fun w => relevant F p w e ∧ marked F p w e

def credits (F : Board V C) (p : V) (e : Port V) :=
  (assignments F).filter fun w => relevant F p w e ∧ ¬marked F p w e

def choices (F : Board V C) (p : V) (e : Port V) :=
  (credits F p e).sigma fun w => spare F p w e

def weightAt (F : Board V C) (p : V) (e : Port V) (w : Wiring V) :=
  Walk.speed (active F w e).card * partialWeight F p w e

def recover (e : Port V) (c : Σ _ : Wiring V, V) := shorten c.1 (owner c.1 e) c.2

@[simp] theorem mem_assignments : w ∈ assignments F ↔ Good F w := by simp [assignments]

@[simp] theorem mem_credits :
    w ∈ credits F p e ↔ Good F w ∧ relevant F p w e ∧ ¬marked F p w e := by
  simp [credits]

@[simp] theorem mem_debts :
    w ∈ debts F p e ↔ Good F w ∧ relevant F p w e ∧ marked F p w e := by
  simp [debts]

omit [DecidableEq V] in
theorem weightAt_nn (F : Board V C) (p : V) (e : Port V) (w : Wiring V) :
    0 ≤ weightAt F p e w := mul_nonneg (speed_bounds _).1 (partial_nn _ _ _ _)

theorem one_credit (hw : w ∈ debts F p e) :
    ∃ z ∈ choices F p e, recover e z = w ∧ weightAt F p e w ≤ weightAt F p e z.1 := by
  obtain ⟨hw,he,hm⟩ := mem_debts.mp hw
  obtain ⟨a,b,s⟩ := select hw he hm
  let z : Σ _ : Wiring V, V := ⟨shorten w a b,b⟩
  have hz : z ∈ choices F p e := by
    unfold choices
    rw [mem_sigma]
    exact ⟨mem_credits.mpr ⟨s.toChange.valid hw,s.relevant_new,s.unmarked_new hw⟩,s.spare_new⟩
  have heq : recover e z = w := by simp only [recover,z,s.owner_new,undo]
  have hle : weightAt F p e w ≤ weightAt F p e z.1 := by
    simp only [weightAt,z,s.toChange.active_card]
    exact mul_le_mul_of_nonneg_left (s.mono hw) (speed_bounds _).1
  exact ⟨z,hz,heq,hle⟩

theorem count_debit (hw : w ∈ debts F p e) :
    weightAt F p e w ≤ ∑ z ∈ choices F p e with recover e z = w, weightAt F p e z.1 := by
  obtain ⟨z,hz,heq,hle⟩ := one_credit hw
  apply le_trans hle
  exact single_le_sum (f := fun c : Σ _ : Wiring V, V => weightAt F p e c.1)
    (fun c _ => weightAt_nn F p e c.1) (mem_filter.mpr ⟨hz,heq⟩)

theorem port_balance (F : Board V C) (p : V) (e : Port V) :
    ∑ w ∈ debts F p e, weightAt F p e w ≤
      ∑ w ∈ credits F p e, (spare F p w e).card * weightAt F p e w := by
  have h : ∑ w ∈ debts F p e, weightAt F p e w ≤
      ∑ c ∈ choices F p e, weightAt F p e c.1 := by
    rw [← sum_fiberwise (choices F p e) (recover e)]
    exact (sum_le_sum fun w hw => count_debit hw).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        sum_nonneg fun _ _ => weightAt_nn _ _ _ _)
  simpa only [choices,sum_sigma,sum_const,nsmul_eq_mul] using h

theorem port_earned (F : Board V C) (p : V) (e : Port V) :
    0 ≤ ∑ w ∈ assignments F,
      if relevant F p w e then (chargeAt F p w e - 1)*partialWeight F p w e else 0 := by
  have h := sub_nonneg.mpr (port_balance F p e)
  rw [credits,debts,sum_filter,sum_filter,← sum_sub_distrib] at h
  apply h.trans
  refine sum_le_sum fun w _ => ?_
  unfold weightAt chargeAt
  by_cases he : relevant F p w e
  · by_cases hm : marked F p w e <;> simp only [he,hm,ite_true,ite_false,not_true_eq_false,
      not_false_eq_true,true_and] <;> exact le_of_eq (by ring)
  simp [he]

/-- Wiring-switching inequality (`R1`) as a finite sum identity and bound.
The proof uses neither randomness nor enumeration of switch histories. -/
theorem R1 (F : Board V C) (p : V) :
    ((assignments F).card : ℝ) ≤ ∑ w ∈ assignments F, totalWeight F p w := by
  have h := sum_nonneg (s := univ) fun e _ => port_earned F p e
  rw [sum_comm] at h
  have he (w : Wiring V) :
      (∑ e, if relevant F p w e then (chargeAt F p w e - 1)*partialWeight F p w e else 0) =
      totalWeight F p w - 1 := by
    rw [← sum_filter,total_identity]
    rfl
  simp only [he,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at h
  exact sub_nonneg.mp h

end Mott.Switching
