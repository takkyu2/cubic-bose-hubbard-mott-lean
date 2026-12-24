module

public import Mott.Presence

/-! Exact integer factors for the time-ordered return integral, without rounding individual endpoint prices. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

variable {C : Type} [DecidableEq C] {r : Rates} {s : Fin n → C} {v : ℕ}

/-- Integer multiple of the begin factor. Every possible positive denominator
through 15 sites divides common, and den includes two factors of 10,000. -/
def startPay (r : Rates) (m : ℕ) (tag : Bool) :=
  if m ≤ 1 then 2*den else r.β*(m+1)*mark r m tag*(common/m)

def beginPay (r : Rates) (s : Fin n → C) (S : Done n) (j : Event n) :=
  if hj : j.val < n then
    let i : Fin n := ⟨j.val,hj⟩
    if i.succ ∉ S then
      startPay r (group s S i).card (decide (∃ k ∈ group s S i, i < k))
    else den
  else den

theorem mark_limit (r : Rates) (m : ℕ) (t : Bool) : mark r m t ≤ 10000 := by
  unfold mark
  split_ifs <;> decide

theorem end_limit (r : Rates) (s : Fin n → C) (S : Done n) (j : Event n) :
    endCost r s S j ≤ 10000 := by
  unfold endCost
  split
  · dsimp only; split
    · exact mark_limit _ _ _
    exact le_rfl
  exact le_rfl

theorem start_limit (r : Rates) (m : ℕ) (hm : m ≤ 15) (t : Bool) :
    startPay r m t ≤ 16*den := by
  unfold startPay
  split
  · decide
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r.onset
    (Nat.succ_le_succ hm)) (mark_limit r m t)) (Nat.div_le_self common m)).trans (by decide)

theorem begin_limit (hn : n ≤ 15) (r : Rates) (s : Fin n → C) (S : Done n) (j : Event n) :
    beginPay r s S j ≤ 16*den := by
  unfold beginPay
  split
  · dsimp only; split
    · exact start_limit _ _ ((count_le _).trans hn) _
    decide
  decide

theorem divides_common (hm : 1 ≤ a) (ha : a ≤ 15) : a ∣ common := by
  interval_cases a <;> decide

theorem pay_exact (hn : n ≤ 15) (r : Rates) (s : Fin n → C) (S : Done n) (j : Event n) :
    (beginCost r s S j).2 * beginPay r s S j = den * (beginCost r s S j).1 := by
  unfold beginCost beginPay
  split
  · dsimp only; split
    · unfold rise startPay
      dsimp only
      split
      · simp [mul_comm]
      · next hh =>
        have hd := divides_common (Nat.le_of_not_ge hh) ((count_le _).trans hn)
        have he := Nat.mul_div_cancel' hd
        have hu (m t : ℕ) (h : m * (common/m) = common) :
            10000*10000*m*(t*(common/m)) = den*t := by
          unfold den
          rw [show 10000*10000*m*(t*(common/m)) = 10000*10000*(m*(common/m))*t by ring,h]
        exact hu _ _ he
    simp
  simp

end Mott.Walk.Lanes
