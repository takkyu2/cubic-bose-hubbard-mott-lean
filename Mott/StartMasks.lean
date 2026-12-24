module

public import Mott.EndMasks

/-! Apply the exact start factor to the end-adjusted predecessors, including a unique-site shortcut. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

variable {C : Type} [DecidableEq C] {r : Rates} {s : Fin n → C} {v : ℕ}

def firstField (r : Rates) (s : Fin n → C) (i : Fin n) (t : ℕ) :=
  if freq s i ≤ 1 then 2*den*t
  else grouped s i (activeAfter width s i) t (startPay r)

def startField (r : Rates) (s : Fin n → C) (j : Event n) (t : ℕ) :=
  if hj : j.val < n then
    let i : Fin n := ⟨j.val,hj⟩
    mux (stripe width (n+1) i.succ.val) (firstField r s i t) (den*t)
  else den*t

theorem firstField_ok {f : Done n → ℕ} (r : Rates) (s : Fin n → C) (i : Fin n)
    (hn : n ≤ 15) (ht : Read width x f) (hb : ∀ S, f S ≤ 10000*rangeMax) :
    Read width (firstField r s i x) (fun S => startPay r (group s S i).card
      (decide (∃ j ∈ group s S i, i < j))*f S) := by
  rw [firstField]
  split
  · next h =>
    apply (ht.scale (a := 2*den) (fun S =>
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (hb S)) (by decide))).congr
    intro S
    rw [startPay,ite_eq_left ((group_le _ S _).trans h)]
  have hg : Valid width (activeAfter width s i)
      (fun S : Done n => ∃ j ∈ group s S i, i < j) := fun S => shows_after width_pos _ S i
  exact grouped_ok hn hg ht (fun k hk b S =>
    lt_of_le_of_lt (Nat.mul_le_mul (start_limit r k hk b) (hb S)) (by decide))

theorem startField_ok {f : Done n → ℕ} (r : Rates) (s : Fin n → C) (j : Event n)
    (hn : n ≤ 15) (ht : Read width x f) (hb : ∀ S, f S ≤ 10000*rangeMax) :
    Read width (startField r s j x) (fun S => beginPay r s S j * f S) := by
  have hz := ht.scale (a := den) (fun S =>
    lt_of_le_of_lt (Nat.mul_le_mul_left den (hb S)) (by decide))
  by_cases hj : j.val < n
  · let i : Fin n := ⟨j.val,hj⟩
    have hh : Valid width (stripe width (n+1) i.succ.val) (fun S : Done n => i.succ ∉ S) :=
      fun S => Shows.of_flag (read_stripe width_pos S i.succ)
    rw [startField,dite_eq_left hj]
    apply (hh.mux (firstField_ok r s i hn ht hb) hz).congr
    intro S
    simp only [beginPay,dite_eq_left hj,i,ite_mul]
  simpa only [startField,beginPay,dite_eq_right hj] using hz

def flow (r : Rates) (s : Fin n → C) (v : ℕ) (j : Event n) :=
  startField r s j (endField r s j (prior j v))

def due (r : Rates) (s : Fin n → C) (v : ℕ) (j : Event n) (S : Done n) :=
  beginPay r s S j * (endCost r s S j * prevVal j v S)

theorem Sized.flow_ok (h : Sized n r v) (s : Fin n → C) (j : Event n) :
    Read width (flow r s v j) (due r s v j) :=
  startField_ok r s j h.len (endField_ok r s j h.len (prior_ok j v) (h.prev j))
    (fun S => Nat.mul_le_mul (end_limit r s S j) (h.prev _ S))

end Mott.Walk.Lanes
