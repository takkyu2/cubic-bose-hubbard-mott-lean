module

public import Mott.Coefficients

/-! Read the predecessor and apply the end mark only on the chronological side of the completed segment. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

variable {C : Type} [DecidableEq C] {r : Rates} {s : Fin n → C} {v : ℕ}

def prior (j : Event n) (v : ℕ) :=
  (v <<< (width * 2^j.val)) &&& present width (n+1) j.val

def prevVal (j : Event n) (v : ℕ) (S : Done n) :=
  if j ∈ S then col width v (S.erase j) else 0

theorem prior_ok (j : Event n) (v : ℕ) : Read width (prior j v) (prevVal j v) := by
  intro S
  rw [prior,prevVal,col,(present_ok width_pos j S).select]
  split
  · next hj => exact erase_shift hj _ _
  rfl

theorem Sized.prev (h : Sized n r v) (j : Event n) (S : Done n) :
    prevVal j v S ≤ rangeMax := by
  rw [prevVal]
  split
  · exact h.bound _
  exact Nat.zero_le _

def endBits (s : Fin n → C) (i : Fin n) :=
  present width (n+1) i.val &&& activeBefore width s i

def ifMask (b x y : ℕ) := if b = 0 then y else mux b x y

theorem ifMask_eq (b x y : ℕ) : ifMask b x y = mux b x y := by
  unfold ifMask; split
  · next h => simp [h,mux]
  rfl

def endField (r : Rates) (s : Fin n → C) (j : Event n) (t : ℕ) :=
  if hj : 0 < j.val then
    let i : Fin n := ⟨j.val-1,by omega⟩
    ifMask (endBits s i)
      (grouped s i (activeBefore width s i) t (fun m b => mark r (m+1) b)) (10000*t)
  else 10000*t

theorem endField_ok {f : Done n → ℕ} (r : Rates) (s : Fin n → C) (j : Event n)
    (hn : n ≤ 15) (ht : Read width x f) (hb : ∀ S, f S ≤ rangeMax) :
    Read width (endField r s j x) (fun S => endCost r s S j * f S) := by
  have hz := ht.scale (a := 10000) (fun S =>
    lt_of_le_of_lt (Nat.mul_le_mul_left 10000 (hb S)) (by decide))
  by_cases hj : 0 < j.val
  · let i : Fin n := ⟨j.val-1,by omega⟩
    have hg : Valid width (activeBefore width s i)
        (fun S : Done n => ∃ k ∈ group s S i, k < i) := fun S => shows_before width_pos _ S i
    have hg' := grouped_ok (s := s) (i := i) (price := fun m b => mark r (m+1) b) hn hg ht
      (fun k _ b S => lt_of_le_of_lt (Nat.mul_le_mul (mark_limit r (k+1) b) (hb S)) (by decide))
    have hq := ((present_ok width_pos i.castSucc).and hg).mux hg' hz
    rw [endField,dite_eq_left hj]
    dsimp only
    rw [ifMask_eq]
    apply hq.congr
    intro S
    simp only [endCost,dite_eq_left hj,endMark,i]
    split_ifs <;> simp_all only [mark] <;> grind
  simpa only [endField,endCost,dite_eq_right hj] using hz

end Mott.Walk.Lanes
