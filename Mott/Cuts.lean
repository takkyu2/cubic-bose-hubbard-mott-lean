module

public import Mott.Cyclic

/-! Activity at a cut of the ordered event times. Repeated positive segments have no imposed multiplicity bound. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

abbrev Event (n : ℕ) := Fin (n+1)
abbrev Done (n : ℕ) := Finset (Event n)

structure Rates where
  p : ℕ
  γ : ℕ
  β : ℕ
  marked : Bool
  pos : 0 < p
  lt : p < 10000
  onset : β ≤ 10000

def lower : Rates := ⟨5935,9982,9844,true,by decide,by decide,by decide⟩
def upper : Rates := ⟨5975,9982,9844,true,by decide,by decide,by decide⟩

variable {C D : Type} [DecidableEq C] [DecidableEq D] {n : ℕ}

/-- All labels in S have happened, including the most recent event. -/
def up (S : Done n) : Finset (Fin n) := univ.filter fun i => i.castSucc ∈ S ∧ i.succ ∉ S
def down (S : Done n) : Finset (Fin n) := univ.filter fun i => i.castSucc ∉ S ∧ i.succ ∈ S

@[simp] theorem mem_up (S : Done n) (i : Fin n) :
    i ∈ up S ↔ i.castSucc ∈ S ∧ i.succ ∉ S := by simp [up]

@[simp] theorem mem_down (S : Done n) (i : Fin n) :
    i ∈ down S ↔ i.castSucc ∉ S ∧ i.succ ∈ S := by simp [down]

theorem crossed {S : Done n} (hs : S.Nonempty) (hu : S ≠ univ) :
    (up S).Nonempty ∨ (down S).Nonempty := by
  by_contra h
  rw [not_or] at h
  have same (i : Fin n) : i.castSucc ∈ S ↔ i.succ ∈ S := by
    have h1 := mt (fun hh => (show (up S).Nonempty from ⟨i,(mem_up S i).mpr hh⟩)) h.1
    have h2 := mt (fun hh => (show (down S).Nonempty from ⟨i,(mem_down S i).mpr hh⟩)) h.2
    tauto
  have hh (i : Event n) : i ∈ S ↔ 0 ∈ S := by
    induction i using Fin.induction with
    | zero => rfl
    | succ k ih => exact (same k).symm.trans ih
  obtain ⟨i,hi⟩ := hs
  exact hu (eq_univ_iff_forall.mpr fun j => (hh j).mpr ((hh i).mp hi))

def group (x : Fin n → C) (S : Done n) (i : Fin n) :=
  (up S).filter fun j => x j = x i

def allowed (x : Fin n → C) (S : Done n) : Bool :=
  decide (∀ i ∈ down S, ∀ j ∈ up S ∪ down S, x j = x i → i = j)

def overlap (x : Fin n → C) (S : Done n) :=
  ∑ i ∈ up S, ((group x S i).filter (· < i)).card

def rate (r : Rates) (x : Fin n → C) (S : Done n) : ℕ :=
  r.p*(up S).card + (10000-r.p)*(down S).card + r.γ*overlap x S

theorem rate_pos (r : Rates) (x : Fin n → C) {S : Done n} (hs : S.Nonempty) (hu : S ≠ univ) :
    0 < rate r x S := by
  unfold rate
  rcases crossed hs hu with h|h
  · have h1 := Nat.mul_pos r.pos (card_pos.mpr h)
    omega
  have h1 := Nat.mul_pos (Nat.sub_pos_of_lt r.lt) (card_pos.mpr h)
  omega

/-- The fixed integers represent multiples of one ten-thousandth. -/
def mark (r : Rates) (m : ℕ) (tag : Bool) : ℕ :=
  if r.marked && tag then
    if r.β = 9844 then
      if m = 2 then 8799 else if m = 3 then 9332 else
      if m = 4 then 9607 else if m = 5 then 9760 else
      if m = 6 then 9898 else 10000
    else
      if m = 2 then 8857 else if m = 3 then 9394 else
      if m = 4 then 9673 else if m = 5 then 9794 else
      if m = 6 then 9898 else 10000
  else 10000

def startMark (r : Rates) (x : Fin n → C) (S : Done n) (i : Fin n) :=
  mark r (group x S i).card (decide (∃ j ∈ group x S i, i < j))
def endMark (r : Rates) (x : Fin n → C) (S : Done n) (i : Fin n) :=
  mark r ((group x S i).card+1) (decide (∃ j ∈ group x S i, j < i))

/-- Event-ordering step weight including both marked endpoint corrections (`R2_marked`, `R2_plain`); the rational factor is `num / den`. -/
def rise (r : Rates) (x : Fin n → C) (S : Done n) (i : Fin n) : ℕ × ℕ :=
  let m := (group x S i).card
  if m ≤ 1 then (2,1) else (r.β*(m+1)*startMark r x S i,10000*10000*m)

def beginCost (r : Rates) (x : Fin n → C) (S : Done n) (j : Event n) : ℕ × ℕ :=
  if hj : j.val < n then
    let i : Fin n := ⟨j.val,hj⟩
    if i.succ ∉ S then rise r x S i else (1,1)
  else (1,1)

def endCost (r : Rates) (x : Fin n → C) (S : Done n) (j : Event n) : ℕ :=
  if hj : 0 < j.val then
    let i : Fin n := ⟨j.val-1,by omega⟩
    if i.castSucc ∈ S then endMark r x S i else 10000
  else 10000

theorem rise_den (r : Rates) (x : Fin n → C) (S : Done n) (i : Fin n) :
    0 < (rise r x S i).2 := by
  unfold rise
  dsimp only
  split
  · exact Nat.one_pos
  · next h =>
      have hp : 0 < (group x S i).card := by omega
      simp only
      positivity

theorem begin_den (r : Rates) (x : Fin n → C) (S : Done n) (j : Event n) :
    0 < (beginCost r x S j).2 := by
  unfold beginCost
  split
  · dsimp only
    split
    · exact rise_den _ _ _ _
    · exact Nat.one_pos
  exact Nat.one_pos

theorem start_multiple {x : Fin n → C} {S : Done n} {i : Fin n} (hi : i ∈ up S)
    (h : ∃ j ∈ group x S i, i < j) : 2 ≤ (group x S i).card := by
  obtain ⟨j,hj,hij⟩ := h
  exact one_lt_card.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,j,hj,hij.ne⟩

theorem end_multiple {x : Fin n → C} {S : Done n} {i : Fin n}
    (h : ∃ j ∈ group x S i, j < i) : 2 ≤ (group x S i).card+1 := by
  obtain ⟨j,hj,_⟩ := h
  exact Nat.succ_le_succ (card_pos.mpr ⟨j,hj⟩)

end Mott.Walk
