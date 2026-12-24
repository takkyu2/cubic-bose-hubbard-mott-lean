module

public import Mott.Cuts

/-! A kernel-checkable upward integer recurrence for the event-ordering integral, including both marked endpoints. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

variable {C D : Type} [DecidableEq C] [DecidableEq D] {n : ℕ}

/-- Empty to full subset dynamic programming, with the empty set charged once. -/
def tableAux {α : Type} (base : α) (next : (Done n → α) → Done n → α) : ℕ → Done n → α :=
  Nat.rec (motive := fun _ => Done n → α) (fun _ => base) (fun _ v => next v)

theorem table_step {α : Type} (base : α) (next : (Done n → α) → Done n → α)
    (k : ℕ) (S : Done n) : tableAux base next (k+1) S = next (tableAux base next k) S := rfl

def table {α : Type} (base : α) (next : (Done n → α) → Done n → α) (S : Done n) :=
  tableAux base next S.card S

@[simp] theorem table_empty {α : Type} (base : α) (next : (Done n → α) → Done n → α) :
    table base next ∅ = base := rfl

theorem table_next {α : Type} (base : α) (next : (Done n → α) → Done n → α)
    {S : Done n} (hs : S.Nonempty)
    (dep : ∀ u v, (∀ j ∈ S, u (S.erase j) = v (S.erase j)) → next u S = next v S) :
    table base next S = next (table base next) S := by
  let k := S.card-1
  have hk : S.card = k+1 := (Nat.sub_add_cancel (card_pos.mpr hs)).symm
  rw [table,hk,table_step]
  apply dep
  intro j hj
  simp only [table,card_erase_of_mem hj,k]

def scale : ℕ := 2^46
def ceilQ (a b : ℕ) := (a+b-1)/b

theorem ceil_bound (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ ceilQ a b * b := by
  have h := Nat.mod_add_div (a+b-1) b
  have h1 := Nat.mod_lt (a+b-1) hb
  unfold ceilQ
  rw [Nat.mul_comm]
  omega

theorem cast_ceil (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ≤ ceilQ a b := by
  rw [div_le_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))]
  exact_mod_cast ceil_bound a hb

def times (val : ℕ) (pair : ℕ × ℕ) : ℕ := ceilQ (val*pair.1) pair.2
def timesR (val : ℝ) (pair : ℕ × ℕ) : ℝ := (val*pair.1)/pair.2

def rowR (r : Rates) (x : Fin n → C) (v : Done n → ℝ) (S : Done n) :=
  if allowed x S then
    timesR (∑ j ∈ S, timesR (timesR (v (S.erase j)) (endCost r x S j,10000))
      (beginCost r x S j)) (10000,6*rate r x S)
  else 0

def rowN (r : Rates) (x : Fin n → C) (v : Done n → ℕ) (S : Done n) :=
  if allowed x S then
    times (∑ j ∈ S, times (times (v (S.erase j)) (endCost r x S j,10000))
      (beginCost r x S j)) (10000,6*rate r x S)
  else 0

def exactRow (r : Rates) (x : Fin n → C) := table 1 (rowR r x)
def upperRow (r : Rates) (x : Fin n → C) := table scale (rowN r x)
def integral (r : Rates) (x : Fin n → C) := ∑ j, exactRow r x (univ.erase j)
def estimate (r : Rates) (x : Fin n → C) := ∑ j, upperRow r x (univ.erase j)

theorem exact_eq (r : Rates) (x : Fin n → C) {S : Done n} (hs : S.Nonempty) :
    exactRow r x S = rowR r x (exactRow r x) S := by
  apply table_next _ _ hs
  intro u v h
  unfold rowR
  split
  · apply congrArg (fun z => timesR z _)
    exact sum_congr rfl fun i hi => by rw [h i hi]
  rfl

theorem upper_eq (r : Rates) (x : Fin n → C) {S : Done n} (hs : S.Nonempty) :
    upperRow r x S = rowN r x (upperRow r x) S := by
  apply table_next _ _ hs
  intro u v h
  unfold rowN
  split
  · apply congrArg (fun z => times z _)
    exact sum_congr rfl fun i hi => by rw [h i hi]
  rfl

theorem times_bound {u : ℝ} {v : ℕ} {p : ℕ × ℕ} (hp : 0 < p.2)
    (hv : u * scale ≤ v) : timesR u p * scale ≤ times v p := by
  calc
    _ = u*scale*p.1/p.2 := by rw [timesR]; ring
    _ ≤ (v:ℝ)*p.1/p.2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity)) (by positivity)
    _ ≤ _ := by simpa only [times,Nat.cast_mul] using cast_ceil (v*p.1) hp

theorem row_bound (r : Rates) (x : Fin n → C) (u : Done n → ℝ) (v : Done n → ℕ)
    (hu : u ∅ = 1) (hv : v ∅ = scale)
    (eu : ∀ {S : Done n}, S.Nonempty → u S = rowR r x u S)
    (ev : ∀ {S : Done n}, S.Nonempty → v S = rowN r x v S)
    (S : Done n) (h : S ≠ univ) : u S * scale ≤ v S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · simp [he,hu,hv]
    rw [eu hs,ev hs,rowR,rowN]
    split
    · refine times_bound (Nat.mul_pos (by norm_num) (rate_pos r x hs h)) ?_
      rw [sum_mul,Nat.cast_sum]
      refine sum_le_sum fun j hj => times_bound (begin_den _ _ _ _) (times_bound (by norm_num) ?_)
      exact ih _ (erase_ssubset hj) (by intro he; exact notMem_erase j S (he.symm ▸ mem_univ _))
    · norm_num

theorem exact_le_upper (r : Rates) (x : Fin n → C) (S : Done n) (h : S ≠ univ) :
    exactRow r x S * scale ≤ upperRow r x S :=
  row_bound r x (exactRow r x) (upperRow r x) (table_empty _ _) (table_empty _ _)
    (fun hs => exact_eq r x hs) (fun hs => upper_eq r x hs) S h

theorem scale_pos : (0:ℝ) < scale := by unfold scale; positivity

/-- All three ceiling operations are taken on the safe side, even if
one event both terminates and starts a marked positive line. -/
theorem integral_upper (r : Rates) (x : Fin n → C) :
    integral r x ≤ (estimate r x : ℝ)/scale := by
  rw [le_div_iff₀ scale_pos,integral,estimate,sum_mul,Nat.cast_sum]
  exact sum_le_sum fun j _ => exact_le_upper r x _ (by
    intro he
    have h : j ∈ (univ : Done n).erase j := by rw [he]; exact mem_univ _
    exact notMem_erase _ _ h)

end Mott.Walk
