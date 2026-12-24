module

public import Mott.Join
public import Mott.Pattern

/-! The time-ordered return integral coincides with the finite event-subset recurrence, including the factor of six on each time gap. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

open Kernel

variable {C D : Type} [DecidableEq C] [DecidableEq D] {n : ℕ}

@[simp] theorem up_empty : up (∅ : Done n) = ∅ := by ext; simp
@[simp] theorem up_full : up (univ : Done n) = ∅ := by ext; simp
@[simp] theorem down_empty : down (∅ : Done n) = ∅ := by ext; simp
@[simp] theorem down_full : down (univ : Done n) = ∅ := by ext; simp

def cutRate (r : Rates) (x : Fin n → C) (S : Done n) := 6 * (rate r x S : ℝ) / 10000

theorem cutRate_empty (r : Rates) (x : Fin n → C) : cutRate r x ∅ = 0 := by
  simp [cutRate,rate,overlap]

theorem cutRate_full (r : Rates) (x : Fin n → C) : cutRate r x univ = 0 := by
  simp [cutRate,rate,overlap]

theorem cutRate_pos (r : Rates) (x : Fin n → C) (S : Done n) (hs : S.Nonempty) (hu : S ≠ univ) :
    0 < cutRate r x S := by
  have h := rate_pos r x hs hu
  unfold cutRate
  positivity

def factor (r : Rates) (x : Fin n → C) (S : Done n) (i : Event n) :=
  if allowed x S then timesR (timesR 1 (endCost r x S i,10000)) (beginCost r x S i) else 0

theorem factor_nn (r : Rates) (x : Fin n → C) (S : Done n) (i : Event n) :
    0 ≤ factor r x S i := by
  unfold factor timesR
  split <;> positivity

theorem factor_last (r : Rates) (x : Fin n → C) (i : Event n) : factor r x univ i = 1 := by
  norm_num [factor,allowed,timesR,endCost,beginCost,endMark,group,mark]

def events (r : Rates) (x : Fin n → C) : Clock (Event n) where
  rate := cutRate r x
  edge S i := factor r x (insert i S) i
  empty := cutRate_empty _ _
  full := cutRate_full _ _
  positive := cutRate_pos _ _
  nonneg _ _ := factor_nn _ _ _ _

theorem incoming_events (r : Rates) (x : Fin n → C) (v : Done n → ℝ) (S : Done n) :
    (events r x).incoming v S = ∑ i ∈ S, factor r x S i * v (S.erase i) := by
  refine sum_congr rfl fun i hi => ?_
  simp only [events,insert_erase hi]

theorem past_row (r : Rates) (x : Fin n → C) (S : Done n) (h : S ≠ univ) :
    (events r x).past S = exactRow r x S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · subst S; rfl
    rw [Clock.past_step _ hs,Clock.next,incoming_events,Clock.price,ite_eq_right h,
      exact_eq _ _ hs,rowR]
    by_cases ha : allowed x S
    · rw [ite_eq_left ha]
      have hc : ∀ i ∈ S, factor r x S i * (events r x).past (S.erase i) =
          timesR (timesR (exactRow r x (S.erase i)) (endCost r x S i,10000))
            (beginCost r x S i) := by
        intro i hi
        rw [ih _ (erase_ssubset hi) (by intro e; exact notMem_erase i S (e.symm ▸ mem_univ _)),
          factor,ite_eq_left ha]
        unfold timesR
        ring
      rw [sum_congr rfl hc]
      simp only [events,cutRate,timesR,Nat.cast_mul,Nat.cast_ofNat]
      ring
    simp [factor,ha]

theorem events_value (r : Rates) (x : Fin n → C) : (events r x).value = integral r x := by
  rw [Clock.value,Clock.past_step _ univ_nonempty,Clock.next,Clock.price,ite_eq_left rfl,
    div_one,incoming_events,integral]
  refine sum_congr rfl fun j _ => ?_
  rw [factor_last,one_mul,past_row _ _ _ (by
    intro he; exact notMem_erase j univ (he.symm ▸ mem_univ _))]

end Mott.Walk
