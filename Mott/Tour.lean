module

public import Mathlib

/-! Treat the source and sink as the two ports of one distinguished vertex. Its orbit is the open line. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

open Function

abbrev Wiring (V : Type) := Equiv.Perm V

section

omit [Fintype V] [DecidableEq V]

variable (p : V) (w : Wiring V)

def period := minimalPeriod w p
def node (i : ℕ) := (w : V → V)^[i] p

@[simp] theorem node_zero : node p w 0 = p := rfl

theorem node_next (i : ℕ) : node p w (i+1) = w (node p w i) := iterate_succ_apply' _ _ _

@[simp] theorem node_period : node p w (period p w) = p :=
  isPeriodicPt_minimalPeriod w p

theorem node_inj {i j : ℕ} (hi : i < period p w) (hj : j < period p w)
    (he : node p w i = node p w j) : i = j :=
  iterate_injOn_Iio_minimalPeriod (f := w) (x := p) hi hj he

def live (v : V) := ∃ i, i < period p w ∧ node p w i = v
def rank (v : V) := if h : live p w v then h.choose else period p w

variable {p w} {v u : V}

theorem rank_spec (h : live p w v) : rank p w v < period p w ∧ node p w (rank p w v) = v := by
  rw [rank,dite_eq_left h]
  exact h.choose_spec

theorem live_iff : live p w v ↔ rank p w v < period p w :=
  ⟨fun h => (rank_spec h).1,fun h => by
    by_contra hn
    rw [rank,dite_eq_right hn] at h; omega⟩

theorem live_node {i : ℕ} (hi : i < period p w) : live p w (node p w i) := ⟨i,hi,rfl⟩

theorem rank_node {i : ℕ} (hi : i < period p w) : rank p w (node p w i) = i :=
  node_inj p w (rank_spec (live_node hi)).1 hi (rank_spec (live_node hi)).2

theorem rank_inj (hu : live p w u) (hv : live p w v)
    (he : rank p w u = rank p w v) : u = v :=
  (rank_spec hu).2.symm.trans ((congrArg (node p w) he).trans (rank_spec hv).2)

theorem live_before (hv : live p w v) (hl : rank p w u ≤ rank p w v) : live p w u :=
  live_iff.mpr (hl.trans_lt (rank_spec hv).1)

theorem rank_start {i : ℕ} (hi : i < period p w) (h : node p w i = p) : i = 0 :=
  node_inj p w hi (by omega) h

theorem period_of_return {j : ℕ} (hj : 0 < j) (he : node p w j = p)
    (hf : ∀ i, i < j → node p w i = p → i = 0) : period p w = j := by
  apply le_antisymm (IsPeriodicPt.minimalPeriod_le (f := w) (x := p) hj he)
  by_contra! h
  have h0 := hf _ h (node_period _ _)
  have hpos : 0 < period p w :=
    minimalPeriod_pos_of_mem_periodicPts (f := w) (x := p) ⟨j,hj,he⟩
  exact hpos.ne' h0

end

omit [DecidableEq V] in
theorem period_pos (p : V) (w : Wiring V) : 0 < period p w := by
  have he (m : ℕ) : node p w m = (w^m) p := by
    induction m with
    | zero => rfl
    | succ m ih => rw [node_next,ih,pow_succ']; rfl
  exact minimalPeriod_pos_of_mem_periodicPts (f := w) (x := p)
    ⟨orderOf w,orderOf_pos w,show node p w (orderOf w) = p by rw [he,pow_orderOf_eq_one]; rfl⟩

omit [DecidableEq V] in
theorem live_start (p : V) (w : Wiring V) : live p w p := ⟨0,period_pos _ _,rfl⟩

omit [DecidableEq V] in
@[simp] theorem rank_root (p : V) (w : Wiring V) : rank p w p = 0 :=
  rank_node (period_pos p w)

omit [DecidableEq V] in
theorem live_step (p : V) (w : Wiring V) (v : V) : live p w (w v) ↔ live p w v := by
  constructor
  · rintro ⟨i,hi,he⟩
    cases i with
    | zero =>
      have h := period_pos p w
      refine ⟨period p w-1,by omega,w.injective ?_⟩
      rw [← node_next,Nat.sub_add_cancel h,node_period]
      exact he
    | succ i => exact ⟨i,by omega,w.injective ((node_next p w i).symm.trans he)⟩
  rintro ⟨i,hi,rfl⟩
  rw [← node_next]
  rcases lt_or_eq_of_le (show i+1 ≤ period p w by omega) with hl|hl
  · exact live_node hl
  rw [hl,node_period]
  exact live_start p w

end Mott.Switching
