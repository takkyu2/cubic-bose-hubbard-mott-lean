module

public import Mott.Tour

/-! Delete the part of the open orbit lying strictly after a and through b by swapping their exits. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {p a b v : V} {w : Wiring V}

def shorten (w : Wiring V) (a b : V) : Wiring V := (Equiv.swap a b).trans w

omit [Fintype V] in
@[simp] theorem shorten_at (w : Wiring V) (a b : V) : shorten w a b a = w b := by
  simp [shorten]

omit [Fintype V] in
@[simp] theorem shorten_last (w : Wiring V) (a b : V) : shorten w a b b = w a := by
  simp [shorten]

omit [Fintype V] in
theorem shorten_other (hv : v ≠ a) (hb : v ≠ b) : shorten w a b v = w v := by
  simp [shorten,Equiv.swap_apply_of_ne_of_ne hv hb]

omit [Fintype V] in
@[simp] theorem undo (w : Wiring V) (a b : V) : shorten (shorten w a b) a b = w := by
  ext v
  simp [shorten]

structure Cut (p : V) (w : Wiring V) (a b : V) : Prop where
  last : live p w b
  earlier : rank p w a < rank p w b

namespace Cut

variable (c : Cut p w a b)

omit [Fintype V]

include c

omit [DecidableEq V] in
theorem first : live p w a := live_before c.last c.earlier.le

omit [DecidableEq V] in
theorem ne : a ≠ b := fun e => c.earlier.ne (congrArg _ e)

theorem before {i : ℕ} (hi : i ≤ rank p w a) :
    node p (shorten w a b) i = node p w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := rank_node (lt_of_le_of_lt (Nat.le_of_succ_le hi) (rank_spec c.first).1)
    rw [node_next,ih (by omega),shorten_other,node_next]
    · intro e; rw [e] at h; omega
    intro e; rw [e] at h; have := c.earlier; omega

theorem after {k : ℕ} (hk : rank p w b + k < period p w) :
    node p (shorten w a b) (rank p w a + k + 1) = node p w (rank p w b + k + 1) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,Nat.add_zero,node_next,c.before le_rfl,(rank_spec c.first).2,
      shorten_at,node_next,(rank_spec c.last).2]
  | succ k ih =>
    have h : rank p w (node p w (rank p w b + k + 1)) = rank p w b + k + 1 := rank_node hk
    have hh := c.earlier
    rw [node_next,show rank p w a + (k+1) = rank p w a + k + 1 by omega,
      ih (by omega),shorten_other,node_next p w (rank p w b+(k+1)),
      ← Nat.add_assoc (rank p w b) k 1]
    · intro e; rw [e] at h; omega
    intro e; rw [e] at h; omega

theorem new_period : period p (shorten w a b) = period p w - rank p w b + rank p w a := by
  have h := (rank_spec c.last).1
  apply period_of_return (by omega)
  · have hk := c.after (k := period p w - rank p w b - 1) (by omega)
    rw [show rank p w b + (period p w - rank p w b - 1) + 1 = period p w by omega,
      node_period,show rank p w a + (period p w - rank p w b - 1) + 1 =
        period p w - rank p w b + rank p w a by omega] at hk
    exact hk
  intro i hi he
  by_cases hu : i ≤ rank p w a
  · rw [c.before hu] at he
    exact rank_start (hu.trans_lt (rank_spec c.first).1) he
  obtain ⟨k,rfl⟩ : ∃ k, i = rank p w a+k+1 := ⟨i-rank p w a-1,by omega⟩
  rw [c.after (by omega)] at he
  have := rank_start (by omega : rank p w b+k+1 < period p w) he
  omega

theorem kept {v : V} (h : rank p w v ≤ rank p w a) :
    live p (shorten w a b) v ∧ rank p (shorten w a b) v = rank p w v := by
  have he : node p (shorten w a b) (rank p w v) = v :=
    (c.before h).trans (rank_spec (live_before c.first h)).2
  have hn : rank p w v < period p (shorten w a b) := by
    rw [c.new_period]; have := (rank_spec c.last).1; omega
  exact ⟨⟨_,hn,he⟩,by simpa only [he] using rank_node hn⟩

theorem retained (hv : live p (shorten w a b) v) :
    live p w v ∧ (rank p w v ≤ rank p w a ∨ rank p w b < rank p w v) := by
  obtain ⟨i,hi,rfl⟩ := hv
  rw [c.new_period] at hi
  by_cases hu : i ≤ rank p w a
  · rw [c.before hu,rank_node (hu.trans_lt (rank_spec c.first).1)]
    exact ⟨live_node (hu.trans_lt (rank_spec c.first).1),Or.inl hu⟩
  obtain ⟨k,rfl⟩ : ∃ k, i = rank p w a+k+1 := ⟨i-rank p w a-1,by omega⟩
  rw [c.after (by omega)]
  have hh : rank p w b + k + 1 < period p w := by omega
  rw [rank_node hh]
  exact ⟨live_node hh,Or.inr (by omega)⟩

theorem dropped : ¬live p (shorten w a b) b := by
  intro hb
  have := (c.retained hb).2
  have := c.earlier
  omega

end Cut

namespace Cut

variable (c : Cut p w a b)
omit [Fintype V]
include c

theorem saved : live p (shorten w a b) a := (c.kept le_rfl).1

theorem rank_eq : rank p (shorten w a b) a = rank p w a := (c.kept le_rfl).2

theorem kept_iff (v : V) :
    rank p (shorten w a b) v ≤ rank p w a ↔ rank p w v ≤ rank p w a := by
  constructor
  · intro h
    have hv := live_before c.saved (h.trans_eq c.rank_eq.symm)
    have he := (rank_spec hv).2
    rw [c.before h] at he
    have hr := rank_node (h.trans_lt (rank_spec c.first).1)
    rw [he] at hr
    exact hr.le.trans h
  exact fun h => (c.kept h).2.le.trans h

theorem past_iff (v : V) :
    rank p (shorten w a b) v < rank p w a ↔ rank p w v < rank p w a := by
  constructor
  · intro h
    rwa [← (c.kept ((c.kept_iff v).mp h.le)).2]
  intro h
  rwa [(c.kept h.le).2]

theorem fixed (h : rank p w v < rank p w a) : shorten w a b v = w v :=
  shorten_other (fun e => h.ne (congrArg _ e)) (fun e => (h.trans c.earlier).ne (congrArg _ e))

theorem stays_closed (h : ¬live p w v) :
    ¬live p (shorten w a b) v ∧ shorten w a b v = w v :=
  ⟨fun he => h (c.retained he).1,shorten_other (by rintro rfl; exact h c.first)
    (by rintro rfl; exact h c.last)⟩

end Cut

end Mott.Switching
