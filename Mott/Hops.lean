module

public import Mott.Pairing

/-! The background remains fixed at open events. Each remaining vertex carries one oriented bond label. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ} {w : Wiring V} {p : V} {x : Route L n}

/-- Every vertex other than p is a hop. At p the two times are
distinct insertions. The map of bond labels is used only off p. -/
structure Bonds (D : Film V (Site L)) (p : V) where
  edge : V → Edge L
  out : ∀ i, i ≠ p → D.site (.inr i) = src (edge i)
  into : ∀ i, i ≠ p → D.site (.inl i) = dst (edge i)
  together : ∀ i, i ≠ p → D.time (.inr i) = D.time (.inl i)
  apart : D.time (.inl p) ≠ D.time (.inr p)

namespace Bonds

variable (B : Bonds D p)

include B in
omit [Fintype V] [DecidableEq V] in
theorem no_drop (i : V) : D.time (.inl i) ≠ D.time (.inr p) := by
  by_cases hi : i = p
  · exact hi ▸ B.apart
  intro he
  exact hi (D.down_inj ((B.together i hi).trans he))

include B in
omit [Fintype V] [DecidableEq V] in
theorem align {i j : V} (he : D.time (.inl i) = D.time (.inr j)) : i = j := by
  by_cases hj : j = p
  · subst j; exact (B.no_drop _ he).elim
  exact D.up_inj (he.trans (B.together j hj))

end Bonds

namespace Ribbon

variable (R : Ribbon D p w x)

omit [DecidableEq V] in
theorem open_time (j : Event n) :
    ∃ i, live p w i ∧ (D.time (.inl i) = R.time j ∨ D.time (.inr i) = R.time j) := by
  cases j using Fin.lastCases with
  | cast i => exact ⟨vert p w i,R.living _,Or.inl (R.start _)⟩
  | last =>
    have hn : 0 < n := by rw [← R.span]; exact period_pos p w
    let i : Fin n := ⟨n-1,by omega⟩
    have hi : i.succ = Fin.last n := Fin.ext (by simp [i]; omega)
    exact ⟨w (vert p w i),(live_step _ _ _).mpr (R.living _),
      Or.inr ((R.stop i).trans (congrArg _ hi))⟩

omit [DecidableEq V] in
theorem separate (B : Bonds D p) {i : V} (hi : i ∈ closed p w) (j : Event n) :
    R.time j ≠ D.time (.inl i) := by
  obtain ⟨k,hk,he|he⟩ := R.open_time j
  · intro h
    exact mem_closed.mp hi ((D.up_inj (he.trans h)) ▸ hk)
  intro h
  exact mem_closed.mp hi ((B.align (he.trans h).symm).symm ▸ hk)

theorem unchanged_back (B : Bonds D p) (r : D.Runs h) (j : Event n) :
    D.back p w (R.time j+1) = D.back p w (R.time j) := by
  funext c
  apply (r.back R.good p).still
  intro e he
  cases e with
  | inl i => exact ((R.separate B i.property j) he.symm).elim
  | inr i =>
    have hn : i.val ≠ p := fun eq => mem_closed.mp i.property (eq.symm ▸ live_start p w)
    exact ((R.separate B i.property j) (he.symm.trans (B.together i.val hn))).elim

end Ribbon

end Mott.Bath
