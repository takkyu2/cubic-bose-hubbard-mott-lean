module

public import Mott.Recover

/-! Restoration reads the original chronological list of labeled hops with the two distinguished insertions. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ} {w : Wiring V} {p : V} {x : Route L n}
abbrev Act (L : ℕ) := Bool ⊕ Edge L

def restoreEvent (a : Site L) (v : Steps n) : Event (n+1) → Act L :=
  Fin.snoc (Fin.cons (.inl true) (fun i => Sum.inr (reconstruct (route a v i.castSucc) (v i))))
    (.inl false)

def restore (a : Site L) (q : Ticket L) : List (Act L) :=
  q.2.2.map (Sum.elim (restoreEvent a q.2.1) Sum.inr)

namespace Bonds

variable {M : ℕ} (B : Bonds D p) (C : Complete D p M) {a : Site L}

/-- Every hop and each of the two insertions is at the declared time. -/
structure Displays (f : Fin M → Act L) : Prop where
  take : ∀ i : Fin M, D.time (.inl p) = i.val → f i = .inl true
  drop : ∀ i : Fin M, D.time (.inr p) = i.val → f i = .inl false
  move : ∀ (i : Fin M) j, j ≠ p → D.time (.inl j) = i.val → f i = .inr (B.edge j)


omit [Fintype V] [DecidableEq V] in
theorem restore_open {f : Fin M → Act L} (hf : B.Displays f)
    (hw : Good D.board w) (hp : period p w = n+1) (ha : D.site (.inl p) = a)
    (j : Event (n+1)) (i : Fin M) (he : moment D p w n j = i.val) :
    restoreEvent a (B.word w n) j = f i := by
  cases j using Fin.lastCases with
  | last =>
    rw [end_moment] at he
    rw [restoreEvent,Fin.snoc_last,hf.drop i he]
  | cast j =>
    rw [start_moment] at he
    rw [restoreEvent,Fin.snoc_castSucc]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero,node_zero] at he
      rw [Fin.cons_zero,hf.take i he]
    | succ j =>
      rw [Fin.val_succ] at he
      rw [Fin.cons_succ,B.recover hw hp ha,hf.move i _ (middle hp j.isLt) he]

omit [DecidableEq V] in
theorem restore_good {f : Fin M → Act L} (hf : B.Displays f)
    (hw : Good D.board w) (hp : period p w = n+1) (ha : D.site (.inl p) = a) :
    restore a (B.fromGood C hw hp ha) = List.ofFn f := by
  let R := B.traverse hw hp ha
  let J := R.program B C
  change List.map (Sum.elim (restoreEvent a (B.word w n)) Sum.inr) (R.code B J) = _
  rw [Ribbon.code,List.map_ofFn]
  congr 1
  funext i
  have he := J.order i
  simp only [Function.comp_apply]
  cases hj : J.seq i with
  | inl j =>
    rw [hj] at he
    exact B.restore_open hf hw hp ha _ _ he
  | inr j =>
    rw [hj] at he
    exact (hf.move i j.val (Ribbon.offbase j.property) he).symm

omit [DecidableEq V] in
theorem restore_issue {f : Fin M → Act L} (hf : B.Displays f)
    (hw : Good D.board w) (ha : D.site (.inl p) = a) :
    restore a (B.issue C w) = List.ofFn f := by
  rw [B.fromGood_eq C hw (Nat.sub_add_cancel (period_pos p w)).symm ha]
  exact B.restore_good C hf _ _ _

end Bonds

end Mott.Bath
