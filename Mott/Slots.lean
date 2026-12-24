module

public import Mott.Directions

/-! The original timestamps biject the disjoint sum of open events and remaining hops with the time interval. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ} {w : Wiring V} {p : V} {x : Route L n}

/-- The two insertions and all labeled hops occupy the successive times
from zero through M-1. -/
structure Complete (D : Film V (Site L)) (p : V) (M : ℕ) : Prop where
  bound : ∀ e, D.time e < M
  cover : ∀ t < M, D.time (.inr p) = t ∨ ∃ i, D.time (.inl i) = t

namespace Ribbon

variable (R : Ribbon D p w x)

variable {M : ℕ} (B : Bonds D p) (C : Complete D p M)

omit [DecidableEq V] in
include B in
theorem stamp_inj : Function.Injective R.stamp := by
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact fun he => congrArg Sum.inl (R.unique he)
    | inr j => exact fun he => (R.separate B j.property i he).elim
  | inr i =>
    cases j with
    | inl j => exact fun he => (R.separate B i.property j he.symm).elim
    | inr j => exact fun he => congrArg Sum.inr (Subtype.ext (D.up_inj he))

omit [DecidableEq V] in
include C in
theorem stamp_lt (q : Slot n p w) : R.stamp q < M := by
  cases q with
  | inl j =>
    change R.time j < M
    obtain ⟨i,_,hi|hi⟩ := R.open_time j <;> rw [← hi] <;> exact C.bound _
  | inr i => exact C.bound (.inl i.val)

include R in
omit [DecidableEq V] in
theorem has_head : ∃ i : Fin n, w (vert p w i) = p := by
  have hp : 0 < n := by rw [← R.span]; exact period_pos _ _
  let i : Fin n := ⟨n-1,by omega⟩
  refine ⟨i,?_⟩
  rw [vert,← node_next,show i.val+1 = period p w by rw [R.span]; dsimp [i]; omega,node_period]

omit [DecidableEq V] in
include C in
theorem stamp_onto (t : Fin M) : ∃ q, R.stamp q = t := by
  rcases C.cover _ t.isLt with he|⟨i,hi⟩
  · obtain ⟨i,hi⟩ := R.has_head
    exact ⟨.inl i.succ,(R.stop i).symm.trans ((congrArg (fun k => D.time (.inr k)) hi).trans he)⟩
  by_cases hl : live p w i
  · obtain ⟨j,rfl⟩ := R.enumerate hl
    exact ⟨.inl j.castSucc,(R.start j).symm.trans hi⟩
  exact ⟨.inr ⟨i,mem_closed.mpr hl⟩,hi⟩

def program (B : Bonds D p) (C : Complete D p M) : R.Program M :=
  let f : Slot n p w → Fin M := fun q => ⟨R.stamp q,R.stamp_lt C q⟩
  let e := Equiv.ofBijective f
    ⟨fun _ _ he => R.stamp_inj B (congrArg Fin.val he),fun t =>
      (R.stamp_onto C t).imp fun _ h => Fin.ext h⟩
  ⟨e.symm,fun i => congrArg Fin.val (e.apply_symm_apply i)⟩

end Ribbon

end Mott.Bath
