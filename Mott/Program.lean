module

public import Mott.Sequence

/-! Interleave open events and background vertices using the physical chronology, with an invariant for the running state. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ} {z : Bool}

open Walk Walk.Advance Switching

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ} {w : Wiring V} {p : V} {x : Route L n}

namespace Ribbon

variable (R : Ribbon D p w x)

variable {M : ℕ} (B : Bonds D p)

abbrev Slot (n : ℕ) (p : V) (w : Wiring V) := Event n ⊕ ↥(closed p w)

def stamp : Slot n p w → ℕ := Sum.elim R.time (fun i => D.time (.inl i.val))

def label (B : Bonds D p) (w : Wiring V) : Slot n p w → Event n ⊕ Edge L :=
  Sum.map id (fun i => B.edge i.val)

def payment (z : Bool) (a : Costs) : Slot n p w → ℝ :=
  Sum.elim (fun j => (dial z a x).edge (R.cut (R.time j)) j)
    (fun i => paired z D p w i.val)

def synced (R : Ribbon D p w x) (k : ℕ) (s : Done n × Fock L N) :=
  s.1 = R.cut k ∧ occ s.2 = D.back p w k

structure Program (R : Ribbon D p w x) (M : ℕ) where
  seq : Fin M ≃ Slot n p w
  order : ∀ i, R.stamp (seq i) = i

omit [DecidableEq V] in
theorem Program.final (J : R.Program M) : R.cut M = univ := by
  refine eq_univ_iff_forall.mpr fun j => (R.mem_cut _ _).mpr ?_
  have ht := J.order (J.seq.symm (.inl j))
  rw [J.seq.apply_symm_apply] at ht
  exact (show R.time j = _ from ht).trans_lt (Fin.isLt _)

theorem all_paid (J : R.Program M) (r : D.Runs h) (a : Costs) :
    (∏ i, R.payment z a (J.seq i)) = ∏ e, D.combined z p w e := by
  rw [Equiv.prod_comp,Fintype.prod_sum_type,R.split_all r a]
  simp only [payment,Sum.elim_inl,Sum.elim_inr,prod_coe_sort]

theorem one_step (r : D.Runs h) (a : Costs) (t : Slot n p w) (m : Fock L N)
    (hm : occ m = D.back p w (R.stamp t)) :
    let S := R.cut (R.stamp t)
    match label B w t with
    | .inl j => (j ∉ S ∧ R.payment z a t = (dial z a x).edge S j) ∧
        R.synced (R.stamp t+1) (insert j S,m)
    | .inr e => R.payment z a t = transit z x S m e ∧
        R.synced (R.stamp t+1) (S,occupied m e) := by
  cases t with
  | inl j =>
    exact ⟨⟨R.cut_before j,rfl⟩,(R.cut_after j).symm,
      hm.trans (R.unchanged_back B r j).symm⟩
  | inr i =>
    exact ⟨(R.pays_back (z := z) B r i.property hm).symm,
      (R.cut_still (R.separate B i.property)).symm,R.moves_back B r i.property hm⟩

theorem advance {g ε : ℝ} (b : Stable z L N g) (hε : 0 < ε) (Ω : Fock L N) (a : Costs)
    (r : D.Runs h) (t : Slot n p w) (m : Fock L N)
    (hm : occ m = D.back p w (R.stamp t)) :
    let A := system b hε Ω a x
    let S := R.cut (R.stamp t)
    A.raw S m (label B w t) = R.payment z a t ∧
    R.synced (R.stamp t+1) (A.jump S m (label B w t)) := by
  have hs := R.one_step (z := z) B r a t m hm
  dsimp only at hs ⊢
  cases he : label B w t with
  | inl j =>
    rw [he] at hs
    simp only at hs
    refine ⟨?_,hs.2⟩
    rw [Stream.System.raw,Sum.elim_inl,ite_eq_right hs.1.1,hs.1.2]
    rfl
  | inr e =>
    rw [he] at hs
    exact ⟨hs.1.symm,hs.2⟩

end Ribbon

end Mott.Bath
