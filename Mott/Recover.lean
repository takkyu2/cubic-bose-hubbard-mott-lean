module

public import Mott.Slots

/-! Chronological encoding determines the entire open orbit without recovering any closed-line pairing. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ} {w : Wiring V} {p : V} {x : Route L n}
namespace Ribbon

variable {M : ℕ} {z : Wiring V} {y : Route L n} {R : Ribbon D p w x} {Q : Ribbon D p z y}

omit [DecidableEq V] in
theorem label_only (B : Bonds D p) {s : Slot n p w} {j : Event n} :
    label B w s = .inl j → s = .inl j := by cases s <;> simp [label]

omit [DecidableEq V] in
theorem time_of_code (B : Bonds D p) (J : R.Program M) (K : Q.Program M)
    (e : R.code B J = Q.code B K) (j : Event n) :
    R.time j = Q.time j := by
  let i := J.seq.symm (.inl j)
  have he : J.seq i = .inl j := J.seq.apply_symm_apply _
  have he' : K.seq i = .inl j := by
    apply label_only B
    have hf := congrFun (List.ofFn_injective e) i
    rw [← hf,he]; rfl
  have hu := J.order i
  have hv := K.order i
  rw [he] at hu
  rw [he'] at hv
  exact hu.trans hv.symm

omit [DecidableEq V] in
theorem from_code (B : Bonds D p) (J : R.Program M) (K : Q.Program M)
    (e : R.code B J = Q.code B K) :
    ∀ i, live p w i → z i = w i := by
  intro i hi
  obtain ⟨j,rfl⟩ := R.enumerate hi
  have hs : vert p w j = vert p z j := D.up_inj
    ((R.start j).trans ((time_of_code B J K e j.castSucc).trans (Q.start j).symm))
  have ht : w (vert p w j) = z (vert p z j) := D.down_inj
    ((R.stop j).trans ((time_of_code B J K e j.succ).trans (Q.stop j).symm))
  exact (congrArg z hs).trans ht.symm

end Ribbon

namespace Bonds

variable (B : Bonds D p) {M : ℕ} (C : Complete D p M) {a : Site L}

def fromGood (hw : Good D.board w) (hp : period p w = n+1) (ha : D.site (.inl p) = a) :
    Ticket L :=
  let R := B.traverse hw hp ha
  ⟨n,B.word w n,R.code B (R.program B C)⟩

def issue (C : Complete D p M) (w : Wiring V) : Ticket L :=
  if hw : Good D.board w then
    B.fromGood C hw (show period p w = (period p w - 1)+1 from
      (Nat.sub_add_cancel (period_pos p w)).symm) rfl
  else ⟨0,Fin.elim0,[]⟩

omit [DecidableEq V] in
theorem fromGood_eq (hw : Good D.board w) (hp : period p w = n+1)
    (ha : D.site (.inl p) = a) : B.issue C w = B.fromGood C hw hp ha := by
  subst a
  rw [issue,dite_eq_left hw]
  have h : n = period p w - 1 := by omega
  subst n
  rfl

omit [DecidableEq V] in
theorem recover_line (w z : Wiring V) (hw : Good D.board w) (hz : Good D.board z)
    (he : B.issue C z = B.issue C w) : ∀ i, live p w i → z i = w i := by
  have hn : period p z - 1 = period p w - 1 := by
    have h := congrArg Sigma.fst he
    simpa only [issue,dite_eq_left hw,dite_eq_left hz,fromGood] using h
  let k := period p w - 1
  have hp : period p w = k + 1 := (Nat.sub_add_cancel (period_pos p w)).symm
  have hq : period p z = k + 1 := by dsimp [k]; rw [← hn,Nat.sub_add_cancel (period_pos p z)]
  rw [B.fromGood_eq C hw hp rfl,B.fromGood_eq C hz hq rfl] at he
  let R := B.traverse hw hp rfl
  let Q := B.traverse hz hq rfl
  apply Ribbon.from_code B (R.program B C) (Q.program B C)
  exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj he.symm).2)

end Bonds

end Mott.Bath
