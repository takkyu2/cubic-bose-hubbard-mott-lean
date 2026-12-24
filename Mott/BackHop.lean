module

public import Mott.Hops

/-! A closed hop has exactly the constrained Fock transition and ladder amplitude of the erased history. -/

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

variable (B : Bonds D p) (r : D.Runs h) {i : V}

omit [DecidableEq V] in
theorem offbase (hi : i ∈ closed p w) : i ≠ p := fun e =>
  mem_closed.mp hi (e.symm ▸ live_start p w)

include B r R

theorem up_back (hi : i ∈ closed p w) :
    D.back p w (D.time (.inl i)+1) (dst (B.edge i)) =
      D.back p w (D.time (.inl i)) (dst (B.edge i)) + 1 := by
  rw [← B.into i (offbase hi)]
  have hb := (r.back R.good p).up ⟨i,hi⟩
  exact hb.2.trans (congrArg (· + 1) hb.1.symm)

theorem down_back (hi : i ∈ closed p w) :
    D.back p w (D.time (.inl i)) (src (B.edge i)) =
      D.back p w (D.time (.inl i)+1) (src (B.edge i)) + 1 := by
  rw [← B.out i (offbase hi),← B.together i (offbase hi)]
  have hb := (r.back R.good p).down ⟨i,hi⟩
  exact hb.1.trans (congrArg (· + 1) hb.2.symm)

theorem away_back (hi : i ∈ closed p w) (c : Site L)
    (hs : c ≠ src (B.edge i)) (hd : c ≠ dst (B.edge i)) :
    D.back p w (D.time (.inl i)+1) c = D.back p w (D.time (.inl i)) c := by
  apply (r.back R.good p).still
  intro e he
  cases e with
  | inl j =>
    have hj : j.val = i := D.up_inj he
    change D.site (.inl j.val) ≠ c
    rw [hj,B.into i (offbase hi)]
    exact hd.symm
  | inr j =>
    have hj : i = j.val := B.align he.symm
    change D.site (.inr j.val) ≠ c
    rw [← hj,B.out i (offbase hi)]
    exact hs.symm

theorem moves_back (hi : i ∈ closed p w) {m : Fock L N}
    (hm : occ m = D.back p w (D.time (.inl i))) :
    occ (occupied m (B.edge i)) = D.back p w (D.time (.inl i)+1) := by
  have hd := R.down_back B r hi
  have hu := R.up_back B r hi
  have hp : 0 < occ m (src (B.edge i)) := by rw [hm,hd]; omega
  have hn : coeff m (B.edge i) ≠ 0 := by rw [coeff_value]; positivity
  funext c
  have he := coeff_occ hn c
  rw [hm] at he
  by_cases hs : c = src (B.edge i)
  · subst c; simp [src_ne_dst] at he; omega
  by_cases ht : c = dst (B.edge i)
  · subst c; simp [hs] at he; omega
  rw [R.away_back B r hi c hs ht]
  simp [hs,ht] at he
  exact he.symm

theorem pays_back (hi : i ∈ closed p w) {m : Fock L N}
    (hm : occ m = D.back p w (D.time (.inl i))) :
    transit z x (R.cut (D.time (.inl i))) m (B.edge i) = paired z D p w i := by
  have he := R.cut_still (R.separate B hi)
  have hu : admissible (holes x (R.cut (D.time (.inl i)))) (particles x (R.cut (D.time (.inl i))))
      (occupied m (B.edge i)) := by
    rw [← he]
    exact R.valid r _ (R.moves_back B r hi hm)
  have ht : D.top (.inl i) = D.time (.inl i)+1 := rfl
  have ht' : D.top (.inr i) = D.time (.inl i) := B.together _ (offbase hi)
  rw [transit,ite_eq_left (R.ok r _),jump,ite_eq_left (And.intro (keep_admissible z (R.valid r _ hm)) (keep_admissible z hu)),
    paired,R.closed_price r (show ¬ Film.inPath p w (.inl i) from mem_closed.mp hi),
    R.closed_price r (show ¬ Film.inPath p w (.inr i) from mem_closed.mp hi),ht,ht',he,hm,
    B.out i (offbase hi),B.into i (offbase hi),R.up_back B r hi,mul_comm]

end Ribbon

end Mott.Bath
