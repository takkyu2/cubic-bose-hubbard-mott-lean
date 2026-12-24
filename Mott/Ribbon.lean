module

public import Mott.FibreSum

/-! An open orbit in path order, with the physical time order giving a cut of the event set. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ} {w : Wiring V} {p : V} {x : Route L n}

/-- Event i starts vertical line i and ends line i-1. Its chronological
position is separate from its position along the orbit. -/
structure Ribbon (D : Film V (Site L)) (p : V) (w : Wiring V) (x : Route L n) where
  good : Good D.board w
  span : period p w = n
  atSite : ∀ i : Fin n, D.site (.inl (node p w i)) = x i
  time : Event n → ℕ
  unique : Function.Injective time
  start : ∀ i : Fin n, D.time (.inl (node p w i)) = time i.castSucc
  stop : ∀ i : Fin n, D.time (.inr (w (node p w i))) = time i.succ

namespace Ribbon

variable (R : Ribbon D p w x)

def cut (t : ℕ) := univ.filter fun a => R.time a < t

section
omit [Fintype V] [DecidableEq V]

@[simp] theorem mem_cut (t : ℕ) (a : Event n) : a ∈ R.cut t ↔ R.time a < t := by simp [cut]

theorem cut_before (a : Event n) : a ∉ R.cut (R.time a) := by simp

theorem cut_after (a : Event n) :
    R.cut (R.time a+1) = insert a (R.cut (R.time a)) := by
  ext j
  rw [mem_insert,mem_cut,mem_cut,Nat.lt_succ_iff,le_iff_eq_or_lt,R.unique.eq_iff]

theorem cut_still {t : ℕ} (ht : ∀ a, R.time a ≠ t) : R.cut (t+1) = R.cut t := by
  ext a
  rw [mem_cut,mem_cut,Nat.lt_succ_iff]
  exact ⟨fun he => lt_of_le_of_ne he (ht a),le_of_lt⟩

def vert (p : V) (w : Wiring V) (i : Fin n) := node p w i

include R

theorem living (i : Fin n) : live p w (vert p w i) :=
  live_node (by rw [R.span]; exact i.isLt)

theorem position (i : Fin n) : rank p w (vert p w i) = i :=
  rank_node (by rw [R.span]; exact i.isLt)

theorem injective : Function.Injective (vert p w (n := n)) :=
  fun a b hab => Fin.ext (by rw [← R.position a,← R.position b,hab])

theorem enumerate {v : V} (hv : live p w v) : ∃ i : Fin n, vert p w i = v :=
  ⟨⟨rank p w v,by rw [← R.span]; exact (rank_spec hv).1⟩,(rank_spec hv).2⟩

theorem head_site (i : Fin n) : D.site (.inr (w (vert p w i))) = x i :=
  (R.good _).1.symm.trans (R.atSite i)

theorem high_iff (i : Fin n) :
    D.high (.inl (vert p w i)) ↔ R.time i.castSucc < R.time i.succ := by
  rw [← R.start,← R.stop]
  exact ⟨fun h => Film.good_high R.good h,
    fun he => Classical.byContradiction fun h => (Film.good_low R.good h).not_gt he⟩

end

omit [DecidableEq V]

theorem particle_iff (i : Fin n) (t : ℕ) (c : Site L) :
    vert p w i ∈ D.particles w t c ↔ i ∈ up (R.cut t) ∧ x i = c := by
  rw [Film.mem_particles,R.high_iff]
  simp only [vert,R.atSite,R.start,R.stop,mem_up,mem_cut,not_lt]
  exact ⟨fun h => ⟨h.2.2,h.2.1⟩,
    fun h => ⟨h.1.1.trans_le h.1.2,h.2,h.1⟩⟩

theorem hole_iff (i : Fin n) (t : ℕ) (c : Site L) :
    vert p w i ∈ D.holes w t c ↔ i ∈ down (R.cut t) ∧ x i = c := by
  rw [Film.mem_holes,R.high_iff]
  simp only [vert,R.atSite,R.start,R.stop,mem_down,mem_cut,not_lt]
  exact ⟨fun h => ⟨⟨h.2.2.2,h.2.2.1⟩,h.2.1⟩,
    fun h => ⟨(h.1.2.trans_le h.1.1).le,h.2,h.1.2,h.1.1⟩⟩

end Ribbon

end Mott.Bath
