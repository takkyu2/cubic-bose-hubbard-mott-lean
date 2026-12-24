module

public import Mott.Vertical

/-! Switching markers coincide with start and end flags of the cut recurrence, including simultaneous hops. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ} {w : Wiring V} {p : V} {x : Route L n}

namespace Ribbon

variable (R : Ribbon D p w x)

def tail (p : V) (w : Wiring V) (i : Fin n) : Port V := .inl (vert p w i)
def head (p : V) (w : Wiring V) (i : Fin n) : Port V := .inr (w (vert p w i))

def post (e : Event n) := R.cut (R.time e + 1)

omit [Fintype V] [DecidableEq V] in
theorem high_head (i : Fin n) :
    D.high (head p w i) ↔ R.time i.castSucc < R.time i.succ :=
  (R.good (vert p w i)).2.1.symm.trans (R.high_iff i)

omit [Fintype V] [DecidableEq V] in
theorem tail_active (i : Fin n) : D.high (tail p w i) ↔ i.succ ∉ R.post i.castSucc := by
  rw [tail,R.high_iff,post,mem_cut,not_lt,Nat.succ_le_iff]

omit [Fintype V] [DecidableEq V] in
theorem head_active (i : Fin n) : D.high (head p w i) ↔ i.castSucc ∈ R.post i.succ := by
  rw [R.high_head,post,mem_cut,Nat.lt_succ_iff]
  exact ⟨le_of_lt,fun hv => lt_of_le_of_ne hv (fun he => by
    have := congrArg Fin.val (R.unique he)
    simp at this)⟩

theorem tail_group (i : Fin n) :
    Switching.line D.board p w (tail p w i) =
      (group x (R.post i.castSucc) i).image (vert p w) := by
  rw [Switching.line,Film.active_top R.good,R.open_particles]
  simp only [tail,vert,Film.top,Sum.elim_inl,R.start,R.atSite,group,post]

theorem head_group (i : Fin n) (hi : D.high (head p w i)) :
    (Switching.line D.board p w (head p w i)).erase (vert p w i) =
      (group x (R.post i.succ) i).image (vert p w) := by
  rw [Switching.line,← filter_erase]
  have ho : owner w (head p w i) = vert p w i := owner_sink' _ _
  rw [← ho,← Film.growing R.good hi,R.open_particles,show D.site (head p w i) = x i from R.head_site i]
  have ht : D.bot (head p w i) = R.time i.succ + 1 := congrArg (· + 1) (R.stop i)
  rw [ht]; rfl

theorem tail_mark (i : Fin n) :
    decide (marked D.board p w (tail p w i)) = startFlag x (R.post i.castSucc) i := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,startFlag,decide_eq_true_eq]
  change (∃ j ∈ Switching.line D.board p w (tail p w i),
    rank p w (vert p w i) < rank p w j) ↔ _
  rw [R.tail_group]
  constructor
  · rintro ⟨j,hj,hlt⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    rw [R.position,R.position] at hlt
    exact ⟨k,hk,hlt⟩
  rintro ⟨j,hj,hlt⟩
  exact ⟨_,mem_image_of_mem _ hj,by rw [R.position,R.position]; exact hlt⟩

include R in
omit [Fintype V] [DecidableEq V] in
theorem needed (i : Fin n) (hi : D.high (head p w i)) :
    relevant D.board p w (head p w i) := by
  exact ⟨hi,by rw [head,owner_sink']; exact R.living i⟩

theorem head_mark (i : Fin n) (hi : D.high (head p w i)) :
    decide (marked D.board p w (head p w i)) = endFlag x (R.post i.succ) i := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,endFlag,decide_eq_true_eq,head,marked_end _ R.good (R.needed i hi),
    w.symm_apply_apply]
  constructor
  · rintro ⟨j,hj,hlt⟩
    have he := mem_erase.mpr (show j ≠ vert p w i ∧ j ∈ Switching.line D.board p w (head p w i)
      from ⟨fun e => hlt.ne (congrArg _ e),hj⟩)
    rw [R.head_group i hi] at he
    obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    rw [R.position,R.position] at hlt
    exact ⟨k,hk,hlt⟩
  rintro ⟨j,hj,hlt⟩
  have he := mem_image_of_mem (vert p w) hj
  rw [← R.head_group i hi] at he
  exact ⟨_,(mem_erase.mp he).2,by rw [R.position,R.position]; exact hlt⟩

end Ribbon

end Mott.Bath
