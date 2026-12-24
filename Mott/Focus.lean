module

public import Mott.Ports

/-! Process an end at the earliest open crossing, and a start at its outgoing line. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {p a b v : V} {w : Wiring V} {F : Board V C} {e f : Port V}
omit [DecidableEq V]

def firstIndex (F : Board V C) (p : V) (w : Wiring V) (e : Port V) :=
  if he : (line F p w e).Nonempty then
    ((line F p w e).image (rank p w)).min' (Finset.Nonempty.image he _)
  else 0

theorem first_le (hv : v ∈ line F p w e) : firstIndex F p w e ≤ rank p w v := by
  rw [firstIndex,dite_eq_left (show (line F p w e).Nonempty from ⟨v,hv⟩)]
  exact min'_le _ _ (mem_image_of_mem _ hv)

theorem first_mem (he : (line F p w e).Nonempty) :
    ∃ i ∈ line F p w e, rank p w i = firstIndex F p w e := by
  rw [firstIndex,dite_eq_left he]
  exact mem_image.mp (min'_mem _ _)

theorem last_mem (he : (line F p w e).Nonempty) :
    ∃ i ∈ line F p w e, ∀ j ∈ line F p w e, rank p w j ≤ rank p w i := by
  let s := (line F p w e).image (rank p w)
  obtain ⟨i,hi,he'⟩ := mem_image.mp (max'_mem s (Finset.Nonempty.image he _))
  refine ⟨i,hi,fun j hj => ?_⟩
  rw [he']
  exact le_max' _ _ (mem_image_of_mem _ hj)

/-- The starts are inspected at their own traversal. Each end is assigned
to the first open segment present immediately before that end. -/
def focus (F : Board V C) (p : V) (w : Wiring V) (e : Port V) :=
  Sum.elim (rank p w) (fun y => firstIndex F p w (.inr y)) e

def subTime (F : Board V C) (e : Port V) :=
  Sum.elim (fun _ => 0) (fun y => F.time (.inr y) + 1) e

def marked (F : Board V C) (p : V) (w : Wiring V) : Port V → Prop :=
  Sum.elim
    (fun x => ∃ j ∈ line F p w (.inl x), rank p w x < rank p w j)
    (fun y => firstIndex F p w (.inr y) < rank p w (w.symm y))

@[simp] theorem focus_start (F : Board V C) (p : V) (w : Wiring V) (x : V) :
    focus F p w (.inl x) = rank p w x := rfl
@[simp] theorem focus_end (F : Board V C) (p : V) (w : Wiring V) (y : V) :
    focus F p w (.inr y) = firstIndex F p w (.inr y) := rfl

theorem focus_owner (hw : Good F w) (he : relevant F p w e) :
    focus F p w e ≤ rank p w (owner w e) := by
  cases e
  · exact le_rfl
  exact first_le (hw.mem he)

theorem unmarked_owner (hw : Good F w) (he : relevant F p w e) (hu : ¬ marked F p w e) :
    focus F p w e = rank p w (owner w e) := by
  cases e
  · rfl
  exact le_antisymm (focus_owner hw he) (le_of_not_gt hu)

theorem marked_end (y : V) (hw : Good F w) (he : relevant F p w (.inr y)) :
    marked F p w (.inr y) ↔ ∃ i ∈ line F p w (.inr y), rank p w i < rank p w (w.symm y) := by
  constructor
  · intro h
    obtain ⟨i,hi,hr⟩ := first_mem (show (line F p w (.inr y)).Nonempty from ⟨_,hw.mem he⟩)
    exact ⟨i,hi,hr.trans_lt h⟩
  rintro ⟨i,hi,hr⟩
  exact lt_of_le_of_lt (first_le hi) hr

end Mott.Switching
