module

public import Mott.Counts

/-! After any wiring is chosen the subtractions in the product formula count a set of pending lines. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {i j k p : V} {w z : Wiring V} {F : Board V C} {T : Finset V}

theorem all_wires (F : Board V C) (w : Wiring V) : extensions F univ w = assignments F := by
  ext z
  simp only [mem_extensions,mem_univ,not_true_eq_false,false_implies,mem_assignments]
  exact ⟨fun h i => by simpa using h.1 (z i) trivial,
    fun h => ⟨fun j _ => by simpa using h (z.symm j),fun _ => trivial⟩⟩

def closed (p : V) (w : Wiring V) := univ.filter fun j => ¬ live p w j

omit [DecidableEq V] in
@[simp] theorem mem_closed : i ∈ closed p w ↔ ¬live p w i := by simp [closed]

theorem fix_live (hw : Good F w) :
    z ∈ extensions F (closed p w) w ↔ Good F z ∧ ∀ i, live p w i → z i = w i := by
  rw [mem_extensions]
  simp only [mem_closed,not_not]
  constructor
  · rintro ⟨h,h'⟩
    constructor
    · intro i
      by_cases hl : live p w (z i)
      · have e := h' _ hl
        rw [z.symm_apply_apply] at e
        have g := hw (w.symm (z i))
        rwa [w.apply_symm_apply,← e] at g
      simpa using h _ hl
    intro i hl
    have e := h' _ ((live_step p w i).mpr hl)
    rw [w.symm_apply_apply] at e
    exact (congrArg z e).symm.trans (z.apply_symm_apply _)

  rintro ⟨hz,h⟩
  refine ⟨fun j _ => by simpa using hz (z.symm j),fun j hj => ?_⟩
  obtain ⟨i,rfl⟩ := w.surjective j
  rw [w.symm_apply_apply,← h i ((live_step p w i).mp hj),z.symm_apply_apply]

namespace Queue

variable {q : Queue F}

def pending (q : Queue F) (T : Finset V) (w : Wiring V) (k : V) :=
  (options F T w k).filter fun i => q.stamp k ≤ q.stamp (w i)

@[simp] theorem mem_pending : i ∈ q.pending T w k ↔
    (w i ∈ T ∧ F.allowed i k) ∧ q.stamp k ≤ q.stamp (w i) := by simp [pending]

theorem count_eq (q : Queue F) (hw : Good F w) (T : Finset V) (k : V) :
    q.count T w k = (q.pending T w k).card := by
  let S := (options F T w k).filter fun i => ¬ q.stamp k ≤ q.stamp (w i)
  have he : S.image w = q.ahead T k := by
    ext j
    obtain ⟨i,rfl⟩ := w.surjective j
    simp only [S, mem_image,w.injective.eq_iff,exists_eq_right,mem_filter,mem_options,
      not_le,mem_ahead]
    exact ⟨fun h => ⟨h.1.1,h.2,q.group _ _ _ (hw i) h.1.2⟩,
      fun h => ⟨⟨h.1,q.nested _ _ _ h.2.1 h.2.2 (hw i)⟩,h.2.1⟩⟩
  have hs : (q.pending T w k).card + S.card = (options F T w k).card :=
    card_filter_add_card_filter_not (fun i => q.stamp k ≤ q.stamp (w i))
  rw [count,← he,card_image_of_injective _ w.injective,← hs,Nat.add_sub_cancel]

theorem all_card (q : Queue F) (w : Wiring V) :
    (assignments F).card = ∏ k, q.count univ w k := by
  rw [← all_wires F w,q.extensions_card]

theorem fixed_card (q : Queue F) (hw : Good F w) (p : V) :
    (extensions F (closed p w) w).card =
      ∏ k ∈ closed p w, (q.pending (closed p w) w k).card := by
  rw [q.extensions_card]
  exact prod_congr rfl fun k _ => q.count_eq hw _ k

end Queue

end Mott.Switching
