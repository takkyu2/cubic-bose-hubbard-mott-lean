module

public import Mott.Funds

/-! Fiber recursion for a partial wiring, with the unused heads and tails linked by a reference permutation. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {i j k p : V} {w z : Wiring V} {F : Board V C} {T : Finset V}

def extensions (F : Board V C) (T : Finset V) (w : Wiring V) :=
  univ.filter fun z : Wiring V =>
    (∀ j ∈ T, F.allowed (z.symm j) j) ∧ ∀ j ∉ T, z.symm j = w.symm j

@[simp] theorem mem_extensions :
    z ∈ extensions F T w ↔
    (∀ j ∈ T, F.allowed (z.symm j) j) ∧ ∀ j ∉ T, z.symm j = w.symm j := by simp [extensions]

def available (T : Finset V) (w : Wiring V) := univ.filter fun i => w i ∈ T

@[simp] theorem mem_available : i ∈ available T w ↔ w i ∈ T := by simp [available]

def options (F : Board V C) (T : Finset V) (w : Wiring V) (j : V) :=
  (available T w).filter (fun i => F.allowed i j)

@[simp] theorem mem_options : i ∈ options F T w j ↔ w i ∈ T ∧ F.allowed i j := by
  simp [options]

theorem extension_maps (hj : j ∈ T) (hz : z ∈ extensions F T w) :
    z.symm j ∈ options F T w j := by
  obtain ⟨h,h'⟩ := mem_extensions.mp hz
  refine mem_options.mpr ⟨?_,h j hj⟩
  by_contra hn
  have e := h' _ hn
  rw [w.symm_apply_apply] at e
  exact hn ((z.symm.injective e).symm ▸ hj)

def fixOne (w : Wiring V) (j i : V) := shorten w (w.symm j) i

omit [Fintype V] in
@[simp] theorem fixed_symm (w : Wiring V) (i j : V) :
    (fixOne w j i).symm j = i := by simp [fixOne,shorten]

omit [Fintype V] in
theorem fixed_off (hj : j ∈ T) (hi : w i ∈ T) (hk : k ∉ T) :
    (fixOne w j i).symm k = w.symm k := by
  have hkj : w.symm k ≠ w.symm j := fun e => hk ((w.symm.injective e).symm ▸ hj)
  have hki : w.symm k ≠ i := by
    intro e
    rw [← e, w.apply_symm_apply] at hi
    exact hk hi
  simp [fixOne,shorten,Equiv.swap_apply_of_ne_of_ne hkj hki]

theorem fixed_fibre (hj : j ∈ T) (hi : i ∈ options F T w j) :
    (extensions F T w).filter (fun z => z.symm j = i) =
      extensions F (T.erase j) (fixOne w j i) := by
  obtain ⟨hwi,hij⟩ := mem_options.mp hi
  ext z
  simp only [mem_filter,mem_extensions,mem_erase]
  constructor
  · rintro ⟨⟨h,h'⟩,e⟩
    refine ⟨fun k hk => h k hk.2,fun k hk => ?_⟩
    by_cases he : k = j
    · subst k; rw [e,fixed_symm]
    have hh : k ∉ T := fun hc => hk ⟨he,hc⟩
    rw [fixed_off hj hwi hh,h' k hh]
  rintro ⟨h,h'⟩
  have e := h' j (by simp)
  rw [fixed_symm] at e
  refine ⟨⟨fun k hk => ?_,fun k hk => ?_⟩,e⟩
  · by_cases he : k = j
    · subst k; rw [e]; exact hij
    exact h k ⟨he,hk⟩
  exact (h' k (fun hc => hk hc.2)).trans (fixed_off hj hwi hk)

theorem available_fix (hj : j ∈ T) (hi : w i ∈ T) :
    available (T.erase j) (fixOne w j i) = (available T w).erase i := by
  ext x
  simp only [mem_available,mem_erase]
  by_cases h : x = i
  · subst x; simp [fixOne]
  by_cases he : x = w.symm j
  · subst x
    simp only [fixOne,shorten_at,w.apply_symm_apply,hi,hj,ne_eq,and_true]
    exact ⟨fun _ => h,fun _ he => h (w.injective (by rw [w.apply_symm_apply,he]))⟩
  have hn : w x ≠ j := fun e => he (by rw [← e,w.symm_apply_apply])
  simp [fixOne,shorten_other he h,h,hn]

theorem no_options (F : Board V C) (w : Wiring V) : extensions F ∅ w = {w} := by
  ext z
  simp only [mem_extensions,notMem_empty,false_implies,forall_const,not_false_eq_true,
    mem_singleton]
  refine ⟨fun h => ?_,by rintro rfl; exact ⟨fun _ => trivial,fun _ => rfl⟩⟩
  have e : z.symm = w.symm := Equiv.ext h.2
  exact congrArg Equiv.symm e

end Mott.Switching
