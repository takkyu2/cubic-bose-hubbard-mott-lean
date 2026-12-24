module

public import Mott.Axes

/-! Exact representatives for spatial words, including stabilizers of unused axes. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Plan

variable {a b c : Dir} {u v w : Word} {n m : ℕ}

def used (w : Word) : ℕ := w.foldl (fun m a => max m ((axis a).val+1)) 0

@[simp] theorem used_nil : used [] = 0 := rfl

@[simp] theorem used_snoc (w : Word) (a : Dir) :
    used (w++[a]) = max (used w) ((axis a).val+1) := by
  simp [used,List.foldl_append]

theorem used_le (w : Word) : used w ≤ 3 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih => rw [used_snoc]; omega

theorem used_lt (h : a ∈ w) : (axis a).val < used w := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton w b ih =>
    rw [used_snoc]
    simp only [List.mem_append,List.mem_singleton] at h
    rcases h with h|rfl
    · exact lt_of_lt_of_le (ih h) (le_max_left _ _)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

/-- A first visit to an axis uses the even (positive) label of the first
unused axis. The prefix may already use all three axes. -/
inductive Canon : Word → Prop
  | nil : Canon []
  | snoc (w : Word) (a : Dir) (base : Canon w) (bound : a.val ≤ 2*used w) :
    Canon (w++[a])

@[simp] theorem canon_snoc : Canon (w++[a]) ↔ Canon w ∧ a.val ≤ 2*used w := by
  refine ⟨fun h => ?_,fun ⟨hw,ha⟩ => .snoc _ _ hw ha⟩
  generalize he : w++[a] = t at h
  cases h with
  | nil => simp at he
  | snoc v b hv hb =>
    have hl := List.append_inj_left' he rfl
    subst v
    have hr := List.append_inj_right he rfl
    simp at hr
    subst b
    exact ⟨hv,hb⟩

theorem Canon.unique (hw : Canon w) (f : Frame) (hf : Canon (f.act w)) :
    f.act w = w ∧ ∀ d, (axis d).val < used w → f.letter d = d := by
  induction hw with
  | nil => exact ⟨rfl,by simp⟩
  | snoc w a hw ha ih =>
    rw [Frame.act_append,Frame.act_one,canon_snoc] at hf
    obtain ⟨he,hold⟩ := ih hf.1
    have he' : (f.letter a).val ≤ 2*used w := he ▸ hf.2
    have fix : f.letter a = a := by
      by_cases h : (axis a).val < used w
      · exact hold _ h
      by_cases h' : (axis (f.letter a)).val < used w
      · exact f.letter.injective (hold _ h')
      unfold axis at h h'
      simp only at h h'
      apply Fin.ext; omega
    refine ⟨by rw [Frame.act_append,Frame.act_one,he,fix],?_⟩
    intro d hd
    by_cases h : (axis d).val < used w
    · exact hold _ h
    rw [used_snoc] at hd
    have ha' : (axis a).val ≤ used w := by simp only [axis]; omega
    rcases (same_axis d a).mp (Fin.ext (by omega)) with e|e
    · rwa [e]
    rw [e,f.rev,fix]

def clip (m : ℕ) (a : Dir) : Dir := ⟨min a.val (2*m),by omega⟩

theorem clip_ok (m : ℕ) (a : Dir) : (clip m a).val ≤ 2*m := min_le_right _ _

theorem clip_move (w : Word) (a : Dir) :
    ∃ f : Frame, f.act w = w ∧ f.letter a = clip (used w) a := by
  by_cases h : a.val ≤ 2*used w
  · exact ⟨Frame.id,Frame.id_act _,Fin.ext (min_eq_left h).symm⟩
  let b := clip (used w) a
  refine ⟨swap a b,?_,swap_left _ _⟩
  have hb : used w ≤ (axis b).val := by simp only [b,clip,axis]; omega
  have ha : used w ≤ (axis a).val := by simp only [axis]; omega
  have he : (swap a b).act w = w.map id := by
    apply List.map_congr_left
    intro d hd
    exact swap_fixed (ne_of_lt (Fin.lt_def.mpr (lt_of_lt_of_le (used_lt hd) ha)))
      (ne_of_lt (Fin.lt_def.mpr (lt_of_lt_of_le (used_lt hd) hb)))
  simpa using he

theorem exists_canon (w : Word) : ∃ f : Frame, Canon (f.act w) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨Frame.id,.nil⟩
  | append_singleton w a ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg,h⟩ := clip_move (f.act w) (f.letter a)
    refine ⟨f.seq g,?_⟩
    rw [Frame.seq_act,Frame.act_append,Frame.act_one,Frame.act_append,Frame.act_one,hg,h]
    exact .snoc _ _ hf (clip_ok _ _)

def align (w : Word) : Frame := (exists_canon w).choose
def norm (w : Word) : Word := (align w).act w

theorem canon_norm (w : Word) : Canon (norm w) := (exists_canon w).choose_spec

theorem unique_repr {f : Frame} (hf : Canon (f.act w)) : norm w = f.act w := by
  have he : (f.inv.seq (align w)).act (f.act w) = norm w := by
    rw [Frame.seq_act,Frame.inv_act]; rfl
  exact he.symm.trans (hf.unique _ (he.symm ▸ canon_norm w)).1

@[simp] theorem norm_act (f : Frame) (w : Word) : norm (f.act w) = norm w := by
  have he : (f.inv.seq (align w)).act (f.act w) = norm w := by
    rw [Frame.seq_act,Frame.inv_act]; rfl
  exact (unique_repr (f := f.inv.seq (align w)) (he.symm ▸ canon_norm w)).trans he

@[simp] theorem len_norm (w : Word) : (norm w).length = w.length := Frame.length _ _

theorem Canon.normal (hw : Canon w) : norm w = w := (hw.unique _ (canon_norm w)).1

@[simp] theorem norm_nil : norm [] = [] := Canon.nil.normal

theorem Canon.child (hw : Canon w) (a : Dir) :
    norm (w++[a]) = w++[clip (used w) a] := by
  obtain ⟨f,h,ha⟩ := clip_move w a
  rw [← norm_act f,Frame.act_append,Frame.act_one,h,ha]
  exact (Canon.snoc _ _ hw (clip_ok _ _)).normal

theorem norm_snoc (w : Word) (a : Dir) :
    norm (w++[a]) =
    norm w ++ [clip (used (norm w)) ((align w).letter a)] := by
  rw [← norm_act (align w) (w++[a]),Frame.act_append,Frame.act_one]
  exact (canon_norm w).child _

theorem cut_norm (w : Word) (k : ℕ) :
    norm ((norm w).take k) = norm (w.take k) := by
  rw [show norm w = w.map (align w).letter from rfl,← List.map_take]
  exact norm_act (align w) _

theorem drop_norm (w : Word) (k : ℕ) :
    norm ((norm w).drop k) = norm (w.drop k) := by
  rw [show norm w = w.map (align w).letter from rfl,← List.map_drop]
  exact norm_act (align w) _

theorem avg_clip (F : Val) (w : Word) :
    avg (fun a => F (norm (w++[a]))) =
    avg (fun a => F (norm w ++ [clip (used (norm w)) a])) := by
  simp only [norm_snoc,avg]
  rw [Equiv.sum_comp (align w).letter (fun a => F (norm w ++ [clip (used (norm w)) a]))]

end Mott.Walk.Plan
