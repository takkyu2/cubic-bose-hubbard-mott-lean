module

public import Mott.Canon

/-! Finite tree of representatives and exact number of base states at both required widths. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Plan

variable {a b c : Dir} {u v w : Word} {n m : ℕ}

theorem Canon.base (h : Canon (w++v)) : Canon w := by
  induction v using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton l a ih =>
    rw [← List.append_assoc,canon_snoc] at h
    exact ih h.1

theorem Canon.prefix (h : Canon w) (n : ℕ) : Canon (w.take n) :=
  Canon.base (v := w.drop n) (by simpa using h)

def letters (m : ℕ) := univ.filter fun a : Dir => a.val ≤ 2*m

@[simp] theorem mem_letters : a ∈ letters m ↔ a.val ≤ 2*m := by simp [letters]

def cone : ℕ → Word → Finset Word :=
  Nat.rec (motive := fun _ => Word → Finset Word)
    (fun w => {w}) (fun _ f w => (letters (used w)).biUnion (fun a => f (w++[a])))

theorem cone_step (n : ℕ) (w : Word) :
    cone (n+1) w = (letters (used w)).biUnion (fun a => cone n (w++[a])) := rfl

theorem mem_cone (hw : Canon w) : v ∈ cone n w ↔
    Canon v ∧ ∃ t : Word, t.length = n ∧ w++t = v := by
  induction n generalizing w with
  | zero =>
    change v ∈ ({w} : Finset Word) ↔ _
    simp only [mem_singleton,List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨hw,[],rfl,List.append_nil _⟩
    rintro ⟨_,t,rfl,e⟩
    simpa using e.symm
  | succ n ih =>
    rw [cone_step,mem_biUnion]
    constructor
    · rintro ⟨a,ha,ht⟩
      obtain ⟨hv,t,h1,h2⟩ := (ih (.snoc w a hw (mem_letters.mp ha))).mp ht
      exact ⟨hv,a::t,by simp [h1],by simpa using h2⟩
    rintro ⟨hv,t,ht,rfl⟩
    cases t with
    | nil => simp at ht
    | cons a t =>
      have hw' : Canon (w++[a]) := Canon.base (v := t) (by simpa using hv)
      exact ⟨a,mem_letters.mpr (canon_snoc.mp hw').2,(ih hw').mpr
        ⟨hv,t,by simpa using ht,by simp⟩⟩

theorem root_mem (w : Word) : w ∈ cone n [] ↔ Canon w ∧ w.length = n := by
  simp [mem_cone Canon.nil]

theorem cone_disjoint (hw : Canon w) (n : ℕ) :
    (letters (used w) : Set Dir).PairwiseDisjoint (fun a => cone n (w++[a])) := by
  intro a ha b hb hab
  refine disjoint_left.mpr ?_
  intro v h k
  obtain ⟨_,t,_,e⟩ := (mem_cone (.snoc _ _ hw (mem_letters.mp ha))).mp h
  obtain ⟨_,s,_,p⟩ := (mem_cone (.snoc _ _ hw (mem_letters.mp hb))).mp k
  have he := e.trans p.symm
  simp at he
  exact hab he.1

/-- Number of representatives below a prefix with m used axes. -/
def count : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ f m => if m < 3 then 2*m*f m + f (m+1) else 6*f m)

theorem letters_sum (f : ℕ → ℕ) (hm : m ≤ 3) :
    (∑ a ∈ letters m, f (max m ((axis a).val+1))) =
      if m < 3 then 2*m*f m + f (m+1) else 6*f m := by
  rw [letters,sum_filter]
  change (∑ a : Fin 6, if a.val ≤ 2*m then f (max m ((axis a).val+1)) else 0) = _
  interval_cases m <;> norm_num [Fin.sum_univ_succ,axis] <;> ring

theorem card_cone (hw : Canon w) (n : ℕ) : (cone n w).card = count n (used w) := by
  induction n generalizing w with
  | zero => exact card_singleton _
  | succ n ih =>
    rw [cone_step,card_biUnion (cone_disjoint hw n)]
    refine (sum_congr rfl (g := fun a => count n (max (used w) ((axis a).val+1))) ?_).trans
      (letters_sum (count n) (used_le _))
    intro a ha
    rw [ih (.snoc _ _ hw (mem_letters.mp ha)),used_snoc]

theorem state_counts :
    (cone 9 []).card = 226496 ∧ (cone 11 []).card = 7821056 := by
  rw [card_cone Canon.nil,card_cone Canon.nil,used_nil]
  decide +kernel

end Mott.Walk.Plan
