module

public import Mott.Bind

/-! The three chronological hopping words are recovered uniquely even when a word is empty. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

abbrev Triple (L : ℕ) := List (Edge L) × List (Edge L) × List (Edge L)

def plain (l : List (Edge L)) : List (Act L) := l.map Sum.inr

def inject (s : Bool) (t : Triple L) :=
  plain t.1 ++ .inl s :: (plain t.2.1 ++ .inl (!s) :: plain t.2.2)

theorem plain_inj : Function.Injective (plain (L := L)) := by
  intro l r he
  have h := congrArg (List.map (Sum.elim (fun _ => (0,true,0) : Bool → Edge L) id)) he
  simpa [plain,List.map_map,Function.comp_def] using h

theorem first_inj {l r : List (Edge L)} {u v : List (Act L)} {s : Bool}
    (he : plain l ++ .inl s :: u = plain r ++ .inl s :: v) : l = r ∧ u = v := by
  induction l generalizing r with
  | nil =>
    cases r <;> simp [plain] at he ⊢
    exact he
  | cons e l ih =>
    cases r with
    | nil => simp [plain] at he
    | cons f r =>
      simp only [plain,List.map_cons,List.cons_append,List.cons.injEq,Sum.inr.injEq] at he
      obtain ⟨rfl,hv⟩ := ih he.2
      exact ⟨by rw [he.1],hv⟩

theorem inject_inj (s : Bool) : Function.Injective (inject (L := L) s) := by
  rintro ⟨a,b,c⟩ ⟨e,f,g⟩ he
  obtain ⟨rfl,hm⟩ := first_inj he
  obtain ⟨rfl,hr⟩ := first_inj hm
  exact congrArg (fun j => (a,b,j)) (show c = g from plain_inj hr)

theorem insert_once (s : Bool) (t : Triple L) (b : Bool) :
    ∃ j, ∀ i, (inject s t).get i = Sum.inl b ↔ i = j := by
  have hc : (univ.filter fun i => (inject s t).get i = Sum.inl b).card = 1 := by
    rw [← List.count_ofFn]
    have hn [BEq (Act L)] [LawfulBEq (Act L)] (l : List (Edge L)) :
        (plain l).count (Sum.inl b) = 0 := by
      simp [List.count_eq_zero,plain]
    rw [List.ofFn_get]
    cases s <;> cases b <;> simp [inject,hn]
  rw [card_eq_one] at hc
  obtain ⟨j,hj⟩ := hc
  exact ⟨j,fun i => by simpa using Finset.ext_iff.mp hj i⟩

theorem choose_layout (s : Bool) (t : Triple L) : Nonempty (Layout (inject s t).get) := by
  obtain ⟨i,hi⟩ := insert_once s t true
  obtain ⟨j,hj⟩ := insert_once s t false
  exact ⟨⟨i,j,hi,hj⟩⟩

end Mott.Bath
