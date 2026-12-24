module

public import Mott.Range
public import Mott.Trim
public import Mott.Model

/-! A spatial extension and the cut seen by a labeled segment. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Advance

open Kernel Refined

variable {L n : ℕ}

abbrev Route (L n : ℕ) := Fin n → Site L

def hopTo (a : Site L) (d : Dir) := a + wrap L (Walk.step d)

theorem distinct (a : Site L) (d : Dir) : hopTo a d ≠ a := by
  intro e
  exact wrap_step L d (add_left_cancel (e.trans (add_zero _).symm))

def ext (n : ℕ) : Extra (Event (n+1)) (Event n) where
  f := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  q := Fin.last _
  other := Fin.castSucc_ne_last
  all := by
    intro j hj
    exact ⟨j.castPred hj,Fin.castSucc_castPred j hj⟩

def grow (x : Route L n) (a : Site L) : Route L (n+1) := Fin.snoc x a

@[simp] theorem grow_old (x : Route L n) (a : Site L) (i : Fin n) :
    grow x a i.castSucc = x i := by simp [grow]

@[simp] theorem grow_new (x : Route L n) (a : Site L) :
    grow x a (Fin.last n) = a := by simp [grow]

def initial (x : Route L n) (a : Site L) : Part (grow x a) x where
  seg := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  time := (ext n).f
  mono := fun _ _ h => h
  left _ := rfl
  right _ := rfl
  same i j e := by change grow x a i.castSucc = grow x a j.castSucc; simpa using e

def shorten (S : Done (n+1)) : Done n := pull (ext n).f S

@[simp] theorem mem_shorten (S : Done (n+1)) (i : Event n) :
    i ∈ shorten S ↔ i.castSucc ∈ S := mem_pull _ _ _

theorem old_up (S : Done (n+1)) (i : Fin n) : i.castSucc ∈ up S ↔ i ∈ up (shorten S) := by
  rw [mem_up,mem_up,mem_shorten,mem_shorten]; rfl

theorem old_down (S : Done (n+1)) (i : Fin n) : i.castSucc ∈ down S ↔ i ∈ down (shorten S) := by
  rw [mem_down,mem_down,mem_shorten,mem_shorten]; rfl

theorem new_up (S : Done (n+1)) : Fin.last n ∈ up S ↔
    (ext n).f (Fin.last n) ∈ S ∧ (ext n).q ∉ S := mem_up _ _

theorem new_down (S : Done (n+1)) : Fin.last n ∈ down S ↔
    (ext n).f (Fin.last n) ∉ S ∧ (ext n).q ∈ S := mem_down _ _

def seen (x : Route L n) (A : Finset (Fin n)) (i : ℕ) :=
  (A.filter fun j => j.val < i).image x

@[simp] theorem mem_seen (x : Route L n) (A : Finset (Fin n)) (i : ℕ) (a : Site L) :
    a ∈ seen x A i ↔ ∃ j ∈ A, j.val < i ∧ x j = a := by
  simp only [seen,mem_image,mem_filter,and_assoc]

theorem seen_all (x : Route L n) (A : Finset (Fin n)) : seen x A n = A.image x := by
  simp [seen]

theorem seen_grow (x : Route L n) (a : Site L) (A : Finset (Fin (n+1))) (B : Finset (Fin n))
    (he : ∀ j : Fin n, j.castSucc ∈ A ↔ j ∈ B) (i : ℕ) (hi : i ≤ n) :
    seen (grow x a) A i = seen x B i := by
  ext b
  rw [mem_seen,mem_seen]
  constructor
  · rintro ⟨j,hj,hlt,rfl⟩
    let k : Fin n := ⟨j.val,by omega⟩
    have e : j = k.castSucc := rfl
    exact ⟨k,(he _).mp hj,hlt,(grow_old _ _ _).symm⟩
  rintro ⟨j,hj,hlt,rfl⟩
  exact ⟨j.castSucc,(he j).mpr hj,hlt,grow_old _ _ _⟩

end Mott.Walk.Advance
