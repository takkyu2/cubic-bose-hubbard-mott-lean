module

public import Mott.Rewind

/-! Oriented and unoriented adjacency counts on periodic boxes, without collapsing parallel bonds. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Advance

open Kernel Refined

variable {L n : ℕ}

def arc (a : Site L) (B : Finset (Site L)) :=
  ∑ d : Dir, if hopTo a d ∈ B then (1:ℝ) else 0

def links (A B : Finset (Site L)) := ∑ a ∈ A, arc a B

theorem arc_nn (a : Site L) (B : Finset (Site L)) : 0 ≤ arc a B :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem links_nn (A B : Finset (Site L)) : 0 ≤ links A B :=
  sum_nonneg fun _ _ => arc_nn _ _

theorem links_all (A : Finset (Site L)) : links A univ = 6 * (A.card : ℝ) := by
  simp [links,arc,Dir,mul_comm]

theorem links_ij (A B : Finset (Site L)) :
    links A B = ∑ e : Site L × Dir,
      if e.1 ∈ A ∧ hopTo e.1 e.2 ∈ B then (1:ℝ) else 0 := by
  rw [links,Fintype.sum_prod_type]
  have he : A = univ.filter (· ∈ A) := by simp
  conv_lhs => rw [he,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A <;> simp [hi,arc]

def backEdge (L : ℕ) : Equiv.Perm (Site L × Dir) where
  toFun e := (hopTo e.1 e.2,inverseDir e.2)
  invFun e := (hopTo e.1 e.2,inverseDir e.2)
  left_inv _ := by simp [hop_back,inverse_twice]
  right_inv _ := by simp [hop_back,inverse_twice]

theorem links_comm (A B : Finset (Site L)) : links A B = links B A := by
  rw [links_ij,links_ij]
  conv_rhs => rw [← Equiv.sum_comp (backEdge L)]
  simp [backEdge,hop_back,and_comm]

theorem links_union (A B C : Finset (Site L)) (h : Disjoint A B) :
    links (A ∪ B) C = links A C + links B C := sum_union h

theorem links_union_right (A B C : Finset (Site L)) (h : Disjoint B C) :
    links A (B ∪ C) = links A B + links A C := by
  rw [links_comm,links_union _ _ _ h,links_comm B,links_comm C]

theorem links_ext (A B : Finset (Site L)) (h : Disjoint A B) :
    links A (A ∪ B)ᶜ = 6 * A.card - links A A - links A B := by
  have he := links_union_right A (A ∪ B) (A ∪ B)ᶜ disjoint_compl_right
  rw [show (A ∪ B) ∪ (A ∪ B)ᶜ = univ from sup_compl_eq_top] at he
  rw [links_all,links_union_right A A B h] at he
  linarith

def particles (x : Route L n) (S : Done n) := (up S).image x
def holes (x : Route L n) (S : Done n) := (down S).image x

theorem apart (x : Route L n) (S : Done n) (h : allowed x S) :
    Disjoint (holes x S) (particles x S) := by
  rw [allowed,decide_eq_true_eq] at h
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,e⟩ := mem_image.mp hb
  obtain rfl := h i hi j (mem_union_left _ hj) e
  exact ((mem_down _ _).mp hi).1 ((mem_up _ _).mp hj).1

theorem holes_card (x : Route L n) (S : Done n) (h : allowed x S) :
    (holes x S).card = (down S).card := by
  rw [allowed,decide_eq_true_eq] at h
  exact card_image_of_injOn fun i hi j hj e => h i hi j (mem_union_right _ hj) e.symm

end Mott.Walk.Advance
