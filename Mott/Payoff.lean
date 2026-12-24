module

public import Mott.Unlock

/-! Track particle and hole gains through the release order and recover the internal edge-accounting loss. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {x i j : Site L} {O C A P : Finset (Site L)} {r g : ℝ}

open Refined

def hPrice (A : Finset (Site L)) := cA*(6*A.card - links A A/2)

def pPrice (O A P : Finset (Site L)) :=
  cP*links P O - tax*(6*P.card-links P O) +
    (D+2*tax)*(6*P.card-links P A-links P P/2-links P O)

theorem arc_free (x : Site L) (A : Finset (Site L)) :
    arc x Aᶜ = 6 - arc x A := by
  have h := links_union_right {x} A Aᶜ disjoint_compl_right
  rw [show A ∪ Aᶜ = univ from sup_compl_eq_top,links_all] at h
  simp [links] at h
  linarith

theorem arc_open (x : Site L) (hd : Disjoint A P) :
    arc x (A ∪ P)ᶜ = 6 - arc x A - arc x P := by
  have hh := links_union_right {x} A P hd
  simp only [links,sum_singleton] at hh
  rw [arc_free,hh]; ring

theorem links_add (hx : x ∉ P) (A : Finset (Site L)) :
    links (insert x P) A = arc x A + links P A := sum_insert hx

theorem links_self (hx : x ∉ P) :
    links (insert x P) (insert x P) = 2*arc x P + links P P := by
  have he : arc x (insert x P) = arc x P := by
    rw [← sum_edge,← sum_edge,sum_insert hx,edge_self,zero_add]
  rw [links_add hx,he,links_comm P,links_add hx]; ring

theorem hPrice_insert (hx : x ∉ A) (O : Finset (Site L)) :
    hPrice (insert x A) = hPrice A + earn false (arc x Aᶜ) (arc x O) := by
  simp only [hPrice,links_self hx,earn,Bool.false_eq_true,ite_false,arc_free,
    card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
  ring

theorem pPrice_insert (hd : Disjoint A P) (hx : x ∉ P) (O : Finset (Site L)) :
    pPrice O A (insert x P) = pPrice O A P +
      earn true (arc x (A ∪ P)ᶜ) (arc x O) := by
  simp only [pPrice,links_self hx,links_add hx,earn,ite_true,face,arc_open x hd,
    card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
  ring

theorem total_price (hd : Disjoint A P) :
    hPrice A + pPrice (A ∪ P)ᶜ A P = ah*A.card + ap*P.card - loss A P := by
  have hh := links_ext P A hd.symm
  rw [union_comm P A] at hh
  rw [hPrice,pPrice,hh,links_comm P A,ah,ap,loss]
  ring

end Mott.Gas
