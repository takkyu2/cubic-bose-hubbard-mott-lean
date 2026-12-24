module

public import Mott.Links

/-! Every occupied neighboring site removes some landing mass in one order or the other. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Advance

open Kernel Refined

variable {L n : ℕ}

def reduceAt (P H : Finset (Site L)) (b : Site L) :=
  (if b ∈ H then (1:ℝ)/6 else 0) + (if b ∈ P then 1/Y else 0)

theorem chance_loss (x : Route L n) (T : Finset (Fin n)) (i : Fin n) (b : Site L)
    (h : b ∈ T.image x) (hb : b ≠ x i) :
    b ∈ seen x T i ∨ b ∈ seen (turn x) (turnSet T) i.rev := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  rcases lt_or_gt_of_ne (show j ≠ i from fun e => hb (by rw [e])) with he|he
  · exact Or.inl ((mem_seen _ _ _ _).mpr ⟨j,hj,he,rfl⟩)
  refine Or.inr ((mem_seen _ _ _ _).mpr ⟨j.rev,by simp [hj],?_,by simp [turn]⟩)
  exact Fin.rev_lt_rev.mpr he

theorem two_chances {P H Q K A B : Finset (Site L)} {b : Site L}
    (ha : Disjoint A B) (hp : b ∈ A → b ∈ P ∨ b ∈ Q)
    (hh : b ∈ B → b ∈ H ∨ b ∈ K) :
    chance P H b + chance Q K b + reduceAt A B b ≤ 2/6 := by
  by_cases hb : b ∈ B
  · have hn := disjoint_right.mp ha hb
    rw [reduceAt,ite_eq_left hb,ite_eq_right hn]
    rcases hh hb with h|h
    · have he : chance P H b = 0 := by simp [chance,h]
      rw [he]
      linarith only [chance_le Q K b]
    have he : chance Q K b = 0 := by simp [chance,h]
    rw [he]
    linarith only [chance_le P H b]
  rw [reduceAt,ite_eq_right hb]
  by_cases hc : b ∈ A
  · rw [ite_eq_left hc]
    have hq (P H : Finset (Site L)) (h : b ∈ P) : chance P H b + 1/Y ≤ 1/6 := by
      simp [chance,h]; split <;> norm_num [X,Y]
    rcases hp hc with h|h
    · linarith only [hq P H h,chance_le Q K b]
    linarith only [hq Q K h,chance_le P H b]
  rw [ite_eq_right hc]
  linarith only [chance_le P H b,chance_le Q K b]

theorem two_avail (x : Route L n) (S : Done n) (h : allowed x S) (i : Fin n) :
    avail x S i (x i) + avail (turn x) (mirror S) i.rev (x i) +
        (arc (x i) (holes x S)/6 + arc (x i) (particles x S)/Y) ≤ 2 := by
  have he (d : Dir) :
      chance (seen x (up S) i) (seen x (down S) i) (hopTo (x i) d) +
      chance (seen (turn x) (up (mirror S)) i.rev)
        (seen (turn x) (down (mirror S)) i.rev) (hopTo (x i) d) +
      reduceAt (particles x S) (holes x S) (hopTo (x i) d) ≤ 2/6 := by
    rw [up_mirror,down_mirror]
    exact two_chances (apart x S h).symm
      (fun h' => chance_loss x _ i _ h' (distinct _ _))
      (fun h' => chance_loss x _ i _ h' (distinct _ _))
  have hsum := sum_le_sum (s := univ) fun d _ => he d
  have hr (A B : Finset (Site L)) :
      (∑ d, reduceAt A B (hopTo (x i) d)) = arc (x i) B / 6 + arc (x i) A / Y := by
    simp only [reduceAt,arc,sum_add_distrib,Finset.sum_div,ite_div,zero_div]
  rw [sum_add_distrib,sum_add_distrib,hr] at hsum
  norm_num only [sum_const,card_univ,Dir,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  exact hsum.trans (by norm_num)

end Mott.Walk.Advance
