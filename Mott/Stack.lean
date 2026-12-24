module

public import Mott.LineSum

/-! The repulsion from repeated visits equals the sum of on-site pair counts and pays for missing distinct sites. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Refined

def chooseTwo (k : ℕ) : ℝ := k * ((k:ℝ)-1) / 2

def pile (x : Route L n) (S : Done n) (c : Site L) :=
  ((up S).filter fun i => x i = c).card

theorem pile_pos (x : Route L n) (S : Done n) (c : Site L) :
    0 < pile x S c ↔ c ∈ particles x S := by
  simp [pile,card_pos,Finset.Nonempty,particles]

theorem pile_sum (x : Route L n) (S : Done n) :
    ∑ c, pile x S c = (up S).card :=
  (card_eq_sum_card_fiberwise (t := univ) (f := x) (fun _ _ => mem_univ _)).symm

theorem pair_sum (A : Finset (Fin n)) :
    (∑ i ∈ A, ((A.filter (· < i)).card:ℝ)) = chooseTwo A.card := by
  have hswap : (∑ i ∈ A, ((A.filter (· < i)).card:ℝ)) =
      ∑ i ∈ A, ((A.filter (i < ·)).card:ℝ) := by
    simp only [← sum_boole]
    rw [sum_comm]
  have hf (i : Fin n) (hi : i ∈ A) :
      ((A.filter (· < i)).card:ℝ) + (A.filter (i < ·)).card = A.card - (1:ℝ) := by
    have he : (A.filter (· < i)) ∪ (A.filter (i < ·)) = A.erase i := by
      ext j
      simp only [mem_union,mem_filter,mem_erase]
      exact ⟨fun h => h.elim (fun h => ⟨h.2.ne,h.1⟩) (fun h => ⟨h.2.ne',h.1⟩),
        fun h => (lt_or_gt_of_ne h.1).imp (fun he => ⟨h.2,he⟩) (fun he => ⟨h.2,he⟩)⟩
    have hd : Disjoint (A.filter (· < i)) (A.filter (i < ·)) := disjoint_left.mpr
      fun _ h h' => (mem_filter.mp h).2.not_gt (mem_filter.mp h').2
    rw [← Nat.cast_add,← card_union_of_disjoint hd,he,card_erase_of_mem hi,Nat.cast_sub
      (show 1 ≤ A.card from card_pos.mpr ⟨_,hi⟩),Nat.cast_one]
  have ht := sum_congr rfl hf
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at ht
  unfold chooseTwo
  linarith only [hswap,ht]

theorem overlap_eq (x : Route L n) (S : Done n) :
    (overlap x S : ℝ) = ∑ c, chooseTwo (pile x S c) := by
  rw [overlap,Nat.cast_sum,← sum_fiberwise _ x]
  refine sum_congr rfl fun c _ => ?_
  rw [pile,← pair_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [group,(mem_filter.mp hi).2]

theorem pile_saving (k : ℕ) : (k:ℝ) ≤ (if 0 < k then (1:ℝ) else 0) + chooseTwo k := by
  by_cases h : k ≤ 1
  · interval_cases k <;> norm_num [chooseTwo]
  have hk : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  rw [ite_eq_left (by omega : 0 < k),chooseTwo]
  nlinarith

theorem excess (x : Route L n) (S : Done n) :
    ((up S).card:ℝ) ≤ (particles x S).card + (overlap x S:ℝ) := by
  have h := sum_le_sum (s := univ) fun c _ => pile_saving (pile x S c)
  simp only [← Nat.cast_sum,pile_sum,sum_add_distrib,pile_pos,← overlap_eq,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] at h
  exact h

end Mott.Bath
