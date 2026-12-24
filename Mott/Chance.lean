module

public import Mott.Advance

/-! The exact hazard paid on each active line and a small positive tail rate. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Advance

open Kernel Refined

variable {L n : ℕ}

/-- The two summands are the probabilities per direction. Access for a
particle is forbidden at an existing hole. A hole also excludes a particle. -/
def chance (P H : Finset (Site L)) (a : Site L) :=
  (if a ∈ H then 0 else 2/X) + (if a ∈ H ∨ a ∈ P then 0 else 1/Y)

theorem chance_nn (P H : Finset (Site L)) (a : Site L) : 0 ≤ chance P H a := by
  unfold chance; split_ifs <;> norm_num [X,Y]

theorem chance_le (P H : Finset (Site L)) (a : Site L) : chance P H a ≤ 1/6 := by
  unfold chance; split_ifs <;> norm_num [X,Y]

def avail (x : Route L n) (S : Done n) (i : ℕ) (a : Site L) :=
  ∑ d : Dir, chance (seen x (up S) i) (seen x (down S) i) (hopTo a d)

theorem avail_nn (x : Route L n) (S : Done n) (i : ℕ) (a : Site L) :
    0 ≤ avail x S i a := sum_nonneg fun _ _ => chance_nn _ _ _

theorem avail_le (x : Route L n) (S : Done n) (i : ℕ) (a : Site L) :
    avail x S i a ≤ 1 := by
  apply le_trans (sum_le_sum (s := univ) fun d _ =>
    chance_le (seen x (up S) i) (seen x (down S) i) (hopTo a d))
  norm_num [Dir]

theorem avail_old (x : Route L n) (a b : Site L) (S : Done (n+1)) (i : ℕ) (hi : i ≤ n) :
    avail (grow x a) S i b = avail x (shorten S) i b := by
  rw [avail,seen_grow _ _ _ _ (old_up S) _ hi,seen_grow _ _ _ _ (old_down S) _ hi]
  rfl

theorem seen_ne (x : Route L n) (a b : Site L) (hb : b ≠ a)
    (A : Finset (Fin (n+1))) :
    b ∈ seen (grow x a) A (n+1) ↔ b ∈ seen (grow x a) A n := by
  rw [mem_seen,mem_seen]
  constructor
  · rintro ⟨i,hi,_,he⟩
    refine ⟨i,hi,?_,he⟩
    by_contra! hl
    have e : i = Fin.last n := Fin.ext (by simp; omega)
    rw [e,grow_new] at he
    exact hb he.symm
  rintro ⟨i,hi,_,he⟩
  exact ⟨i,hi,i.isLt,he⟩

theorem avail_self (x : Route L n) (a : Site L) (S : Done (n+1)) :
    avail (grow x a) S (n+1) a = avail x (shorten S) n a := by
  rw [← avail_old x a a S n le_rfl,avail,avail]
  apply sum_congr rfl
  intro d _
  simp only [chance,seen_ne x a (hopTo a d) (distinct a d)]

def eps : ℝ := 1/10^8
theorem eps_pos : 0 < eps := by norm_num [eps]

def single (x : Route L n) (S : Done n) (i : Fin n) :=
  (if i ∈ up S then X*avail x S i (x i)+eps else 0) +
  (if i ∈ down S then Y*avail x S i (x i)+eps else 0)

theorem single_nn (x : Route L n) (S : Done n) (i : Fin n) : 0 ≤ single x S i := by
  have := avail_nn x S i (x i)
  unfold single X Y eps
  split_ifs <;> positivity

def holding (x : Route L n) (S : Done n) := ∑ i, single x S i

theorem holding_pos (x : Route L n) {S : Done n} (hs : S.Nonempty) (hu : S ≠ univ) :
    0 < holding x S := by
  apply sum_pos' (fun i _ => single_nn x S i)
  rcases crossed hs hu with ⟨i,hi⟩|⟨i,hi⟩
  · refine ⟨i,mem_univ _,?_⟩
    have := avail_nn x S i (x i)
    rw [single,ite_eq_left hi]; unfold X Y eps; split <;> positivity
  refine ⟨i,mem_univ _,?_⟩
  have := avail_nn x S i (x i)
  rw [single,ite_eq_left hi]; unfold X Y eps; split <;> positivity

theorem holding_grow (x : Route L n) (a : Site L) (S : Done (n+1)) :
    holding (grow x a) S = holding x (shorten S) +
      (if Fin.last n ∈ up S then X*avail x (shorten S) n a+eps else 0) +
      (if Fin.last n ∈ down S then Y*avail x (shorten S) n a+eps else 0) := by
  rw [holding,Fin.sum_univ_castSucc,add_assoc]
  congr 1
  · unfold holding
    apply sum_congr rfl
    intro i _
    simp only [single,old_up,old_down,grow_old,Fin.val_castSucc,avail_old _ _ _ _ _ i.isLt.le]
  simp only [single,grow_new,Fin.val_last,avail_old _ _ _ _ _ le_rfl]

end Mott.Walk.Advance
