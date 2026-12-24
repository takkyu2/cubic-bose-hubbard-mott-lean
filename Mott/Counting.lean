module

public import Mott.Columns

/-! Compute the exact pair overlap by counting earlier active segments at each site. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

variable {C : Type} [DecidableEq C] {r : Rates} {s : Fin n → C} {v : ℕ}

/-- Simultaneous multiplication by the number of indices selected at each cut. -/
def timesCount {k : ℕ} (selector : Fin k → ℕ) (v : ℕ) :=
  acc fun i => v &&& selector i

theorem read_count {k : ℕ} {X : Fin k → ℕ} {f : Done n → ℕ}
    {u : Done n → Finset (Fin k)} (h : ∀ j, Valid w (X j) (fun S => j ∈ u S))
    (hv : Read w v f) (hb : ∀ S, (u S).card * f S < 2^w) :
    Read w (timesCount X v) (fun S => (u S).card * f S) := by
  have he (S : Done n) : (∑ j, if j ∈ u S then f S else 0) = (u S).card * f S := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
  refine (Read.sum (fun j => (h j).select hv) ?_).congr he
  intro S
  exact (he S).trans_lt (hb S)

def earlier (s : Fin n → C) (S : Done n) (i : Fin n) := (group s S i).filter (· < i)

def earlierAt (w : ℕ) (s : Fin n → C) (i j : Fin n) :=
  if j < i ∧ s j = s i then upMask w j else 0

theorem earlier_ok (hw : 0 < w) (s : Fin n → C) (i j : Fin n) :
    Valid w (earlierAt w s i j) (fun S : Done n => j ∈ earlier s S i) := by
  intro S
  refine (Shows.guard _ (shows_up hw S j)).iff ?_
  simp only [earlier,group,mem_filter]; tauto

def overlapTimes (w : ℕ) (s : Fin n → C) (v : ℕ) :=
  acc fun i => timesCount (earlierAt w s i) v &&& upMask w i

theorem count_le (F : Finset (Fin n)) : F.card ≤ n := by
  simpa using card_le_univ F

theorem overlap_le (s : Fin n → C) (S : Done n) : overlap s S ≤ n*n := by
  unfold overlap
  refine (sum_le_card_nsmul _ _ _ (fun i _ => count_le _)).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right n (count_le _)

theorem read_overlap {f : Done n → ℕ} (hw : 0 < w) (s : Fin n → C)
    (hv : Read w v f) (h₁ : ∀ S, n * f S < 2^w) (h₂ : ∀ S, n*n*f S < 2^w) :
    Read w (overlapTimes w s v) (fun S => overlap s S * f S) := by
  have he (S : Done n) :
      (∑ i, if i ∈ up S then (earlier s S i).card*f S else 0) = overlap s S * f S := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul]; rfl
  have hb (i : Fin n) (S : Done n) : (earlier s S i).card * f S < 2^w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (count_le _)) (h₁ S)
  refine (Read.sum (fun i => (up_ok hw i).select
    (read_count (earlier_ok hw s i) hv (hb i))) ?_).congr he
  intro S
  exact (he S).trans_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (overlap_le s S)) (h₂ S))

end Mott.Walk.Lanes
