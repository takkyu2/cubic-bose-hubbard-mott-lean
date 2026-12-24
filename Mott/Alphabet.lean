module

public import Mott.Flux

/-! Truncated interleavings of arbitrary finite alphabets, including both exterior regions. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Stream

variable {α σ : Type}

/-- Nonnegative, deterministic transition for each letter. The endpoint
payoff includes the last resolvent denominator. -/
structure Rules (α σ : Type) where
  finish : σ → ℝ
  pay : σ → α → ℝ
  move : σ → α → σ
  finish_nn : ∀ x, 0 ≤ finish x
  pay_nn : ∀ x i, 0 ≤ pay x i

namespace Rules

variable (B : Rules α σ)

def score : List α → σ → ℝ :=
  List.rec (motive := fun _ => σ → ℝ) B.finish
    (fun a _ v s => B.pay s a * v (B.move s a))

@[simp] theorem nil (s : σ) : B.score [] s = B.finish s := rfl
@[simp] theorem cons (s : σ) (a : α) (l : List α) :
    B.score (a::l) s = B.pay s a * B.score l (B.move s a) := rfl

theorem score_nn (l : List α) (s : σ) : 0 ≤ B.score l s := by
  induction l generalizing s with
  | nil => exact B.finish_nn _
  | cons a l ih => exact mul_nonneg (B.pay_nn _ _) (ih _)

variable [Fintype α]

def advance (v : σ → ℝ) (s : σ) := B.finish s + ∑ i, B.pay s i * v (B.move s i)

def partialSum : ℕ → σ → ℝ :=
  Nat.rec (motive := fun _ => σ → ℝ) 0 (fun _ v => B.advance v)

@[simp] theorem partial_zero (s : σ) : B.partialSum 0 s = 0 := rfl

theorem partial_succ (n : ℕ) (s : σ) :
    B.partialSum (n+1) s = B.advance (B.partialSum n) s := rfl

theorem partial_nn (n : ℕ) (s : σ) : 0 ≤ B.partialSum n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (B.finish_nn s) (sum_nonneg fun _ _ => mul_nonneg (B.pay_nn _ _) (ih _))

theorem partial_step (n : ℕ) (s : σ) : B.partialSum n s ≤ B.partialSum (n+1) s := by
  induction n generalizing s with
  | zero => exact B.partial_nn _ _
  | succ n ih =>
    rw [partial_succ _ (n+1),partial_succ _ n s,advance,advance]
    exact add_le_add le_rfl (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (ih _) (B.pay_nn _ _))

def strings (α : Type) [Fintype α] : ℕ → Finset (List α) :=
  Nat.rec (motive := fun _ => Finset (List α)) ∅
    (fun _ S => insert [] (univ.biUnion fun a => S.image (List.cons a)))

theorem strings_succ (n : ℕ) : strings α (n+1) =
    insert [] (univ.biUnion fun a => (strings α n).image (List.cons a)) := rfl

@[simp] theorem mem_strings {l : List α} {n : ℕ} : l ∈ strings α n ↔ l.length < n := by
  induction n generalizing l with
  | zero => simp [show strings α 0 = ∅ from rfl]
  | succ n ih =>
    cases l <;> simp [strings_succ,ih]

theorem sum_strings (n : ℕ) (s : σ) :
    ∑ l ∈ strings α n, B.score l s = B.partialSum n s := by
  induction n generalizing s with
  | zero => simp [show strings α 0 = ∅ from rfl]
  | succ n ih =>
    have hd : Set.PairwiseDisjoint (↑(univ : Finset α))
        (fun a => (strings α n).image (List.cons a)) := by
      intro i _ j _ hij
      apply disjoint_left.mpr
      intro x hi hj
      obtain ⟨l,_,rfl⟩ := mem_image.mp hi
      obtain ⟨l',_,he⟩ := mem_image.mp hj
      exact hij (List.cons.inj he).1.symm
    rw [strings_succ,sum_insert (by simp),sum_biUnion hd,partial_succ,advance,nil]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [sum_image (fun l _ l' _ he => (List.cons.inj he).2),← ih,mul_sum]
    exact sum_congr rfl fun l _ => rfl

theorem bound (S : Finset (List α)) (s : σ) :
    (∑ l ∈ S, B.score l s) ≤ B.partialSum (S.sup List.length + 1) s := by
  rw [← B.sum_strings]
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hl => mem_strings.mpr (Nat.lt_succ_of_le (le_sup (f := List.length) hl)))
    (fun l _ _ => B.score_nn l s)

end Rules

end Mott.Stream
