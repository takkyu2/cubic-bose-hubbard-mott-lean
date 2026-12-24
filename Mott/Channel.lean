module

public import Mott.Alphabet

/-! Separate open and background transitions in a single positive recursion. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Stream

variable {α σ : Type}

open Kernel

variable {ι κ β : Type} [DecidableEq ι] [Fintype ι] [Fintype β]

/-- While the open events completed form S, the background evolves with
the specified row denominator and weighted moves. -/
structure System (ι κ β : Type) [DecidableEq ι] [Fintype ι] where
  clock : Clock ι
  den : Finset ι → κ → ℝ
  amp : Finset ι → κ → β → ℝ
  next : κ → β → κ
  base : κ
  den_pos : ∀ S m, 0 < den S m
  amp_nn : ∀ S m e, 0 ≤ amp S m e

namespace System

variable (A : System ι κ β)

def final (S : Finset ι) (m : κ) : ℝ := if S = univ ∧ m = A.base then 1 else 0

def raw (S : Finset ι) (m : κ) : ι ⊕ β → ℝ :=
  Sum.elim (fun i => if i ∈ S then 0 else A.clock.edge S i) (A.amp S m)

def jump (S : Finset ι) (m : κ) : ι ⊕ β → Finset ι × κ :=
  Sum.elim (fun i => (insert i S,m)) (fun e => (S,A.next m e))

def rules : Rules (ι ⊕ β) (Finset ι × κ) where
  finish z := A.final z.1 z.2 / A.den z.1 z.2
  pay z a := A.raw z.1 z.2 a / A.den z.1 z.2
  move z := A.jump z.1 z.2
  finish_nn z := div_nonneg (by unfold final; split <;> norm_num) (A.den_pos _ _).le
  pay_nn z a := by
    apply div_nonneg _ (A.den_pos _ _).le
    cases a with
    | inl i => simp only [raw,Sum.elim_inl]; split; exact le_rfl; exact A.clock.nonneg _ _
    | inr e => exact A.amp_nn _ _ _

def sum (n : ℕ) (S : Finset ι) (m : κ) := A.rules.partialSum n (S,m)

theorem sum_nn (n : ℕ) (S : Finset ι) (m : κ) : 0 ≤ A.sum n S m := A.rules.partial_nn _ _

theorem sum_step (n : ℕ) (S : Finset ι) (m : κ) : A.sum n S m ≤ A.sum (n+1) S m :=
  A.rules.partial_step _ _

@[simp] theorem sum_zero (S : Finset ι) (m : κ) : A.sum 0 S m = 0 := rfl

def openPart (v : Finset ι → κ → ℝ) (S : Finset ι) (m : κ) :=
  ∑ i ∈ Sᶜ, A.clock.edge S i * v (insert i S) m

def backPart (v : κ → ℝ) (S : Finset ι) (m : κ) :=
  ∑ e, A.amp S m e * v (A.next m e)

theorem back_mono (S : Finset ι) {u v : κ → ℝ} (huv : ∀ m, u m ≤ v m) (m : κ) :
    A.backPart u S m ≤ A.backPart v S m :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (huv _) (A.amp_nn _ _ _)

theorem step_eq (n : ℕ) (S : Finset ι) (m : κ) :
    A.den S m * A.sum (n+1) S m =
      A.final S m + (A.openPart (A.sum n) S m + A.backPart (A.sum n S) S m) := by
  rw [sum,Rules.partial_succ,Rules.advance,mul_add,mul_sum,Fintype.sum_sum_type]
  have hp := (A.den_pos S m).ne'
  change A.den S m * (A.final S m / A.den S m) + _ = _
  rw [mul_div_cancel₀ _ hp]
  congr 1
  simp only [rules,raw,jump,Sum.elim_inl,Sum.elim_inr,← mul_assoc,mul_div_cancel₀ _ hp,
    openPart,backPart,sum]
  rw [show Sᶜ = univ.filter fun i => i ∉ S by ext; simp, sum_filter]
  simp [ite_mul]

end System

end Mott.Stream
