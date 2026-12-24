module

public import Mott.Channel

/-! The endpoint test controls both exterior time regions without multiplying by the volume. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Stream

variable {α σ : Type}

open Kernel

variable {ι κ β : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] [Fintype β]

namespace System

variable {A : System ι κ β} {v : κ → ℝ}

/-- Applying the shifted background Hamiltonian, undoing a single jump expansion. -/
def apply (A : System ι κ β) (S : Finset ι) (u : κ → ℝ) (m : κ) :=
  A.den S m * u m - A.backPart u S m

/-- The endpoint vector is the unmodified resolvent applied to the base configuration. -/
structure Ends (A : System ι κ β) (v : κ → ℝ) : Prop where
  nonneg : ∀ m, 0 ≤ v m
  right : ∀ m, A.apply univ v m = A.final univ m
  left : ∀ u, v ⬝ᵥ A.apply ∅ u = u A.base

omit [Fintype κ] in
theorem source_bound (A : System ι κ β) (n : ℕ) (S : Finset ι) (m : κ) :
    A.apply S (A.sum (n+1) S) m ≤ A.final S m + A.openPart (A.sum n) S m := by
  rw [apply,A.step_eq]
  linarith only [A.back_mono S (A.sum_step n S) m]

theorem Ends.right_sum (b : A.Ends v) (n : ℕ) (m : κ) : A.sum n univ m ≤ v m := by
  induction n generalizing m with
  | zero => exact b.nonneg _
  | succ n ih =>
    apply (mul_le_mul_iff_right₀ (A.den_pos univ m)).mp
    rw [A.step_eq,show A.openPart (A.sum n) univ m = 0 by simp [openPart],zero_add,
      ← b.right,apply]
    linarith only [A.back_mono univ ih m]

variable [Nonempty ι]

theorem Ends.left_sum (b : A.Ends v) (n : ℕ) :
    A.sum (n+1) ∅ A.base ≤ v ⬝ᵥ A.openPart (A.sum n) ∅ := by
  rw [← b.left (A.sum (n+1) ∅)]
  refine dotProduct_le_dotProduct_of_nonneg_left (fun m => ?_) b.nonneg
  have h := A.source_bound n ∅ m
  simpa [final,Ne.symm univ_nonempty.ne_empty] using h

end System

def size {κ : Type} [Fintype κ] (u : κ → ℝ) := Real.sqrt (u ⬝ᵥ u)

theorem size_nn (u : κ → ℝ) : 0 ≤ size u := Real.sqrt_nonneg _

theorem size_mul (u : κ → ℝ) : size u * size u = u ⬝ᵥ u := by
  exact Real.mul_self_sqrt (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem size_mono {u v : κ → ℝ} (hu : ∀ m, 0 ≤ u m) (h : ∀ m, u m ≤ v m) :
    size u ≤ size v :=
  Real.sqrt_le_sqrt (sum_le_sum fun i _ =>
    mul_le_mul (h i) (h i) (hu _) ((hu _).trans (h _)))

theorem cauchy (u v : κ → ℝ) : u ⬝ᵥ v ≤ size u * size v := by
  simpa only [dotProduct,size,sq] using Real.sum_mul_le_sqrt_mul_sqrt univ u v

end Mott.Stream
