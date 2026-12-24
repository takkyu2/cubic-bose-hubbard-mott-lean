module

public import Mott.Ends

/-! Sum all orders and all background histories by a quadratic form comparison and the backward clock recurrence. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Stream

variable {α σ : Type}

open Kernel

variable {ι κ β : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] [Fintype β]
namespace System

variable {A : System ι κ β} {v : κ → ℝ}

/-- A background quadratic form bound is needed only at proper,
nonempty cuts and for nonnegative test vectors. -/
def Coercive (A : System ι κ β) : Prop :=
  ∀ S, S.Nonempty → S ≠ univ → ∀ u : κ → ℝ, (∀ m, 0 ≤ u m) →
    A.clock.rate S * (u ⬝ᵥ u) ≤ u ⬝ᵥ A.apply S u

omit [Fintype β] in
theorem open_bound (A : System ι κ β) (u : κ → ℝ) (f : Finset ι → κ → ℝ)
    (S : Finset ι) (K : ℝ) (hf : ∀ T : Finset ι, T.Nonempty → size (f T) ≤ K * A.clock.future T) :
    u ⬝ᵥ A.openPart f S ≤ size u * (K * A.clock.outgoing A.clock.future S) := by
  rw [Clock.outgoing,mul_sum,mul_sum]
  unfold dotProduct openPart
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  have hc := (cauchy u (f (insert i S))).trans
    (mul_le_mul_of_nonneg_left (hf _ (insert_nonempty _ _)) (size_nn u))
  have he := mul_le_mul_of_nonneg_left hc (A.clock.nonneg S i)
  rw [dotProduct,mul_sum] at he
  simp only [mul_left_comm (A.clock.edge _ _) (u _)] at he
  exact he.trans (le_of_eq (by ring))

variable [Nonempty ι]

theorem size_bound (b : A.Ends v) (c : A.Coercive) (n : ℕ) :
    ∀ S : Finset ι, S.Nonempty → size (A.sum n S) ≤ size v * A.clock.future S := by
  induction n with
  | zero =>
    intro S _
    have hu := mul_nonneg (size_nn v) (A.clock.future_nn S)
    simpa [size,dotProduct] using hu
  | succ n ih =>
    intro S hs
    by_cases hu : S = univ
    · rw [hu,Clock.future_full,mul_one]
      exact size_mono (A.sum_nn _ _) (b.right_sum _)
    let u := A.sum (n+1) S
    have h : ∀ m, A.apply S u m ≤ A.openPart (A.sum n) S m := fun m => by
      simpa [final,hu] using A.source_bound n S m
    have hh := ((c S hs hu u (A.sum_nn _ _)).trans
      (dotProduct_le_dotProduct_of_nonneg_left h (A.sum_nn _ _))).trans
      (A.open_bound u (A.sum n) S (size v) ih)
    rw [A.clock.backward_eq,ite_eq_right hs.ne_empty,add_zero,← size_mul u] at hh
    rcases (size_nn u).eq_or_lt with he|hp
    · change size u ≤ _
      rw [← he]
      exact mul_nonneg (size_nn _) (A.clock.future_nn _)
    apply (mul_le_mul_iff_right₀ (mul_pos (A.clock.positive S hs hu) hp)).mp
    change _ * size u ≤ _
    linarith only [hh]

theorem point_bound (b : A.Ends v) (c : A.Coercive) (n : ℕ) :
    A.sum n ∅ A.base ≤ A.clock.value * (v ⬝ᵥ v) := by
  cases n with
  | zero =>
    rw [sum_zero,Clock.value_eq,← size_mul]
    exact mul_nonneg (A.clock.future_nn _) (mul_self_nonneg _)
  | succ n =>
    refine (b.left_sum n).trans ((A.open_bound v (A.sum n) ∅ (size v)
      (size_bound b c n)).trans ?_)
    rw [A.clock.backward_eq,A.clock.empty,zero_mul,zero_add,ite_eq_left rfl,← size_mul,
      Clock.value_eq]
    exact le_of_eq (by ring)

theorem finite_bound (b : A.Ends v) (c : A.Coercive) (S : Finset (List (ι ⊕ β))) :
    (∑ l ∈ S, A.rules.score l (∅,A.base)) ≤ A.clock.value * (v ⬝ᵥ v) :=
  (A.rules.bound S _).trans (point_bound b c _)

end System

end Mott.Stream
