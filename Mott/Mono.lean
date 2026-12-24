module

public import Mott.Schedule

/-! Comparison of event sums with different holding and jump weights. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Kernel

variable {ι κ η : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
  [Fintype ι] [Fintype κ] [Fintype η]

namespace Clock

variable {A B : Clock ι}

theorem past_le (hr : ∀ S, B.rate S ≤ A.rate S)
    (he : ∀ S i, i ∉ S → A.edge S i ≤ B.edge S i)
    (S : Finset ι) : A.past S ≤ B.past S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    rw [A.past_step h,B.past_step h,next,next,incoming,incoming]
    refine div_le_div₀ (sum_nonneg fun i _ => mul_nonneg (B.nonneg _ _) (B.past_nn _)) ?_ (B.price_pos h) ?_
    · apply sum_le_sum
      intro i hi
      exact mul_le_mul (he _ _ (notMem_erase _ _)) (ih _ (erase_ssubset hi))
        (A.past_nn _) (B.nonneg _ _)
    · simp only [price]; split
      · exact le_rfl
      exact hr _

theorem value_le (hr : ∀ S, B.rate S ≤ A.rate S)
    (he : ∀ S i, i ∉ S → A.edge S i ≤ B.edge S i) : A.value ≤ B.value :=
  past_le hr he _

end Clock

end Mott.Kernel
