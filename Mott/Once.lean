module

public import Mott.Flux

/-! Pay an extra multiplier at exactly one labeled event. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Kernel

variable {ι κ η : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
  [Fintype ι] [Fintype κ] [Fintype η]

namespace Clock

variable {A B : Clock ι} {p : ι}

theorem omit_step (hr : ∀ S, B.rate S ≤ A.rate S)
    (he : ∀ S i, i ≠ p → i ∉ S → A.edge S i ≤ B.edge S i)
    (S : Finset ι) (hp : p ∉ S) : A.past S ≤ B.past S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    rw [A.past_step h,B.past_step h,next,next,incoming,incoming]
    refine div_le_div₀ (sum_nonneg fun i _ => mul_nonneg (B.nonneg _ _) (B.past_nn _))
      ?_ (B.price_pos h) ?_
    · apply sum_le_sum
      intro i hi
      exact mul_le_mul (he _ _ (by rintro rfl; contradiction) (notMem_erase _ _))
        (ih _ (erase_ssubset hi) (mt mem_of_mem_erase hp)) (A.past_nn _) (B.nonneg _ _)
    simp only [price]; split
    · exact le_rfl
    exact hr _

theorem pay_once {c : ℝ} (hc : 0 ≤ c)
    (hr : ∀ S, B.rate S ≤ A.rate S)
    (he : ∀ S i, i ≠ p → i ∉ S → A.edge S i ≤ B.edge S i)
    (ht : ∀ S, p ∉ S → A.edge S p ≤ c * B.edge S p) :
    A.value ≤ c * B.value := by
  have : Nonempty ι := ⟨p⟩
  rw [A.root p,B.root p,mul_sum]
  refine sum_le_sum fun S _ => ?_
  by_cases hp : p ∈ S
  · simp [crossing,hp]
  have h1 := omit_step hr he S hp
  have h2 : A.future (insert p S) ≤ B.future (insert p S) :=
    omit_step (A := A.reverse) (B := B.reverse) (p := p) (fun _ => hr _)
      (fun _ _ hi _ => he _ _ hi (by simp)) _ (by simp)
  simp only [crossing,ite_eq_right hp]
  refine le_trans (mul_le_mul (mul_le_mul h1 (ht S hp) (A.nonneg _ _) (B.past_nn _))
    h2 (A.future_nn _) (mul_nonneg (B.past_nn _) (mul_nonneg hc (B.nonneg _ _)))) ?_
  exact le_of_eq (by ring)

end Clock

end Mott.Kernel
