module

public import Mott.Extra

/-! A time-integrated directed endpoint, bounded before the previous jump. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Kernel

variable {ι κ η : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
  [Fintype ι] [Fintype κ] [Fintype η]

/-- For a cut before p, the excess holding rate pays the integrated q transition.
The jump into q is charged to the interval immediately following q. -/
structure Tail (A : Clock κ) (B : Clock ι) (E : Extra ι κ) (p : κ) (R : ℝ) : Prop where
  pos : 0 < R
  step : ∀ S i, i ≠ p → E.f i ∉ S → B.edge S (E.f i) ≤ A.edge (pull E.f S) i
  rate : ∀ S, E.f p ∉ S →
    A.rate (pull E.f S) + (if E.q ∈ S then R * B.edge (S.erase E.q) E.q else 0) ≤ B.rate S

namespace Tail

variable {A : Clock κ} {B : Clock ι} {E : Extra ι κ} {p : κ} {R : ℝ}

def weight (E : Extra ι κ) (R : ℝ) (S : Finset ι) := if E.q ∈ S then 1/R else 1

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem weight_nn (h : 0 < R) (S : Finset ι) : 0 ≤ weight E R S := by
  unfold weight; split <;> positivity

theorem past (h : Tail A B E p R) (S : Finset ι) (hp : E.f p ∉ S) :
    B.past S ≤ A.past (pull E.f S) * weight E R S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0|hs
    · simp [h0,weight]
    have hu : S ≠ univ := fun he => hp (he.symm ▸ mem_univ _)
    have hu' : pull E.f S ≠ univ := fun he => hp ((mem_pull _ _ _).mp (he.symm ▸ mem_univ p))
    have : Nonempty κ := ⟨p⟩
    have : Nonempty ι := ⟨E.q⟩
    have hw := weight_nn (E := E) h.pos S
    apply le_of_mul_le_mul_left _ (B.positive S hs hu)
    rw [← show B.price S = B.rate S by rw [Clock.price,ite_eq_right hu],← B.forward hs,
      Clock.price,ite_eq_right hu,Clock.incoming,E.split]
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.rate S hp) (mul_nonneg (A.past_nn _) hw))
    rw [add_mul]
    apply add_le_add
    · rw [← mul_assoc,← show A.incoming A.past (pull E.f S) =
        A.rate (pull E.f S) * A.past (pull E.f S) by simp [A.forward_eq,hu'],
        Clock.incoming,sum_mul]
      refine sum_le_sum fun i hi => ?_
      have hi := (mem_pull _ _ _).mp hi
      have hip : i ≠ p := by rintro rfl; contradiction
      have he := h.step (S.erase (E.f i)) i hip (notMem_erase _ _)
      have hk := ih _ (erase_ssubset hi) (mt mem_of_mem_erase hp)
      have hw' : weight E R (S.erase (E.f i)) = weight E R S := by
        simp [weight,(E.other i).symm]
      rw [pull_erase] at he
      rw [pull_erase,hw'] at hk
      rw [mul_assoc]
      exact mul_le_mul he hk (B.past_nn _) (A.nonneg _ _)
    by_cases hq : E.q ∈ S
    · have hk := ih _ (erase_ssubset hq) (mt mem_of_mem_erase hp)
      rw [pull_erase_other E.f _ E.other] at hk
      simp only [weight,notMem_erase,ite_false,mul_one] at hk
      rw [ite_eq_left hq,ite_eq_left hq,weight,ite_eq_left hq]
      apply le_trans (mul_le_mul_of_nonneg_left hk (B.nonneg _ _))
      have hr := h.pos
      exact le_of_eq (by field_simp)
    simp [hq]

end Tail

end Mott.Kernel
