module

public import Mott.Schedule
public import Mott.Color

/-! The same finite sum evaluated at any selected event, with its past and future separated. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Kernel

variable {ι κ η : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
  [Fintype ι] [Fintype κ] [Fintype η]

theorem double_count (f : Finset ι → ι → ℝ) :
    (∑ S : Finset ι, ∑ i ∈ S, f (S.erase i) i) = ∑ S : Finset ι, ∑ i ∈ Sᶜ, f S i := by
  have h (S : Finset ι) (g : ι → ℝ) :
      ∑ i ∈ S, g i = ∑ i, if i ∈ S then g i else 0 := by
    rw [← sum_filter]
    simp
  conv_lhs => arg 2; ext S; rw [h]
  conv_rhs => arg 2; ext S; rw [h]
  rw [sum_comm,sum_comm (s := (univ : Finset (Finset ι)))]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Rep.toggle i)]
  refine sum_congr rfl fun S _ => ?_
  change (if i ∈ Rep.flip i S then f ((Rep.flip i S).erase i) i else 0) = _
  by_cases hi : i ∈ S <;> simp [Rep.flip,hi]

namespace Clock
variable (C : Clock ι)

theorem balance (u v : Finset ι → ℝ) :
    (∑ S, C.incoming u S * v S) = ∑ S, u S * C.outgoing v S := by
  rw [show (∑ S, u S * C.outgoing v S) = ∑ S, ∑ i ∈ Sᶜ, C.edge S i * u S * v (insert i S) by
    refine sum_congr rfl fun S _ => ?_
    rw [outgoing,mul_sum]
    exact sum_congr rfl fun i _ => by ring]
  rw [← double_count (fun S i => C.edge S i * u S * v (insert i S))]
  refine sum_congr rfl fun S _ => ?_
  rw [incoming,sum_mul]
  exact sum_congr rfl fun i hi => by rw [insert_erase hi]

variable [Nonempty ι]

theorem forward_eq (S : Finset ι) :
    C.incoming C.past S = C.rate S * C.past S + (if S = univ then C.value else 0) := by
  by_cases ht : S = univ
  · subst S; simp [C.forward univ_nonempty,C.full,price,value]
  rcases S.eq_empty_or_nonempty with he|hs
  · subst S; simp [incoming,C.empty,ht]
  rw [C.forward hs,price,ite_eq_right ht,ite_eq_right ht,add_zero]

theorem backward_eq (S : Finset ι) :
    C.outgoing C.future S = C.rate S * C.future S + (if S = ∅ then C.future ∅ else 0) := by
  by_cases ht : S = univ
  · subst S; simp [outgoing,C.full,univ_nonempty.ne_empty]
  rw [C.backward ht,price]
  by_cases hs : S = ∅
  · subst S; simp [C.empty]
  simp [hs,reverse]

theorem value_eq : C.value = C.future ∅ := by
  have h := C.balance C.past C.future
  simp only [forward_eq,backward_eq,add_mul,mul_add,sum_add_distrib,ite_mul,mul_ite,mul_zero,
    zero_mul,sum_ite_eq',mem_univ,ite_true,past_empty,future_full,mul_one,one_mul] at h
  simp only [mul_left_comm (C.past _),mul_assoc] at h
  exact add_left_cancel h

def crossing (p : ι) (S : Finset ι) :=
  if p ∈ S then 0 else C.past S * C.edge S p * C.future (insert p S)

theorem root (p : ι) : C.value = ∑ S, C.crossing p S := by
  let v := fun S : Finset ι => if p ∈ S then C.future S else 0
  let q := fun S => C.rate S * C.past S * v S
  have hf (S : Finset ι) :
      C.incoming C.past S * v S = q S + if S = univ then C.value else 0 := by
    rw [forward_eq,add_mul]
    by_cases he : S = univ
    · subst S; simp [v,q]
    simp [he,q]
  have hb (S : Finset ι) : C.past S * C.outgoing v S = q S + C.crossing p S := by
    by_cases hs : p ∈ S
    · have he : C.outgoing v S = C.outgoing C.future S :=
        sum_congr rfl fun i _ => by simp [v,hs]
      have hn := (show S.Nonempty from ⟨p,hs⟩).ne_empty
      rw [he,backward_eq]
      simp [crossing,v,q,hs,hn]; ring
    have he : C.outgoing v S = C.edge S p * C.future (insert p S) := by
      rw [outgoing,sum_eq_single_of_mem p (mem_compl.mpr hs)]
      · simp [v]
      intro i _ hi
      simp [v,Ne.symm hi,hs]
    rw [he]
    simp [crossing,q,v,hs,mul_assoc]
  have h := C.balance C.past v
  simp only [hf,hb,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at h
  exact add_left_cancel h

end Clock

end Mott.Kernel
