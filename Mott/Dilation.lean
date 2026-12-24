module

public import Mott.Geometric

/-! Exact homogeneity in all cut rates, including the missing last denominator. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Kernel

variable {ι κ η : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
  [Fintype ι] [Fintype κ] [Fintype η]

namespace Clock

variable (A : Clock ι) {z : ℝ}

def dilate (hz : 0 < z) : Clock ι where
  rate S := z * A.rate S
  edge := A.edge
  empty := by simp [A.empty]
  full := by simp [A.full]
  positive S hs hu := mul_pos hz (A.positive _ hs hu)
  nonneg := A.nonneg

theorem dilate_past (hz : 0 < z) (S : Finset ι) :
    (A.dilate hz).past S = (1/z)^(S.card - if S = univ then 1 else 0) * A.past S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    have hf : (A.dilate hz).incoming (A.dilate hz).past S =
        (1/z)^(S.card-1) * A.incoming A.past S := by
      rw [incoming,incoming,Finset.mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hu : S.erase i ≠ univ :=
        fun he => notMem_erase i S (he.symm ▸ mem_univ _)
      rw [ih _ (erase_ssubset hi),ite_eq_right hu,Nat.sub_zero,card_erase_of_mem hi]
      exact mul_left_comm _ _ _
    rw [past_step _ h,past_step A h,next,next,hf,price,price]
    by_cases hu : S = univ
    · simp [hu]
    simp only [ite_eq_right hu,Nat.sub_zero,dilate]
    nth_rw 2 [← Nat.sub_add_cancel (Finset.card_pos.mpr h)]
    rw [pow_succ]
    ring

theorem dilate_value (hz : 0 < z) :
    (A.dilate hz).value = (1/z)^(Fintype.card ι-1) * A.value := by
  simp [value,A.dilate_past hz]

theorem value_nn : 0 ≤ A.value := A.past_nn _

theorem ext_val {B : Clock ι} (hr : ∀ S, A.rate S = B.rate S)
    (he : ∀ S i, i ∉ S → A.edge S i = B.edge S i) : A.value = B.value :=
  le_antisymm (value_le (fun _ => (hr _).ge) (fun _ _ hi => (he _ _ hi).le))
    (value_le (fun _ => (hr _).le) (fun _ _ hi => (he _ _ hi).ge))

end Clock

namespace Pair

variable (t : Pair)

theorem mix_diag (x : ℝ) : t.mix x x = x := by rw [mix,← add_mul,t.sum,one_mul]

theorem mix_le {a b x : ℝ} (ha : a ≤ x) (hb : b ≤ x) : t.mix a b ≤ x :=
  (add_le_add (mul_le_mul_of_nonneg_left ha t.hp) (mul_le_mul_of_nonneg_left hb t.hq)).trans_eq
    (t.mix_diag _)

theorem inside {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ u : Pair, u.mix a b = x := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · obtain rfl : a = x := le_antisymm ha (hb.trans_eq h.symm)
    exact ⟨⟨1,0,zero_le_one,le_rfl,add_zero _⟩,by simp [mix]⟩
  have hp := sub_pos.mpr h
  refine ⟨⟨(b-x)/(b-a),(x-a)/(b-a),div_nonneg (sub_nonneg.mpr hb) hp.le,
    div_nonneg (sub_nonneg.mpr ha) hp.le,?_⟩,?_⟩
  · field_simp; ring
  change (b-x)/(b-a)*a+(x-a)/(b-a)*b=x
  field_simp
  ring

end Pair

end Mott.Kernel
