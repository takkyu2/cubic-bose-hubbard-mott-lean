module

public import Mott.FourPoint

/-! A positivity-preserving spectral projection by normalized powers. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

/-- Project any finite eigen-expansion at its lower spectral endpoint. Neither irreducibility
nor diagonalizability of the full operator on the auxiliary space is assumed. -/
theorem positive_projection {V ι : Type} [Fintype ι] [Nonempty ι]
    [AddCommGroup V] [Module ℝ V] [PartialOrder V] [IsOrderedAddMonoid V]
    [IsOrderedModule ℝ V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    [ClosedIciTopology V] (A : Module.End ℝ V) {D f : ℝ}
    (hA : ∀ v, 0 ≤ v → A v ≤ D • v)
    (v : ι → V) (d : ι → ℝ) (he : ∀ i, A (v i) = d i • v i)
    (hf : ∀ i, f ≤ d i) (hv : 0 ≤ ∑ i, v i) :
    0 ≤ ∑ i, if d i = f then v i else 0 := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ d univ_nonempty
  let K := max D (d j) + 1
  have hk : D ≤ K := by unfold K; linarith [le_max_left D (d j)]
  have hd (i) : d i < K := by
    unfold K
    linarith [le_max_right D (d j),hj i (mem_univ _)]
  have hpos : 0 < K-f := sub_pos.mpr ((hf j).trans_lt (hd j))
  let r (i) := (K-d i)/(K-f)
  let u (p : ℕ) := ∑ i, (r i)^p • v i
  have hu (p : ℕ) : 0 ≤ u p := by
    induction p with
    | zero => simpa [u] using hv
    | succ p ih =>
      have step : u (p+1) = (K-f)⁻¹ • (K • u p - A (u p)) := by
        simp only [u,smul_sum,map_sum,map_smul,he,← sum_sub_distrib,smul_smul,
          ← sub_smul]
        refine sum_congr rfl fun i _ => ?_
        rw [pow_succ]
        unfold r
        congr 1
        ring
      rw [step]
      exact smul_nonneg (inv_nonneg.mpr hpos.le)
        (sub_nonneg.mpr ((hA _ ih).trans (smul_le_smul_of_nonneg_right hk ih)))
  refine ge_of_tendsto' (f := u) (x := atTop) ?_ hu
  apply tendsto_finsetSum
  intro i _
  by_cases hi : d i = f
  · simp [r,hi,ne_of_gt hpos]; exact tendsto_const_nhds
  have hr : r i < 1 := (div_lt_one hpos).mpr (by linarith [(hf i).lt_of_ne (Ne.symm hi)])
  have hn : 0 ≤ r i := div_nonneg (sub_nonneg.mpr (hd i).le) hpos.le
  simpa [hi] using (tendsto_pow_atTop_nhds_zero_of_lt_one hn hr).smul
    (tendsto_const_nhds (x := v i))

section
variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
variable {A : SqR ι}

theorem shift_bound (ha : ∀ i j, i ≠ j → A i j ≤ 0) :
    ∃ D : ℝ, ∀ v, 0 ≤ v → A.mulVecLin v ≤ D • v := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => A i i) univ_nonempty
  refine ⟨A j j,fun v hv i => ?_⟩
  simp only [mulVecLin_apply,mulVec,dotProduct,Pi.smul_apply,smul_eq_mul]
  apply le_trans (b := ∑ k, if k = i then A j j * v i else 0)
  · refine sum_le_sum fun k _ => ?_
    by_cases he : k = i
    · subst k
      simpa using mul_le_mul_of_nonneg_right (hj i (mem_univ _)) (show 0 ≤ v i from hv i)
    rw [ite_eq_right he]
    exact mul_nonpos_of_nonpos_of_nonneg (ha i k (Ne.symm he)) (hv k)
  simp

/-- A projected strictly positive seed cannot vanish. Compare it with either sign of
a single nonzero lowest eigenmode. -/
theorem projection_ne {D : ℝ} (hA : ∀ v, 0 ≤ v → A.mulVecLin v ≤ D • v)
    (v : ι → ι → ℝ) (d : ι → ℝ) (he : ∀ i, A *ᵥ v i = d i • v i)
    (k : ι) (hk : ∀ i, d k ≤ d i) (hv : ∀ j, 0 < (∑ i, v i) j)
    (u : ι → ℝ) (hu : u ≠ 0) (hu' : A *ᵥ u = d k • u) :
    (∑ i, if d i = d k then v i else 0) ≠ 0 := by
  intro h
  have aux (w : ι → ℝ) (hw : A *ᵥ w = d k • w) : w ≤ 0 := by
    let x := ∑ i, v i
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => w i / x i) univ_nonempty
    let c := w j / x j
    let z := fun i => c • v i - if i = k then w else 0
    have he' (i) : A.mulVecLin (z i) = d i • z i := by
      simp only [z,mulVecLin_apply,mulVec_sub,mulVec_smul,he,smul_sub,smul_comm (d i) c]
      by_cases hi : i = k <;> simp [hi,hw]
    have hz : 0 ≤ ∑ i, z i := by
      simp only [z,sum_sub_distrib,← smul_sum,sum_ite_eq',mem_univ,ite_true]
      exact sub_nonneg.mpr fun i => (div_le_iff₀ (hv i)).mp (hj i (mem_univ _))
    have hp := positive_projection A.mulVecLin hA z d he' hk hz
    have eq (i) : (if d i = d k then z i else 0) =
        c • (if d i = d k then v i else 0) - if i = k then w else 0 := by
      by_cases hi : i = k
      · simp [z,hi]
      by_cases hd : d i = d k <;> simp [z,hi,hd]
    simp only [eq,sum_sub_distrib,← smul_sum,h,smul_zero,sum_ite_eq',mem_univ,
      ite_true,sub_nonneg] at hp
    exact hp
  exact hu (le_antisymm (aux u hu') (neg_nonpos.mp (aux (-u) (by rw [mulVec_neg,hu',smul_neg]))))

end

end Mott.Gas
