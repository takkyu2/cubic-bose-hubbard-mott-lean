module

public import Mott.Ground

/-! Finite irreducible real Hamiltonians with nonpositive off-diagonal entries. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {ι : Type} [DecidableEq ι]

variable [Fintype ι]

def Symmetric (A : (ι → ℝ) → ι → ℝ) : Prop := ∀ u v, u ⬝ᵥ A v = A u ⬝ᵥ v
def AtZero (A : (ι → ℝ) → ι → ℝ) : Prop := ∀ v, (∀ j, 0 ≤ v j) → ∀ i, v i = 0 → A v i ≤ 0
def Connects (A : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ (e : ℝ) v, (∀ j, 0 ≤ v j) → A v = e • v → ∀ i, v i = 0 → v = 0

theorem represent {A : (ι → ℝ) → ι → ℝ} (hs : Symmetric A) :
    ∃ M : Matrix ι ι ℝ, M.IsHermitian ∧ ∀ v, A v = M *ᵥ v := by
  let M : Matrix ι ι ℝ := fun i => A (Pi.single i 1)
  refine ⟨M,isHermitian_iff_isSymm.mpr ?_,fun v => funext fun i => ?_⟩
  · apply Matrix.ext
    intro i j
    have h := hs (Pi.single i 1) (Pi.single j 1)
    rw [single_dotProduct,one_mul,dotProduct_single_one] at h
    exact h
  · have h := hs (Pi.single i 1) v
    rw [single_dotProduct,one_mul] at h
    exact h

theorem min_eigen_abs [Nonempty ι] (M : Matrix ι ι ℝ) (h : M.IsHermitian)
    (hz : AtZero (fun v => M *ᵥ v)) :
    ∃ (e : ℝ) (v : ι → ℝ), v ≠ 0 ∧ (∀ j, 0 ≤ v j) ∧ M *ᵥ v = e • v := by
  let Q : Matrix ι ι ℝ := h.eigenvectorUnitary
  let d := h.eigenvalues
  have hr : Q * Qᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.eigenvectorUnitary.property.2
  have hs : M = Q * diagonal d * Qᵀ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.spectral_theorem
  obtain ⟨k,_,hk⟩ := exists_min_image univ d univ_nonempty
  let u : ι → ℝ := (h.eigenvectorBasis k).ofLp
  have hu : M *ᵥ u = d k • u := h.mulVec_eigenvectorBasis k
  let v := fun i => |u i|
  have hn : v ≠ 0 := by
    intro hv
    apply h.eigenvectorBasis.orthonormal.ne_zero k
    ext i
    exact abs_eq_zero.mp (congrFun hv i)
  have ha : v ⬝ᵥ M *ᵥ v ≤ u ⬝ᵥ M *ᵥ u := by
    simp only [mulVec,dotProduct,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    change |u i| * (M i j * |u j|) ≤ _
    rw [mul_left_comm,mul_left_comm (u i),← abs_mul]
    by_cases he : i = j
    · rw [he,abs_of_nonneg (mul_self_nonneg _)]
    have h1 := hz (Pi.single j 1) (by intro i; by_cases hi : i = j <;> simp [hi]) i
      (by simp [he])
    simp only [mulVec_single_one,col_apply] at h1
    exact mul_le_mul_of_nonpos_left (le_abs_self _) h1
  have hnorm : v ⬝ᵥ v = u ⬝ᵥ u := by simp [v,dotProduct,← sq]
  rw [hu,dotProduct_smul,smul_eq_mul,← hnorm] at ha
  have hd (p : ι → ℝ) :
      v ⬝ᵥ (Q * diagonal p * Qᵀ) *ᵥ v = ∑ i, p i * ((Qᵀ *ᵥ v) i)^2 := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,dotProduct]
    exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  have hp : ∑ i, ((Qᵀ *ᵥ v) i)^2 = v ⬝ᵥ v := by
    simpa only [one_mul,diagonal_one,mul_one,hr,one_mulVec] using (hd (fun _ => 1)).symm
  have hnn (i : ι) (_ : i ∈ univ) := mul_nonneg (sub_nonneg.mpr (hk i (mem_univ _)))
    (sq_nonneg ((Qᵀ *ᵥ v) i))
  have hh : ∑ i, (d i - d k) * ((Qᵀ *ᵥ v) i)^2 = 0 := by
    refine le_antisymm ?_ (sum_nonneg hnn)
    rw [hs,hd,← hp,mul_sum] at ha
    simp only [sub_mul,sum_sub_distrib]
    exact sub_nonpos.mpr ha
  have he := (sum_eq_zero_iff_of_nonneg hnn).mp hh
  have hf : diagonal d *ᵥ Qᵀ *ᵥ v = d k • (Qᵀ *ᵥ v) := by
    funext i
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
    rcases mul_eq_zero.mp (he i (mem_univ _)) with h1|h1
    · rw [sub_eq_zero.mp h1]
    · rw [sq_eq_zero_iff.mp h1,mul_zero,mul_zero]
  refine ⟨d k,v,hn,fun _ => abs_nonneg _,?_⟩
  rw [hs,← mulVec_mulVec,← mulVec_mulVec,hf,mulVec_smul,mulVec_mulVec,hr,one_mulVec]

/-- Comparison at a zero of the difference with the positive eigenfunction.
No normalization of either eigenvector is needed. -/
theorem pf [Nonempty ι] {A : (ι → ℝ) → ι → ℝ} (hs : Symmetric A)
    (hz : AtZero A) (hc : Connects A) :
    ∃ (e : ℝ) (v : ι → ℝ), (∀ j, 0 < v j) ∧ A v = e • v ∧
    ∀ (a : ℝ) u, u ≠ 0 → A u = a • u → e ≤ a ∧ (a = e → ∃ c : ℝ, u = c • v) := by
  obtain ⟨M,hM,hA⟩ := represent hs
  obtain ⟨e,v,hv,hn,he⟩ := min_eigen_abs M hM (by simpa only [← hA] using hz)
  rw [← hA] at he
  have hpos (j : ι) : 0 < v j :=
    (hn j).lt_of_ne fun h => hv (hc e v hn he j h.symm)
  refine ⟨e,v,hpos,he,fun a u hu hau => ?_⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  change u j ≠ 0 at hj
  let b : ℝ := if 0 < u j then 1 else -1
  have hb : b ≠ 0 := by unfold b; split <;> norm_num
  have hbj : 0 < b * u j := by unfold b; split <;> simp only [one_mul,neg_one_mul] <;> grind
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => b*u i/v i) univ_nonempty
  let c := b*u i/v i
  have hp : 0 < c := (div_pos hbj (hpos _)).trans_le (hi j (mem_univ _))
  let D := c • v - b • u
  have hnD (k : ι) : 0 ≤ D k := sub_nonneg.mpr ((div_le_iff₀ (hpos k)).mp (hi k (mem_univ _)))
  have heq : c * v i = b * u i := div_mul_cancel₀ _ (hpos i).ne'
  have hiD : D i = 0 := sub_eq_zero.mpr heq
  have heD : A D = c • (e • v) - b • (a • u) := by
    rw [hA,mulVec_sub,mulVec_smul,mulVec_smul,← hA,← hA,he,hau]
  have hle := hz _ hnD _ hiD
  rw [heD,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply] at hle
  simp only [smul_eq_mul] at hle
  refine ⟨(mul_le_mul_iff_left₀ (mul_pos hp (hpos i))).mp ?_,fun he' => ?_⟩
  · linear_combination hle - a * heq
  · subst a
    have h0 := hc e D hnD (by rw [heD,smul_comm c,smul_comm b,← smul_sub]) i hiD
    refine ⟨b⁻¹*c,?_⟩
    rw [mul_smul,sub_eq_zero.mp h0,inv_smul_smul₀ hb]

end Mott.Rep
