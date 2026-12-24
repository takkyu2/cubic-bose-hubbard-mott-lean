module

public import Mott.Action

/-! The rotated-positive minimizer for every particle number, without a connectivity hypothesis. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : SqR ι}

theorem spectral_min (h : A.IsHermitian) {e : ℝ} (he : ∀ i, e ≤ h.eigenvalues i)
    (w : ι → ℝ) : e * (w ⬝ᵥ w) ≤ w ⬝ᵥ A *ᵥ w := by
  let Q : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hr : Q * Qᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.eigenvectorUnitary.property.2
  have hs : A = Q * diagonal h.eigenvalues * Qᵀ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.spectral_theorem
  have hd (p : ι → ℝ) :
      w ⬝ᵥ (Q * diagonal p * Qᵀ) *ᵥ w = ∑ i, p i * ((Qᵀ *ᵥ w) i)^2 := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,dotProduct]
    exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  have hp : ∑ i, ((Qᵀ *ᵥ w) i)^2 = w ⬝ᵥ w := by
    simpa only [one_mul,diagonal_one,mul_one,hr,one_mulVec] using (hd (fun _ => 1)).symm
  conv_rhs => rw [hs,hd]
  rw [← hp,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i) (sq_nonneg _)

theorem modes_expand (h : A.IsHermitian) (x : ι → ℝ) (k : ι) :
    ∃ v : ι → ι → ℝ, (∑ i, v i) = x ∧ (∀ i, A *ᵥ v i = h.eigenvalues i • v i) ∧
      ∃ u : ι → ℝ, u ≠ 0 ∧ A *ᵥ u = h.eigenvalues k • u := by
  let Q : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hr : Q * Qᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.eigenvectorUnitary.property.2
  have hq (i : ι) : A *ᵥ Q.col i = h.eigenvalues i • Q.col i := by
    have he : Q.col i = (h.eigenvectorBasis i).ofLp := by
      funext j
      exact h.eigenvectorUnitary_apply j i
    rw [he]; exact h.mulVec_eigenvectorBasis i
  refine ⟨fun i => (Qᵀ *ᵥ x) i • Q.col i,?_,?_,Q.col k,?_,hq k⟩
  · have he : Q *ᵥ Qᵀ *ᵥ x = x := by rw [mulVec_mulVec,hr,one_mulVec]
    refine Eq.trans ?_ he
    funext j
    simp [Finset.sum_apply,mulVec,dotProduct,mul_comm]
  · intro i
    rw [mulVec_smul,hq,smul_comm]
  · intro he
    apply h.eigenvectorBasis.orthonormal.ne_zero k
    ext j
    exact (h.eigenvectorUnitary_apply j k).symm.trans (congrFun he j)

end

/-- Any symmetric repulsive gas, including isolated modes and degenerate minima. -/
theorem canonical {T : Rates L} (ht : ∀ x y, x ≠ y → 0 ≤ T x y)
    (hs : ∀ x y, T x y = T y x) (N : ℕ) :
    ∃ e : ℝ, ∃ v : Fock L N → ℝ, (∀ w, e * (w ⬝ᵥ w) ≤ w ⬝ᵥ canon T N *ᵥ w) ∧
      canon T N *ᵥ v = e • v ∧ v ⬝ᵥ v = 1 ∧ 0 ≤ v ∧ Cone v := by
  let h := canon_symm hs N
  let d := h.eigenvalues
  obtain ⟨k,hk⟩ := minimum_exists d
  obtain ⟨v,hv,he,u,hu,hu'⟩ := modes_expand h (ψ L N 1) k
  have hp : ∀ j, 0 < (∑ i, v i) j := by rw [hv]; exact ψ_pos 1
  have hc : Cone (∑ i, v i) := by rw [hv]; exact base_nn _ _ _ zero_lt_one rfl
  obtain ⟨D,hD⟩ := shift_bound (canon_off (N := N) ht)
  let w := ∑ i, if d i = d k then v i else 0
  have hn : w ≠ 0 := projection_ne hD v d he k hk hp u hu hu'
  have hw : 0 ≤ w := positive_projection _ hD v d he hk (fun i => (hp i).le)
  have hr : 0 ≤ rotatePair (2*N) w w := projected_cone ht v d he hk hc
  have ha : canon T N *ᵥ w = d k • w := by
    unfold w
    rw [mulVec_sum,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : d i = d k
    · rw [ite_eq_left hi,he,show h.eigenvalues i = d k from hi]
    rw [ite_eq_right hi,mulVec_zero,smul_zero]
  have hpos : 0 < w ⬝ᵥ w := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
  let c := (Real.sqrt (w ⬝ᵥ w))⁻¹
  have hcn : 0 ≤ c := by unfold c; positivity
  refine ⟨d k,c • w,spectral_min h hk,?_,?_,smul_nonneg hcn hw,?_⟩
  · rw [mulVec_smul,ha,smul_comm]
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
    unfold c
    rw [inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
  change 0 ≤ rotatePair (2*N) (c • w) (c • w)
  rw [map_smul,map_smul,LinearMap.smul_apply]
  exact smul_nonneg hcn (smul_nonneg hcn hr)

end Mott.Gas
