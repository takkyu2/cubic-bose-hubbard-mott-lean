module

public import Mott.HeatLift

/-! The sharp two-copy four-point inequality, including the normalization at sector boundaries. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

theorem matrix_comparison {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ}
    (h : ∀ i j, 0 ≤ A i j) {v w V W : ι → ℝ} (hv : ∀ i, |v i| ≤ V i)
    (hw : ∀ i, |w i| ≤ W i) : |v ⬝ᵥ A *ᵥ w| ≤ V ⬝ᵥ A *ᵥ W := by
  simp only [mulVec,dotProduct,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  rw [abs_mul,abs_mul,abs_of_nonneg (h i j)]
  exact mul_le_mul (hv i) (mul_le_mul_of_nonneg_left (hw j) (h i j))
    (mul_nonneg (h i j) (abs_nonneg _)) ((abs_nonneg _).trans (hv i))

theorem normFactor_step (hM : M = 2*n) :
    ((n:ℝ)+1) * normFactor M (n+1) = n * normFactor M n := by
  have hh := Nat.choose_succ_right_eq M n
  rw [show M-n=n by omega] at hh
  have he : (M.choose (n+1) : ℝ) * (n+1:ℝ) = M.choose n * (n:ℝ) := by exact_mod_cast hh
  rw [normFactor,normFactor]
  linear_combination 2 * Fintype.card (Mask M) * he

theorem normFactor_pos (hM : M = 2*n) : 0 < normFactor M n := by
  have hp : 0 < M.choose n := Nat.choose_pos (by omega)
  unfold normFactor
  positivity

def connected (g s : ℝ) (u v : Fock L n → ℝ) :=
  u ⬝ᵥ evolve L n g (E L n g) s *ᵥ v - (u ⬝ᵥ ψ L n g) * (ψ L n g ⬝ᵥ v)

variable {K : SqR (Part L M (-1))}

theorem same_identity (hk : K.IsHermitian) (hb : ∀ v, block L M (-1) g v = K *ᵥ v)
    (hM : M = 2*n) (s : ℝ) (u v : Fock L n → ℝ) :
    lift M u (ψ L n g) ⬝ᵥ (Real.exp ((E L n g + E L n g)*s) • thermal K s) *ᵥ
        lift M v (ψ L n g) = normFactor M n * connected g s u v := by
  have hψ : ψ L n g ⬝ᵥ evolve L n g (E L n g) s *ᵥ v = ψ L n g ⬝ᵥ v := by
    rw [dotProduct_mulVec,← mulVec_transpose,evolve_symm,evolve_ψ]
  rw [joint_shift hk hb s (E L n g) (E L n g) _ rfl,evolve_ψ,lift_same_dot hM,
    ψ_unit,mul_one,hψ,connected]

theorem scaled_comparison {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ}
    (h : ∀ i j, 0 ≤ A i j) {v w V W : ι → ℝ} {r R : ℝ} (hr : 0 ≤ r)
    (hv : ∀ i, r * |v i| ≤ R * V i) (hw : ∀ i, r * |w i| ≤ R * W i) :
    r^2 * |v ⬝ᵥ A *ᵥ w| ≤ R^2 * (V ⬝ᵥ A *ᵥ W) := by
  have he := matrix_comparison (v := r • v) (w := r • w) (V := R • V) (W := R • W)
    h (fun i => by simpa only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hr] using hv i)
      (fun i => by simpa only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hr] using hw i)
  simpa only [smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul,abs_mul,abs_of_nonneg hr,
    sq,mul_assoc] using he

/-- Two-copy connected four-point inequality (`P5`) for every canonical sector with at least one particle. -/
theorem P5 (n : ℕ) (hg : 0 < g) (μ : ℝ) {s : ℝ} (hs : 0 ≤ s) (x y u v : Site L) :
    |connected g s (hop (n+1) x y *ᵥ ψ L (n+1) g) (hop (n+1) u v *ᵥ ψ L (n+1) g)| ≤
      plus (n+1) g μ u s (ann (n+1) x) * minus n g μ v s (ann n y) := by
  let M := 2 * (n+1)
  have hM : M = 2*(n+1) := rfl
  obtain ⟨K,hk,hb⟩ := represent (block_symm L M (-1) g)
  have hz : AtZero (fun v => K *ᵥ v) := by
    intro f hf a ha
    change (K *ᵥ f) a ≤ 0
    rw [← hb]
    exact block_at_zero _ _ _ hg.le f hf a ha
  let e := E L (n+1) g
  have hh (i j : Part L M (-1)) : 0 ≤ (Real.exp ((e+e)*s) • thermal K s) i j :=
    mul_nonneg (Real.exp_pos _).le (thermal_nn hz hs i j)
  have h := scaled_comparison hh (Real.sqrt_nonneg _) (lift_bound x y hg hM) (lift_bound u v hg hM)
  rw [Real.sq_sqrt (by positivity),neg_sq,Real.sq_sqrt (by positivity),
    same_identity hk hb hM,abs_mul,abs_of_pos (normFactor_pos hM),
    joint_shift hk hb s (e+μ) (e-μ) _ (by ring),
    lift_cross_dot (show M = n+1+1+n by omega) (by omega),
    ← mul_assoc,← mul_assoc,normFactor_step hM,Nat.cast_add,Nat.cast_one] at h
  have hp : 0 < (n+1:ℝ) * normFactor M (n+1) :=
    mul_pos (by positivity) (normFactor_pos hM)
  exact (mul_le_mul_iff_right₀ hp).mp h

end Mott.Rep
