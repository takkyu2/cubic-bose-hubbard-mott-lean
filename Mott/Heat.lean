module

public import Mott.Plateau

/-! Imaginary-time estimates; the unshifted heat-kernel identities and positivity lemmas are adapted from BH/TwoTime.lean in cubic-bose-hubbard-bec-lean. See NOTICE. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

variable {α γ κ : Type}

def MatrixDeriv (A : ℝ → Matrix α γ ℝ) (A' : Matrix α γ ℝ) (s : ℝ) : Prop :=
  ∀ i k, HasDerivAt (fun t => A t i k) (A' i k) s

theorem MatrixDeriv.left [Fintype α] {A : ℝ → Matrix α γ ℝ} {A' : Matrix α γ ℝ} {s : ℝ}
    (h : MatrixDeriv A A' s) (M : Matrix κ α ℝ) :
    MatrixDeriv (fun t => M * A t) (M * A') s := by
  intro i k
  exact HasDerivAt.fun_sum fun j _ => (h j k).const_mul _

theorem MatrixDeriv.right [Fintype γ] {A : ℝ → Matrix α γ ℝ} {A' : Matrix α γ ℝ} {s : ℝ}
    (h : MatrixDeriv A A' s) (M : Matrix γ κ ℝ) :
    MatrixDeriv (fun t => A t * M) (A' * M) s := by
  intro i k
  exact HasDerivAt.fun_sum fun j _ => (h i j).mul_const _

def weight (e s : ℝ) : ℝ := Real.exp (-s * e)

theorem weight_pos (e s : ℝ) : 0 < weight e s := Real.exp_pos _

theorem weight_add (e s t : ℝ) : weight e (s+t) = weight e s * weight e t := by
  unfold weight
  rw [← Real.exp_add, show -(s+t)*e = -s*e + -t*e by ring]

theorem weight_deriv (e s : ℝ) : HasDerivAt (weight e) (-(e * weight e s)) s := by
  convert ((hasDerivAt_id' s).neg.mul_const e).exp using 1
  · rfl
  simp [weight, mul_comm]

def frame (g : ℝ) (A : Op L N) : Op L N := modes L N g * A * (modes L N g)ᵀ

theorem frame_mul (g : ℝ) (A C : Op L N) :
    frame g A * frame g C = frame g (A * C) := by
  unfold frame
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (modes L N g)ᵀ, modes_left, one_mul]

theorem frame_rotate (g : ℝ) (A : Op L N) : frame g (rotate g A) = A := by
  simp only [frame, rotate, ← Matrix.mul_assoc, modes_right, one_mul]
  rw [Matrix.mul_assoc, modes_right, mul_one]

def heat (L N : ℕ) (g s : ℝ) : Op L N :=
  frame g (diagonal fun i => weight (energies L N g i) s)

theorem heat_zero (L N : ℕ) (g : ℝ) : heat L N g 0 = 1 := by
  simp [heat, frame, weight, diagonal_one, modes_right]

theorem heat_symm (L N : ℕ) (g s : ℝ) : (heat L N g s)ᵀ = heat L N g s := by
  simp only [heat, frame, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

theorem heat_add (L N : ℕ) (g s t : ℝ) :
    heat L N g (s+t) = heat L N g s * heat L N g t := by
  simp only [heat, frame_mul, diagonal_mul_diagonal, weight_add]

theorem heat_deriv (L N : ℕ) (g s : ℝ) :
    MatrixDeriv (heat L N g) (-(H L N g * heat L N g s)) s := by
  let E := energies L N g
  let D := fun s => diagonal (fun i => weight (E i) s)
  have hd : MatrixDeriv D (-(diagonal E * D s)) s := by
    intro i k
    by_cases e : i = k
    · subst k
      simpa only [D, Matrix.neg_apply, diagonal_mul, diagonal_apply_eq] using weight_deriv (E i) s
    · simpa only [D, Matrix.neg_apply, diagonal_mul, diagonal_apply_ne _ e, mul_zero, neg_zero]
        using (hasDerivAt_const s (0:ℝ))
  have h := (hd.left (modes L N g)).right (modes L N g)ᵀ
  rw [show H L N g = frame g (diagonal E) from spectral L N g, heat, frame_mul]
  simp only [mul_neg, neg_mul] at h
  exact h


section
open NormedSpace
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev SqR (ι : Type) := Matrix ι ι ℝ

/-- Imaginary time with a general self-adjoint potential. -/
def thermal (A : SqR ι) (β : ℝ) := exp ((-β) • A)


theorem positive_exp {M : SqR ι} (h : ∀ i k, 0 ≤ M i k) (i k : ι) :
    0 ≤ exp M i k := by
  have hpow (n : ℕ) : ∀ x y, 0 ≤ (M^n) x y := by
    induction n with
    | zero =>
      intro x y
      rw [pow_zero,Matrix.one_apply]
      split <;> simp
    | succ n ih =>
      intro x y
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun z _ => mul_nonneg (ih x z) (h z y)
  have hs := (exp_series_hasSum_exp' (𝕂 := ℝ) M).mapL
    (entryLinearMap ℝ ℝ i k).toContinuousLinearMap
  apply hs.nonneg
  intro n
  change 0 ≤ ((n.factorial : ℝ)⁻¹ • M^n) i k
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (hpow n i k)

theorem scalar_exp (a : ℝ) :
    exp (a • (1 : SqR ι)) = Real.exp a • (1 : SqR ι) := by
  rw [smul_one_eq_diagonal, Matrix.exp_diagonal, smul_one_eq_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

theorem scalar_shift (M : SqR ι) (a : ℝ) :
    exp (M + a • (1 : SqR ι)) = Real.exp a • exp M := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right M).smul_right a), scalar_exp,
    Matrix.mul_smul, mul_one]

theorem thermal_nonneg [Nonempty ι] {A : SqR ι} (h : ∀ i k, i ≠ k → A i k ≤ 0)
    {β : ℝ} (hβ : 0 ≤ β) (i k : ι) : 0 ≤ thermal A β i k := by
  obtain ⟨x,hx⟩ := minimum_exists fun i => -β * A i i
  let a := -(-β * A x x)
  have hn (v w : ι) : 0 ≤ ((-β) • A + a • (1 : SqR ι)) v w := by
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,Matrix.one_apply]
    by_cases hv : v = w
    · rw [ite_eq_left hv,← hv,mul_one]
      unfold a
      linarith only [hx v]
    rw [ite_eq_right hv,mul_zero,add_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (h v w hv)
  have hh := positive_exp hn i k
  rw [scalar_shift,Matrix.smul_apply, smul_eq_mul] at hh
  exact nonneg_of_mul_nonneg_right hh (Real.exp_pos a)


end

theorem H_off (g : ℝ) (m n : Fock L N) (hm : m ≠ n) : H L N g m n ≤ 0 := by
  rw [H,Matrix.sub_apply,diagonal_apply_ne _ hm,sub_nonpos,Matrix.sum_apply]
  exact sum_nonneg fun j _ => add_nonneg (forward_nonneg j _ _) (forward_nonneg j _ _)

theorem heat_nn (g : ℝ) {s : ℝ} (hs : 0 ≤ s) (m n : Fock L N) :
    0 ≤ heat L N g s m n := by
  have hh := thermal_nonneg (H_off g) hs m n
  rw [thermal,spectral,exp_spectral _ (modes_left _ _ _)] at hh
  exact hh

/-- Time evolution shifted by a real energy a. -/
def evolve (L N : ℕ) (g a s : ℝ) := Real.exp (a*s) • heat L N g s

theorem evolve_nn (g a : ℝ) {s : ℝ} (hs : 0 ≤ s) (m n : Fock L N) :
    0 ≤ evolve L N g a s m n := by
  rw [evolve,Matrix.smul_apply,smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le (heat_nn _ hs _ _)

theorem evolve_zero (L N : ℕ) (g a : ℝ) : evolve L N g a 0 = 1 := by
  simp [evolve,heat_zero]

theorem evolve_symm (L N : ℕ) (g a s : ℝ) : (evolve L N g a s)ᵀ = evolve L N g a s := by
  rw [evolve,transpose_smul,heat_symm]

theorem evolve_spectral (L N : ℕ) (g a s : ℝ) : evolve L N g a s =
    frame g (diagonal fun i => Real.exp ((a - energies L N g i)*s)) := by
  rw [evolve,heat,frame,frame,← Matrix.smul_mul,← Matrix.mul_smul,← diagonal_smul]
  congr 3
  funext i
  rw [Pi.smul_apply,smul_eq_mul,weight,← Real.exp_add]
  ring_nf

theorem evolve_deriv (L N : ℕ) (g a s : ℝ) :
    MatrixDeriv (evolve L N g a) (a • evolve L N g a s - H L N g * evolve L N g a s) s := by
  intro i k
  have hd := (((hasDerivAt_id' s).const_mul a).exp).mul (heat_deriv L N g s i k)
  simp only [evolve,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.mul_smul,
    Matrix.neg_apply] at *
  convert hd using 1
  ring

theorem flow_eq (g a s : ℝ) (v w : Fock L N → ℝ) :
    v ⬝ᵥ evolve L N g a s *ᵥ w =
      ∑ i, Real.exp ((a - energies L N g i)*s) *
        (((modes L N g)ᵀ *ᵥ v) i * ((modes L N g)ᵀ *ᵥ w) i) := by
  rw [evolve_spectral,frame,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose,dotProduct]
  exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

theorem flow_bound {g a b s : ℝ} (hs : 0 ≤ s) (h : a+b ≤ E L N g)
    (v w : Fock L N → ℝ) :
    |v ⬝ᵥ evolve L N g a s *ᵥ w| ≤ Real.exp ((-b)*s)*((v ⬝ᵥ v + w ⬝ᵥ w)/2) := by
  rw [flow_eq,← parseval g v,← parseval g w,← sum_add_distrib,sum_div,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul _ _ (abs_nonneg _) (Real.exp_pos _).le
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [h,E_le L N g i]) hs)
  apply abs_le.mpr
  constructor
  · nlinarith only [sq_nonneg (((modes L N g)ᵀ *ᵥ v) i + ((modes L N g)ᵀ *ᵥ w) i)]
  · nlinarith only [sq_nonneg (((modes L N g)ᵀ *ᵥ v) i - ((modes L N g)ᵀ *ᵥ w) i)]

theorem dot_deriv (g a s : ℝ) (v w : Fock L N → ℝ) :
    HasDerivAt (fun t => v ⬝ᵥ evolve L N g a t *ᵥ w)
      (a*(v ⬝ᵥ evolve L N g a s *ᵥ w) - (H L N g *ᵥ v) ⬝ᵥ evolve L N g a s *ᵥ w) s := by
  have h : HasDerivAt (fun t => v ⬝ᵥ evolve L N g a t *ᵥ w)
      (v ⬝ᵥ (a • evolve L N g a s - H L N g * evolve L N g a s) *ᵥ w) s :=
    HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun k _ =>
      (evolve_deriv L N g a s i k).mul_const (w k)).const_mul (v i)
  rw [sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul,
    ← mulVec_mulVec,dotProduct_mulVec _ (H L N g),← mulVec_transpose,H_symm] at h
  exact h

end Mott
