module

public import BH.Equilibrium

/-!
# Heat columns, variational inequalities and the two-time action
-/

@[expose] public section
noncomputable section

/-!
## The symmetric heat kernel and its strict positivity by the maximum principle
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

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

abbrev Kernel (L N : ℕ) := Matrix (Labels L N) (Fock L N) ℝ

def liftOp (A : Op L N) : Kernel L N := B L N * A

def heatK (L N : ℕ) (g s : ℝ) : Kernel L N := liftOp (heat L N g s)

theorem lift_col (A : Op L N) (X : Fock L N) :
    (liftOp A).col X = B L N *ᵥ A.col X := rfl

theorem heatK_apply (g s : ℝ) (Y : Labels L N) (X : Fock L N) :
    heatK L N g s Y X = heat L N g s (pack Y) X / Real.sqrt (copies (pack Y)) :=
  B_mulVec ((heat L N g s).col X) Y

def jump (Y : Labels L N) (j : Axis) (f : Labels L N → ℝ) : ℝ :=
  ∑ i, (f (Y + delta i j) + f (Y - delta i j))

def drift (Y : Labels L N) (j : Axis) (f : Labels L N → ℝ) : ℝ :=
  ∑ i, (f (Y - delta i j) - f (Y + delta i j))

def gen (g : ℝ) (Y : Labels L N) (f : Labels L N → ℝ) : ℝ :=
  (∑ j, jump Y j f) - g * pairs (pack Y) * f Y

theorem jump_col (A : Op L N) (j : Axis) (Y : Labels L N) (X : Fock L N) :
    liftOp (dia L N j * A) Y X = jump Y j ((liftOp A).col X) :=
  B_dia (A.col X) Y j

theorem drift_col (A : Op L N) (j : Axis) (Y : Labels L N) (X : Fock L N) :
    liftOp (skew L N j * A) Y X = drift Y j ((liftOp A).col X) :=
  B_skew (A.col X) Y j

theorem gen_col (g : ℝ) (A : Op L N) (Y : Labels L N) (X : Fock L N) :
    -liftOp (H L N g * A) Y X = gen g Y ((liftOp A).col X) := by
  rw [gen, neg_eq_iff_eq_neg, neg_sub]
  exact B_H g (A.col X) Y

theorem heatK_deriv (g s : ℝ) (Y : Labels L N) (X : Fock L N) :
    HasDerivAt (fun t => heatK L N g t Y X) (gen g Y ((heatK L N g s).col X)) s := by
  rw [heatK, ← gen_col]
  have h := (heat_deriv L N g s).left (B L N) Y X
  rw [Matrix.mul_neg, Matrix.neg_apply] at h
  exact h

theorem system_min {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hc : ∀ i, Continuous (f i)) :
    ∃ i t, t ∈ Set.Icc (0:ℝ) s ∧ ∀ j r, r ∈ Set.Icc (0:ℝ) s → f i t ≤ f j r := by
  choose t ht hm using fun i =>
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hs) (hc i).continuousOn
  obtain ⟨i,-,hi⟩ := exists_min_image univ (fun i => f i (t i)) univ_nonempty
  exact ⟨i, t i, ht i, fun j _ h => (hi j (mem_univ j)).trans (hm j h)⟩

theorem min_left {f : ℝ → ℝ} {t d : ℝ} (ht : 0 < t) (hm : ∀ r ∈ Set.Icc (0:ℝ) t, f t ≤ f r)
    (hd : HasDerivAt f d t) : d ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [(eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hr ht'
  rw [slope_def_field]
  have h : r < t := ht'
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm r ⟨hr.le,h.le⟩)) (sub_nonpos.mpr h.le)

theorem gen_min (g : ℝ) (f : Labels L N → ℝ) (Y : Labels L N) (h : ∀ X, f Y ≤ f X) :
    (6 * N - g * pairs (pack Y)) * f Y ≤ gen g Y f := by
  have hh : (∑ _ : Axis, ∑ _ : Fin N, (f Y + f Y)) ≤ ∑ j, jump Y j f :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => add_le_add (h _) (h _)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hh
  rw [gen]
  linarith only [hh]

theorem heatK_zero (g : ℝ) (Y : Labels L N) (X : Fock L N) :
    heatK L N g 0 Y X = B L N Y X := by simp [heatK, liftOp, heat_zero]

theorem heatK_nonneg (g : ℝ) {s : ℝ} (hs : 0 ≤ s) (Y : Labels L N) (X : Fock L N) :
    0 ≤ heatK L N g s Y X := by
  let a := fun Z : Labels L N => 6 * (N:ℝ) - g * pairs (pack Z)
  obtain ⟨Z,-,hZ⟩ := exists_max_image univ a univ_nonempty
  let c := a Z + 1
  let f := fun (W : Labels L N) t => weight c t * heatK L N g t W X
  have hd (W : Labels L N) (t : ℝ) : HasDerivAt (f W)
      (-(c * weight c t) * heatK L N g t W X +
        weight c t * gen g W ((heatK L N g t).col X)) t :=
    (weight_deriv c t).mul (heatK_deriv g t W X)
  obtain ⟨W,t,ht,hm⟩ := system_min f hs
    (fun V => continuous_iff_continuousAt.mpr fun r => (hd V r).continuousAt)
  by_contra! h
  have hn : f W t < 0 := (hm Y s (Set.right_mem_Icc.mpr hs)).trans_lt
    (mul_neg_of_pos_of_neg (weight_pos c s) h)
  have ht' : 0 < t := ht.1.lt_of_ne (by
    rintro rfl
    apply hn.not_ge
    unfold f
    rw [heatK_zero]
    apply mul_nonneg (weight_pos _ _).le
    simp only [B, of_apply]
    split <;> positivity)
  have hw := weight_pos c t
  have hh := min_left ht' (fun r hr => hm W r ⟨hr.1,hr.2.trans ht.2⟩) (hd W t)
  have he := gen_min g ((heatK L N g t).col X) W
    (fun V => le_of_mul_le_mul_left (hm V t ht) hw)
  have ha : a W < c := (hZ W (mem_univ _)).trans_lt (lt_add_one _)
  have hq := mul_pos_of_neg_of_neg (sub_neg.mpr ha) hn
  change (a W - c) * (weight c t * heatK L N g t W X) > 0 at hq
  change a W * heatK L N g t W X ≤ _ at he
  linarith only [hh, hq, mul_le_mul_of_nonneg_left he hw.le]

theorem heatK_pos (g : ℝ) {s : ℝ} (hs : 0 < s) (Y : Labels L N) (X : Fock L N) :
    0 < heatK L N g s Y X := by
  by_contra! he
  have hn := fun W => heatK_nonneg g hs.le W X
  have hz : ∀ W, heatK L N g s W X = 0 := by
    refine reach_closed (fun W => heatK L N g s W X = 0) Y (le_antisymm he (hn Y)) ?_
    intro W hw i j
    have hm : IsLocalMin (fun t => heatK L N g t W X) s := by
      filter_upwards [eventually_gt_nhds hs] with t ht
      exact hw.le.trans (heatK_nonneg g ht.le W X)
    have hd := hm.hasDerivAt_eq_zero (heatK_deriv g s W X)
    simp only [gen, jump, Matrix.col, transpose_apply, hw, mul_zero, sub_zero] at hd
    have h0 := (sum_eq_zero_iff_of_nonneg (fun k _ => sum_nonneg fun l _ =>
      add_nonneg (hn (W + delta l k)) (hn (W - delta l k)))).mp hd j (mem_univ _)
    have h1 := (sum_eq_zero_iff_of_nonneg (fun l _ =>
      add_nonneg (hn (W + delta l j)) (hn (W - delta l j)))).mp h0 i (mem_univ _)
    exact le_antisymm (by linarith only [h1, hn (W - delta i j)]) (hn _)
  have hc : (heat L N g s).col X = 0 := B_injective _ _ (by
    rw [mulVec_zero]
    exact funext hz)
  have h := congrArg (fun M : Op L N => (M X X)) (heat_add L N g (-s) s)
  simp only [neg_add_cancel, heat_zero, one_apply_eq, Matrix.mul_apply] at h
  have hh (W) : heat L N g s W X = 0 := congrFun hc W
  simp [hh] at h

theorem heat_pos (g : ℝ) {s : ℝ} (hs : 0 < s) (Y X : Fock L N) :
    0 < heat L N g s Y X := by
  obtain ⟨W,rfl⟩ := pack_surjective L N Y
  have h := heatK_pos g hs W X
  rw [heatK_apply] at h
  exact lt_of_not_ge fun hn => h.not_ge (div_nonpos_of_nonpos_of_nonneg hn (Real.sqrt_nonneg _))

theorem heatK_mul (L N : ℕ) (g t s : ℝ) :
    (heatK L N g t)ᵀ * heatK L N g s = heat L N g (t+s) := by
  rw [heatK, heatK, liftOp, liftOp, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B L N)ᵀ,
    B_isometry, one_mul, heat_symm, heat_add]

def Z (L N : ℕ) (g β : ℝ) : ℝ := (heat L N g β).trace

theorem Z_sum (L N : ℕ) (g β : ℝ) :
    Z L N g β = ∑ i, weight (energies L N g i) β := by
  rw [Z, heat, frame, trace_mul_cycle, modes_left, one_mul, trace_diagonal]

theorem Z_strict (L N : ℕ) (g β : ℝ) : 0 < Z L N g β := by
  rw [Z_sum]
  exact sum_pos (fun _ _ => weight_pos _ _) univ_nonempty

theorem weight_factor (e : ℝ) {β : ℝ} (_hβ : 0 < β) : weight e β = Real.exp (-e / β⁻¹) := by
  rw [weight, div_inv_eq_mul, neg_mul, neg_mul, mul_comm]

theorem weight_prob (L N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) (i : Fock L N) :
    weight (energies L N g i) β = Z L N g β * prob (energies L N g) β⁻¹ i := by
  rw [prob, Z_sum]
  simp_rw [factor, ite_eq_right (inv_pos.mpr hβ).ne', weight_factor _ hβ]
  exact (mul_div_cancel₀ _ (ne_of_gt (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty))).symm

theorem heat_gibbs (L N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) :
    heat L N g β = Z L N g β • state L N g β⁻¹ := by
  rw [heat, frame, state]
  simp_rw [weight_prob L N g hβ]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  rfl

theorem heat_avg (g : ℝ) {β : ℝ} (hβ : 0 < β) (A : Op L N) :
    (heat L N g β * A).trace = Z L N g β * avg g β⁻¹ A := by
  rw [heat_gibbs L N g hβ, Matrix.smul_mul, trace_smul]
  rfl

end BH

end

/-!
## Variations of general canonical Gibbs weights, including between sectors
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

open NormedSpace intervalIntegral
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev SqR (ι : Type) := Matrix ι ι ℝ

/-- Imaginary time with a general self-adjoint potential. -/
def thermal (A : SqR ι) (β : ℝ) := exp ((-β) • A)

def total (A : SqR ι) (β : ℝ) : ℝ := (thermal A β).trace

def Gibbs (A : SqR ι) (β : ℝ) := (total A β)⁻¹ • thermal A β

def pot (A : SqR ι) (β : ℝ) := - Real.log (total A β) / β

theorem split_real {A : SqR ι} (hA : Aᵀ = A) :
    ∃ (U : SqR ι) (E : ι → ℝ), Uᵀ * U = 1 ∧ A = U * diagonal E * Uᵀ := by
  have h : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  refine ⟨h.eigenvectorUnitary,h.eigenvalues,?_,?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.eigenvectorUnitary.property.1
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact h.spectral_theorem

theorem thermal_form {A U : SqR ι} {E : ι → ℝ} (hu : Uᵀ * U = 1)
    (ha : A = U * diagonal E * Uᵀ) (β : ℝ) :
    thermal A β = U * diagonal (fun i => weight (E i) β) * Uᵀ := by
  rw [thermal, ha, exp_spectral U hu]
  rfl

theorem total_form {A U : SqR ι} {E : ι → ℝ} (hu : Uᵀ * U = 1)
    (ha : A = U * diagonal E * Uᵀ) (β : ℝ) :
    total A β = ∑ i, weight (E i) β := by
  rw [total, thermal_form hu ha, trace_mul_cycle,hu,one_mul,trace_diagonal]

theorem total_pos [Nonempty ι] {A : SqR ι} (hA : Aᵀ = A) (β : ℝ) : 0 < total A β := by
  obtain ⟨U,E,hu,ha⟩ := split_real hA
  rw [total_form hu ha]
  exact sum_pos (fun _ _ => weight_pos _ _) univ_nonempty

theorem Gibbs_trace [Nonempty ι] {A : SqR ι} (hA : Aᵀ = A) (β : ℝ) :
    (Gibbs A β).trace = 1 := by
  rw [Gibbs,trace_smul,smul_eq_mul]
  exact inv_mul_cancel₀ (total_pos hA β).ne'

theorem thermal_symm {A : SqR ι} (hA : Aᵀ = A) (β : ℝ) :
    (thermal A β)ᵀ = thermal A β := by
  obtain ⟨U,E,hu,ha⟩ := split_real hA
  rw [thermal_form hu ha, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]

theorem Gibbs_symm {A : SqR ι} (hA : Aᵀ = A) (β : ℝ) :
    (Gibbs A β)ᵀ = Gibbs A β := by
  rw [Gibbs, transpose_smul, thermal_symm hA]

theorem thermal_add {A : SqR ι} (hA : Aᵀ = A) (β s : ℝ) :
    thermal A (β+s) = thermal A β * thermal A s := by
  obtain ⟨U,E,hu,ha⟩ := split_real hA
  simp_rw [thermal_form hu ha, weight_add, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hu,
    one_mul, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem rotate_norm (C D : Matrix κ ι ℝ) {R : SqR κ} (hr : Rᵀ * R = 1)
    (U : SqR ι) (i : ι) :
    U.col i ⬝ᵥ (Cᵀ * D) *ᵥ U.col i = ∑ k, (Rᵀ * C * U) k i * (Rᵀ * D * U) k i := by
  change _ = ((Rᵀ * C) *ᵥ U.col i) ⬝ᵥ ((Rᵀ * D) *ᵥ U.col i)
  conv_rhs =>
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      transpose_transpose, mulVec_mulVec, mul_eq_one_comm.mp hr, one_mulVec]
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]

theorem thermal_contract {A U : SqR ι} {E : ι → ℝ} (hu : Uᵀ * U = 1)
    (ha : A = U * diagonal E * Uᵀ) (β : ℝ) {R : SqR κ} (hr : Rᵀ * R = 1)
    (C D : Matrix κ ι ℝ) :
    (thermal A β * (Cᵀ * D)).trace =
    ∑ i, ∑ k, weight (E i) β * ((Rᵀ * C * U) k i * (Rᵀ * D * U) k i) := by
  rw [thermal_form hu ha, trace_spectral]
  simp only [rotate_norm C D hr, mul_sum]

theorem energy_cross {A U : SqR ι} {E : ι → ℝ} (hu : Uᵀ * U = 1)
    (ha : A = U * diagonal E * Uᵀ) {D R : SqR κ} {F : κ → ℝ}
    (hr : Rᵀ * R = 1) (hd : D = R * diagonal F * Rᵀ)
    (C : Matrix κ ι ℝ) (k : κ) (i : ι) :
    (Rᵀ * (D * C - C * A) * U) k i = (F k - E i) * (Rᵀ * C * U) k i := by
  have hd' : Rᵀ * D = diagonal F * Rᵀ := by
    rw [hd,← Matrix.mul_assoc, ← Matrix.mul_assoc, hr, one_mul]
  have ha' : A * U = U * diagonal E := by
    rw [ha,Matrix.mul_assoc, hu, mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Rᵀ D, hd', Matrix.mul_assoc (diagonal F),
    Matrix.mul_assoc (diagonal F), Matrix.mul_assoc Rᵀ (C * A), Matrix.mul_assoc C, ha',
    ← Matrix.mul_assoc C, ← Matrix.mul_assoc Rᵀ (C * U), Matrix.mul_assoc Rᵀ C U,
    Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

theorem scalar_transition (e d c β μ : ℝ) :
    (1+β*μ)*(weight e β * (c*c)) ≤
      β * (weight e β * (c * ((d-e)*c))) + Real.exp (β*μ) * (weight d β * (c*c)) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (β*(μ+e-d))) (weight_pos e β).le
  have he : weight e β * Real.exp (β*(μ+e-d)) = Real.exp (β*μ) * weight d β := by
    unfold weight
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he] at h
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg c)]

theorem thermal_change {A : SqR ι} {D : SqR κ} (hA : Aᵀ = A) (hD : Dᵀ = D)
    (C : Matrix κ ι ℝ) (β μ : ℝ) :
    (1+β*μ) * (thermal A β * (Cᵀ * C)).trace ≤
      β * (thermal A β * (Cᵀ * (D * C - C * A))).trace +
      Real.exp (β*μ) * (thermal D β * (C * Cᵀ)).trace := by
  obtain ⟨U,E,hu,ha⟩ := split_real hA
  obtain ⟨R,F,hr,hd⟩ := split_real hD
  have he := thermal_contract hr hd β hu Cᵀ Cᵀ
  have ht : Uᵀ * Cᵀ * R = (Rᵀ * C * U)ᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [transpose_transpose,ht,sum_comm] at he
  rw [thermal_contract hu ha β hr, thermal_contract hu ha β hr, he]
  simp only [mul_sum, ← sum_add_distrib, energy_cross hu ha hr hd, Matrix.transpose_apply]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => scalar_transition _ _ _ _ _

theorem total_gap [Nonempty ι] {A : SqR ι} (hA : Aᵀ = A) {β : ℝ} (hβ : 0 < β) :
    Real.exp (β * pot A β) * total A β = 1 := by
  rw [pot, mul_div_cancel₀ _ hβ.ne', Real.exp_neg, Real.exp_log (total_pos hA _),
    inv_mul_cancel₀ (total_pos hA _).ne']

theorem Gibbs_change [Nonempty ι] [Nonempty κ] {A : SqR ι} {D : SqR κ}
    (hA : Aᵀ = A) (hD : Dᵀ = D) (C : Matrix κ ι ℝ) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    (1+β*μ) * (Gibbs A β * (Cᵀ * C)).trace ≤
      β * (Gibbs A β * (Cᵀ * (D * C - C * A))).trace +
      Real.exp (β * (μ + pot A β - pot D β)) * (Gibbs D β * (C * Cᵀ)).trace := by
  have h := mul_le_mul_of_nonneg_left (thermal_change hA hD C β μ) (inv_nonneg.mpr (total_pos hA β).le)
  simp only [Gibbs, Matrix.smul_mul, trace_smul, smul_eq_mul]
  have he : Real.exp (β * (μ + pot A β - pot D β)) * (total D β)⁻¹ =
      Real.exp (β*μ) * (total A β)⁻¹ := by
    rw [mul_sub,mul_add,Real.exp_sub,Real.exp_add,
      eq_inv_of_mul_eq_one_left (total_gap hA hβ),eq_inv_of_mul_eq_one_left (total_gap hD hβ),
      div_mul_cancel₀ _ (inv_ne_zero (total_pos hD β).ne')]
  rw [← mul_assoc (Real.exp _), he]
  linarith only [h]

theorem pot_comparison [Nonempty ι] {A D : SqR ι} (hA : Aᵀ = A) (hD : Dᵀ = D)
    {β : ℝ} (hβ : 0 < β) :
    pot D β - pot A β ≤ (Gibbs A β * (D-A)).trace := by
  have h := Gibbs_change hA hD 1 hβ (pot D β - pot A β)
  simp only [transpose_one, one_mul, mul_one, Gibbs_trace hA, Gibbs_trace hD,
    sub_add_cancel, sub_self,mul_zero,Real.exp_zero] at h
  exact le_of_mul_le_mul_left (by linarith only [h]) hβ

def ad (A D : SqR ι) := A * D - D * A

omit [DecidableEq ι] in
theorem ad_transpose (C : SqR ι) {A : SqR ι} (ha : Aᵀ = A) :
    (ad A C)ᵀ = -ad A Cᵀ := by
  rw [ad,transpose_sub,transpose_mul,transpose_mul,ha,ad,neg_sub]

theorem double_ad [Nonempty ι] {A : SqR ι} (ha : Aᵀ = A) (C : SqR ι) {β : ℝ}
    (hβ : 0 < β) : 0 ≤ (Gibbs A β * ad Cᵀ (ad A C)).trace := by
  have h := add_le_add (Gibbs_change ha ha C hβ 0) (Gibbs_change ha ha Cᵀ hβ 0)
  simp only [transpose_transpose, mul_zero, add_zero, one_mul, zero_add, sub_self,
    Real.exp_zero] at h
  have ht : (Gibbs A β * (ad A C * Cᵀ)).trace =
      -(Gibbs A β * (C * ad A Cᵀ)).trace := by
    rw [← trace_transpose,transpose_mul, transpose_mul, ad_transpose C ha, transpose_transpose,
      Gibbs_symm ha, trace_mul_comm, mul_neg, mul_neg, trace_neg]
  rw [ad, mul_sub, trace_sub, ht]
  unfold ad
  exact le_of_mul_le_mul_left (by linarith only [h]) hβ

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

end BH

end

/-!
## The displacement derivative of the heat kernel and the static spectral sum
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

/-- The two-energy divided difference, including degeneracies. -/
def mix (e k s : ℝ) : ℝ :=
  if e = k then s * weight e s else (weight e s - weight k s) / (k-e)

theorem mix_zero (e k : ℝ) : mix e k 0 = 0 := by simp [mix, weight]

theorem mix_symm (e k s : ℝ) : mix e k s = mix k e s := by
  by_cases h : e = k
  · rw [h]
  simp only [mix, h, Ne.symm h, ↓reduceIte]
  rw [← neg_div_neg_eq (weight e s - _) _, neg_sub, neg_sub]

theorem mix_add (e k s t : ℝ) :
    weight e t * mix k e s + weight k s * mix e k t = mix e k (s+t) := by
  rw [mix_symm k, mix, mix, mix, weight_add]
  by_cases h : e = k
  · subst k; simp; ring
  simp only [h, ↓reduceIte, weight_add]
  ring

theorem mix_deriv (e k s : ℝ) :
    HasDerivAt (mix e k) (weight k s - e * mix e k s) s := by
  by_cases h : e = k
  · subst k
    convert (hasDerivAt_id' s).mul (weight_deriv e s) using 1
    · ext t; simp [mix]
    simp [mix]
    ring
  convert ((weight_deriv e s).sub (weight_deriv k s)).div_const (k-e) using 1
  · ext t; simp [mix, h]
  simp only [mix, h, ↓reduceIte]
  field_simp
  ring

theorem mix_divided {ι : Type} [Fintype ι] (E : ι → ℝ) {β : ℝ} (hβ : 0 < β) (i k : ι) :
    mix (E i) (E k) β = divided E β⁻¹ i k := by
  simp [mix, divided, factor, hβ.ne', weight, div_inv_eq_mul, mul_comm]

theorem mix_continuous (e k : ℝ) : Continuous (mix e k) :=
  continuous_iff_continuousAt.mpr fun s => (mix_deriv e k s).continuousAt

def kick (E : Fock L N → ℝ) (J : Op L N) (r s : ℝ) : Op L N :=
  Matrix.of fun i k => J i k * mix (E i) (E k) (s-r) * weight (E k) r

def tilt (L N : ℕ) (g : ℝ) (j : Axis) (r s : ℝ) : Op L N :=
  frame g (kick (energies L N g) (rotate g (skew L N j)) r s)

def tiltK (L N : ℕ) (g : ℝ) (j : Axis) (r s : ℝ) : Kernel L N :=
  liftOp (tilt L N g j r s)

theorem kick_deriv (E : Fock L N → ℝ) (J : Op L N) (r s : ℝ) :
    MatrixDeriv (kick E J r)
      (J * diagonal (fun i => weight (E i) s) - diagonal E * kick E J r s) s := by
  intro i k
  have h := (((mix_deriv (E i) (E k) (s-r)).comp s ((hasDerivAt_id' s).sub_const r)).const_mul
    (J i k)).mul_const (weight (E k) r)
  simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, kick, of_apply]
  have hw : weight (E k) (s-r) * weight (E k) r = weight (E k) s := by
    rw [← weight_add, sub_add_cancel]
  convert h using 1
  · rfl
  linear_combination -(J i k) * hw

theorem tilt_deriv (L N : ℕ) (g : ℝ) (j : Axis) (r s : ℝ) :
    MatrixDeriv (tilt L N g j r)
      (skew L N j * heat L N g s - H L N g * tilt L N g j r s) s := by
  have h := ((kick_deriv (energies L N g) (rotate g (skew L N j)) r s).left
    (modes L N g)).right (modes L N g)ᵀ
  have hl (A D : Op L N) : frame g (A-D) = frame g A - frame g D := by
    rw [frame, Matrix.mul_sub, Matrix.sub_mul]; rfl
  change MatrixDeriv (tilt L N g j r) (frame g (_ - _)) s at h
  rw [hl, ← frame_mul, ← frame_mul, frame_rotate, show frame g (diagonal (energies L N g)) =
    H L N g from (spectral L N g).symm] at h
  exact h

theorem tiltK_deriv (g : ℝ) (j : Axis) (r s : ℝ) (Y : Labels L N) (X : Fock L N) :
    HasDerivAt (fun t => tiltK L N g j r t Y X)
      (drift Y j ((heatK L N g s).col X) + gen g Y ((tiltK L N g j r s).col X)) s := by
  rw [heatK, tiltK, ← drift_col, ← gen_col, ← sub_eq_add_neg]
  have h := (tilt_deriv L N g j r s).left (B L N) Y X
  rw [Matrix.mul_sub, Matrix.sub_apply] at h
  exact h

theorem tiltK_start (L N : ℕ) (g : ℝ) (j : Axis) (r : ℝ) :
    tiltK L N g j r r = 0 := by
  have h (E : Fock L N → ℝ) (J : Op L N) : kick E J r r = 0 := by
    ext; simp [kick, mix_zero]
  rw [tiltK, tilt, h, frame, Matrix.mul_zero, Matrix.zero_mul, liftOp, Matrix.mul_zero]

def innerK (u v : Kernel L N) : ℝ := ∑ X, ∑ Y, u Y X * v Y X

theorem innerK_lift (A C : Op L N) :
    innerK (liftOp A) (liftOp C) = (Aᵀ * C).trace := by
  have he : innerK (liftOp A) (liftOp C) = ((liftOp A)ᵀ * liftOp C).trace := rfl
  rw [he, liftOp, liftOp, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (B L N)ᵀ, B_isometry, one_mul]

theorem innerK_heat (g β s : ℝ) (A : Op L N) :
    innerK (heatK L N g (β-s)) (liftOp (A * heat L N g s)) = (heat L N g β * A).trace := by
  rw [heatK, innerK_lift, heat_symm, ← Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc, ← heat_add, add_sub_cancel]

theorem frame_trace (g : ℝ) (A : Op L N) : (frame g A).trace = A.trace := by
  rw [frame, trace_mul_cycle, modes_left, one_mul]

def drag (L N : ℕ) (g β : ℝ) (j : Axis) (r s : ℝ) : ℝ :=
  innerK (heatK L N g (β-s)) (liftOp (skew L N j * tilt L N g j r s))

theorem drag_sum (L N : ℕ) (g β : ℝ) (j : Axis) (r s : ℝ) :
    drag L N g β j r s =
      -∑ i, ∑ k, weight (energies L N g i) (β-s) *
        (rotate g (skew L N j) i k)^2 * mix (energies L N g k) (energies L N g i) (s-r) *
        weight (energies L N g i) r := by
  let J := rotate g (skew L N j)
  have hs (i k) : J k i = -J i k := congrArg (fun A : Op L N => A i k) (rotate_skew L N g j)
  rw [drag, heatK, innerK_lift, heat_symm, heat, tilt]
  conv_lhs => arg 1; rhs; lhs; rw [← frame_rotate g (skew L N j)]
  rw [frame_mul, frame_mul, frame_trace, trace]
  simp only [diag_apply, diagonal_mul]
  simp only [Matrix.mul_apply, kick, of_apply, mul_sum,
    ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  dsimp only [J] at hs
  rw [hs i k]
  ring

theorem drag_pair (L N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) (j : Axis) (s : ℝ) :
    drag L N g β j 0 s + drag L N g β j 0 (β-s) =
      -(Z L N g β * ∑ i, ∑ k, staticLine (energies L N g) β⁻¹ (rotate g (skew L N j)) i k) := by
  let E := energies L N g
  let J := rotate g (skew L N j)
  have hj (i k) : J k i = -J i k := congrArg (fun A : Op L N => A i k) (rotate_skew L N g j)
  have hz : Z L N g β = ∑ k, factor E β⁻¹ k := by
    rw [Z_sum]
    simp only [factor, ite_eq_right (inv_pos.mpr hβ).ne', weight_factor _ hβ, E]
  rw [drag_sum, drag_sum, ← neg_add]
  conv_lhs => arg 1; rhs; rw [sum_comm]
  apply congrArg Neg.neg
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [sub_zero, sub_sub_cancel, show ∀ e, weight e 0 = 1 by simp [weight], mul_one]
  dsimp only [J] at hj
  rw [hj i k, neg_sq, hz, ← divided_line, ← mix_divided E hβ]
  change weight (E i) (β-s) * J i k ^ 2 * mix (E k) (E i) s +
    weight (E k) s * J i k ^ 2 * mix (E i) (E k) (β-s) = mix (E i) (E k) β * J i k ^ 2
  have h := mix_add (E i) (E k) s (β-s)
  rw [add_sub_cancel] at h
  linear_combination (J i k)^2 * h

def production (L N : ℕ) (g β : ℝ) (j : Axis) (r s : ℝ) : ℝ :=
  (heat L N g β * dia L N j).trace + 2 * drag L N g β j r s

theorem production_pair (L N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) (j : Axis) (s : ℝ) :
    production L N g β j 0 s + production L N g β j 0 (β-s) =
    2 * Z L N g β * stat L N g β⁻¹ j := by
  rw [production, production, heat_avg g hβ, stat, curvature, rotated_average]
  linarith only [drag_pair L N g hβ j s]

theorem production_continuous (L N : ℕ) (g β : ℝ) (j : Axis) :
    Continuous (fun p : ℝ × ℝ => production L N g β j p.1 p.2) := by
  simp only [production, drag_sum]
  have hm := fun e k => mix_continuous e k
  have hw : ∀ e, Continuous (weight e) := fun e =>
    continuous_iff_continuousAt.mpr fun s => (weight_deriv e s).continuousAt
  fun_prop

theorem production_tube (L N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) (j : Axis)
    {b : ℝ} (hb : 2 * Z L N g β * stat L N g β⁻¹ j < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) β,
      production L N g β j r s + production L N g β j r (β-s) < b := by
  let f := fun p : ℝ × ℝ => production L N g β j p.1 p.2
  let F := fun p : ℝ × ℝ => f p + f (p.1,β-p.2)
  have hc : Continuous f := production_continuous L N g β j
  have hc' : Continuous F := hc.add (hc.comp (continuous_fst.prodMk
    (continuous_const.sub continuous_snd)))
  have h : ({(0:ℝ)} ×ˢ Set.Icc (0:ℝ) β) ⊆ {p | F p < b} := by
    rintro ⟨r,s⟩ ⟨hr,-⟩
    change r = 0 at hr
    subst r
    exact (production_pair L N g hβ j s).trans_lt hb
  obtain ⟨u,v,hu,-,hm,ht,hv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (isOpen_lt hc' continuous_const) h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (hm (Set.mem_singleton _)))] with r hr s hs
  exact hv (a := (r,s)) ⟨hr,ht hs⟩

end BH

end

/-!
## The exact displacement square identity on the labelled configuration graph
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem jump_symmetric (a : Axis) (u v : Labels L N → ℝ) :
    ∑ Y, jump Y a u * v Y = ∑ Y, u Y * jump Y a v := by
  simp only [jump, sum_mul, mul_sum, add_mul, mul_add, sum_add_distrib]
  rw [sum_comm, sum_comm (f := fun Y i => u (Y - delta i a) * v Y),
    sum_comm (f := fun Y i => u Y * v (Y + delta i a)),
    sum_comm (f := fun Y i => u Y * v (Y - delta i a)), add_comm]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [← sum_shift (fun Y : Labels L N => u (Y - delta i a) * v Y) (delta i a : Labels L N)]
    exact sum_congr rfl fun _ _ => by rw [add_sub_cancel_right]
  · refine sum_congr rfl fun i _ => ?_
    rw [← sum_back (fun Y : Labels L N => u (Y + delta i a) * v Y) (delta i a : Labels L N)]
    exact sum_congr rfl fun _ _ => by rw [sub_add_cancel]

theorem gen_symmetric (g : ℝ) (u v : Labels L N → ℝ) :
    ∑ Y, gen g Y u * v Y = ∑ Y, u Y * gen g Y v := by
  simp only [gen, sub_mul, mul_sub, sum_sub_distrib, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (f := fun Y a => u Y * jump Y a v)]
  simp_rw [jump_symmetric _ u v]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

abbrev Field (L N : ℕ) := Labels L N → ℝ

def bond (j a : Axis) (m : Field L N) (i : Fin N) (Y : Labels L N) : ℝ :=
  (if a = j then (1:ℝ) else 0) + m Y - m (Y + delta i a)

def cost (j a : Axis) (v m : Field L N) (Y : Labels L N) : ℝ :=
  ∑ i, (v (Y + delta i a) * bond j a m i Y ^ 2 +
        v (Y - delta i a) * bond j a m i (Y - delta i a) ^ 2)

def action (j : Axis) (u v m : Field L N) : ℝ :=
  ∑ Y, u Y * ∑ a, cost j a v m Y

theorem cost_expand (j a : Axis) (v m : Field L N) (Y : Labels L N) :
    cost j a v m Y =
      jump Y a (fun X => v X * m X ^ 2) - 2 * m Y * jump Y a (fun X => v X * m X) +
      m Y ^ 2 * jump Y a v +
      (if a = j then jump Y a v + 2 * drift Y a (fun X => v X * m X) -
                      2 * m Y * drift Y a v else 0) := by
  by_cases h : a = j <;>
    simp only [cost, bond, sub_add_cancel, h, ↓reduceIte, jump, drift, mul_sum, add_zero,
      ← sum_add_distrib, ← sum_sub_distrib] <;>
    exact sum_congr rfl fun _ _ => by ring

theorem cost_sum (g : ℝ) (j : Axis) (v m : Field L N) (Y : Labels L N) :
    ∑ a, cost j a v m Y =
      jump Y j v + 2 * drift Y j (fun X => v X * m X) +
      gen g Y (fun X => v X * m X ^ 2) + m Y ^ 2 * gen g Y v -
      2 * m Y * (drift Y j v + gen g Y (fun X => v X * m X)) := by
  simp only [cost_expand, gen, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_ite_eq', mem_univ, ↓reduceIte]
  ring

def rate (j : Axis) (u v w : Field L N) : ℝ :=
  ∑ Y, u Y * (jump Y j v + 2 * drift Y j w)

def variation (g : ℝ) (j : Axis) (u v w : Field L N) : ℝ :=
  ∑ Y, (-gen g Y u * (w Y ^ 2 / v Y) +
    u Y * (2 * (w Y / v Y) * (drift Y j v + gen g Y w) -
      (w Y / v Y) ^ 2 * gen g Y v))

theorem action_identity (g : ℝ) (j : Axis) (u v w : Field L N) (h : ∀ Y, 0 < v Y) :
    variation g j u v w = rate j u v w - action j u v (fun Y => w Y / v Y) := by
  let m := fun Y => w Y / v Y
  have he : (fun X => v X * m X) = w :=
    funext fun X => mul_div_cancel₀ _ (h X).ne'
  have he' : (fun X => v X * m X ^ 2) = fun X => w X ^ 2 / v X := by
    funext X
    have hp := h X
    unfold m
    field_simp
  have hs := gen_symmetric g u (fun X => w X ^ 2 / v X)
  rw [variation, rate, action, sum_add_distrib]
  simp only [neg_mul, sum_neg_distrib, hs]
  change _ = _ - ∑ Y, u Y * ∑ a, cost j a v m Y
  simp_rw [cost_sum g, he, he']
  rw [← sum_sub_distrib, neg_add_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun Y _ => by unfold m; ring

theorem variation_scalar {u v w : ℝ → ℝ} {a b c t : ℝ}
    (hu : HasDerivAt u (-a) t) (hv : HasDerivAt v b t) (hw : HasDerivAt w c t)
    (hn : 0 < v t) :
    HasDerivAt (fun t => u t * (w t ^ 2 / v t))
      (-a * (w t ^ 2 / v t) + u t * (2 * (w t / v t) * c - (w t / v t)^2 * b)) t := by
  convert hu.mul ((hw.pow 2).div hv hn.ne') using 1
  simp only [Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp

def column (g s : ℝ) (X : Fock L N) : Field L N := (heatK L N g s).col X
def impulse (g : ℝ) (j : Axis) (r s : ℝ) (X : Fock L N) : Field L N :=
  (tiltK L N g j r s).col X

theorem column_pos (g : ℝ) {s : ℝ} (hs : 0 < s) (X : Fock L N) (Y : Labels L N) :
    0 < column g s X Y := heatK_pos g hs Y X

theorem backward_deriv (g β s : ℝ) (X : Fock L N) (Y : Labels L N) :
    HasDerivAt (fun t => column g (β-t) X Y) (-gen g Y (column g (β-s) X)) s := by
  have h := (heatK_deriv g (β-s) Y X).comp s ((hasDerivAt_id' s).const_sub β)
  rw [mul_neg_one] at h
  exact h

def squareMean (L N : ℕ) (g β : ℝ) (j : Axis) (r s : ℝ) : ℝ :=
  ∑ X : Fock L N, ∑ Y, column g (β-s) X Y * (impulse g j r s X Y ^ 2 / column g s X Y)

def totalAction (L N : ℕ) (g β : ℝ) (j : Axis) (r s : ℝ) : ℝ :=
  ∑ X : Fock L N, action j (column g (β-s) X) (column g s X)
    (fun Y => impulse g j r s X Y / column g s X Y)

theorem rate_sum (L N : ℕ) (g β : ℝ) (j : Axis) (r s : ℝ) :
    ∑ X : Fock L N, rate j (column g (β-s) X) (column g s X) (impulse g j r s X) =
      production L N g β j r s := by
  rw [production, ← innerK_heat g β s, drag, innerK, innerK]
  simp only [rate, jump_col, drift_col, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  rw [mul_add, mul_left_comm _ (2:ℝ)]
  rfl

theorem squareMean_deriv (L N : ℕ) (g β : ℝ) (j : Axis) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (squareMean L N g β j r)
      (production L N g β j r s - totalAction L N g β j r s) s := by
  rw [← rate_sum, totalAction, ← sum_sub_distrib]
  change HasDerivAt (fun t => ∑ X : Fock L N, ∑ Y,
    column g (β-t) X Y * (impulse g j r t X Y ^ 2 / column g t X Y)) _ _
  refine HasDerivAt.fun_sum fun X _ => ?_
  rw [← action_identity g j _ _ _ (column_pos g hs X), variation]
  refine HasDerivAt.fun_sum fun Y _ => ?_
  exact variation_scalar (backward_deriv g β s X Y) (heatK_deriv g s Y X)
    (tiltK_deriv g j r s Y X) (column_pos g hs X Y)

theorem squareMean_nonneg (L N : ℕ) (g β : ℝ) (j : Axis) (r : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) β) : 0 ≤ squareMean L N g β j r s :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (heatK_nonneg _ (sub_nonneg.mpr hs.2) _ _)
      (div_nonneg (sq_nonneg _) (heatK_nonneg _ hs.1 _ _))

theorem squareMean_start (L N : ℕ) (g β : ℝ) (j : Axis) (r : ℝ) :
    squareMean L N g β j r r = 0 := by
  simp [squareMean, impulse, tiltK_start]

def amplitude (u v : Field L N) : Field L N := fun Y => Real.sqrt (u Y * v Y)

def conductance (j : Axis) (p m : Field L N) : ℝ :=
  ∑ a, ∑ i, ∑ Y, p Y * p (Y + delta i a) * bond j a m i Y ^ 2

theorem amgm_edge {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    2 * (Real.sqrt (a*b) * Real.sqrt (c*d)) ≤ a*d + c*b := by
  have he : Real.sqrt (a*b) * Real.sqrt (c*d) = Real.sqrt (a*d) * Real.sqrt (c*b) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [he]
  nlinarith only [sq_nonneg (Real.sqrt (a*d) - Real.sqrt (c*b)),
    Real.sq_sqrt (mul_nonneg ha hd), Real.sq_sqrt (mul_nonneg hc hb)]

theorem action_edges (j : Axis) (u v m : Field L N) :
    action j u v m = ∑ a, ∑ i, ∑ Y, (u Y * v (Y + delta i a) +
      u (Y + delta i a) * v Y) * bond j a m i Y ^ 2 := by
  rw [action]
  simp only [cost, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_add, add_mul, sum_add_distrib, mul_assoc]
  congr 1
  rw [← sum_shift (fun Y => u Y * (v (Y-delta i a) * (bond j a m i (Y-delta i a))^2))
    (delta i a)]
  exact sum_congr rfl fun _ _ => by rw [add_sub_cancel_right]

theorem action_ge (j : Axis) (u v m : Field L N) (hu : ∀ Y, 0 ≤ u Y) (hv : ∀ Y, 0 ≤ v Y) :
    2 * conductance j (amplitude u v) m ≤ action j u v m := by
  rw [conductance, action_edges]
  simp_rw [mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun i _ => sum_le_sum fun Y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (amgm_edge (hu _) (hv _) (hu _) (hv _)) (sq_nonneg _)

theorem action_nonneg (j : Axis) (u v m : Field L N) (hu : ∀ Y, 0 ≤ u Y) (hv : ∀ Y, 0 ≤ v Y) :
    0 ≤ action j u v m := by
  apply le_trans _ (action_ge j u v m hu hv)
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (sq_nonneg _))

end BH

end

/-!
## From configuration-space conductance to the thermal helicity modulus
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem slope_bound {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc a b, ∃ d, HasDerivAt f d x ∧ d ≤ c) :
    f b - f a ≤ c * (b-a) := by
  have hf (x) (hx : x ∈ Set.Icc a b) : DifferentiableAt ℝ f x ∧ deriv f x ≤ c := by
    obtain ⟨d,hd,hc⟩ := h x hx
    exact ⟨hd.differentiableAt, hd.deriv.trans_le hc⟩
  exact (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (hf x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (hf x (interior_subset hx)).2) a (Set.left_mem_Icc.mpr hab) b
      (Set.right_mem_Icc.mpr hab) hab

def difference (L N : ℕ) (g β : ℝ) (j : Axis) (r s : ℝ) :=
  squareMean L N g β j r s - squareMean L N g β j r (β-s)

theorem difference_deriv (L N : ℕ) (g β : ℝ) (j : Axis) (r : ℝ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0:ℝ) β) :
    HasDerivAt (difference L N g β j r)
      ((production L N g β j r s - totalAction L N g β j r s) +
       (production L N g β j r (β-s) - totalAction L N g β j r (β-s))) s := by
  have h := (squareMean_deriv L N g β j r hs.1).sub
    ((squareMean_deriv L N g β j r (sub_pos.mpr hs.2)).comp s ((hasDerivAt_id' s).const_sub β))
  rw [mul_neg_one, sub_neg_eq_add] at h
  exact h

theorem difference_end (L N : ℕ) (g β : ℝ) (j : Axis) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) β) :
    0 ≤ difference L N g β j r (β-r) - difference L N g β j r r := by
  have h := squareMean_nonneg L N g β j r (s := β-r)
    ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
  rw [difference, difference, sub_sub_cancel, squareMean_start]
  linarith

theorem total_action_nonneg (L N : ℕ) (g β : ℝ) (j : Axis) (r : ℝ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0:ℝ) β) : 0 ≤ totalAction L N g β j r s :=
  sum_nonneg fun X _ => action_nonneg j _ _ _
    (fun Y => (column_pos g (sub_pos.mpr hs.2) X Y).le) (fun Y => (column_pos g hs.1 X Y).le)

theorem split_slope {r a β b c : ℝ} (hr : r ≤ a) (ha : a ≤ β-a) {f : ℝ → ℝ}
    (h : ∀ s ∈ Set.Icc r (β-r), ∃ d, HasDerivAt f d s ∧ d ≤ b ∧
      (s ∈ Set.Icc a (β-a) → d ≤ b - 2 * c)) :
    f (β-r) - f r ≤ b * (β - 2*r) - 2*c * (β - 2*a) := by
  have h₁ : f a - f r ≤ b * (a-r) := by
    apply slope_bound hr
    intro s hs
    obtain ⟨d,hd,hle,-⟩ := h s ⟨hs.1,by linarith [hs.2]⟩
    exact ⟨d,hd,hle⟩
  have h₂ : f (β-a) - f a ≤ (b - 2*c) * (β-a-a) := by
    apply slope_bound ha
    intro s hs
    obtain ⟨d,hd,-,hle⟩ := h s ⟨hr.trans hs.1,hs.2.trans (by linarith)⟩
    exact ⟨d,hd,hle hs⟩
  have h₃ : f (β-r) - f (β-a) ≤ b * (β-r-(β-a)) := by
    apply slope_bound (by linarith)
    intro s hs
    obtain ⟨d,hd,hle,-⟩ := h s ⟨by linarith [hs.1],hs.2⟩
    exact ⟨d,hd,hle⟩
  linarith only [h₁,h₂,h₃]

theorem finite_transfer (L N : ℕ) (g β : ℝ) (j : Axis) {r a b c : ℝ} {R : ℝ → ℝ}
    (hr : 0 < r) (hra : r ≤ a) (ha : a ≤ β-a)
    (hp : ∀ s ∈ Set.Icc (0:ℝ) β, production L N g β j r s +
      production L N g β j r (β-s) < b)
    (hd : ∀ s ∈ Set.Ioo (0:ℝ) β, ∃ d, HasDerivAt R d s ∧
       d ≤ totalAction L N g β j r s + totalAction L N g β j r (β-s) ∧
       (s ∈ Set.Icc a (β-a) →
          d + 2*c ≤ totalAction L N g β j r s + totalAction L N g β j r (β-s))) :
    2*c * (β - 2*a) ≤ b * (β - 2*r) + R r - R (β-r) := by
  have hh : (difference L N g β j r + R) (β-r) - (difference L N g β j r + R) r ≤
      b * (β - 2*r) - 2*c * (β - 2*a) := by
    apply split_slope hra ha
    intro s hs
    have h0 : s ∈ Set.Ioo (0:ℝ) β := ⟨hr.trans_le hs.1, by linarith [hs.2]⟩
    have h1 := hp s (Set.Ioo_subset_Icc_self h0)
    obtain ⟨d,h',h2,h3⟩ := hd s h0
    exact ⟨_,(difference_deriv L N g β j r h0).add h', by linarith only [h1,h2],
      fun ht => by linarith only [h1,h3 ht]⟩
  simp only [Pi.add_apply] at hh
  linarith only [hh, difference_end L N g β j (r := r) ⟨hr.le,by linarith⟩]

/-- Transfer an action bound on an interior time window to the thermal curvature.
The derivative of R permits a time-dependent error with controlled integral. -/
theorem transfer (L N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) (j : Axis) {a c : ℝ} {R : ℝ → ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ β-a) (hc : Continuous R)
    (hd : ∀ r, 0 < r → ∀ s ∈ Set.Ioo (0:ℝ) β, ∃ d, HasDerivAt R d s ∧
       d ≤ totalAction L N g β j r s + totalAction L N g β j r (β-s) ∧
       (s ∈ Set.Icc a (β-a) →
          d + 2*c ≤ totalAction L N g β j r s + totalAction L N g β j r (β-s))) :
    2*c * (β - 2*a) ≤ 2 * Z L N g β * stat L N g β⁻¹ j * β + R 0 - R β := by
  suffices h : (2*c * (β - 2*a) - R 0 + R β) / β ≤ 2 * Z L N g β * stat L N g β⁻¹ j by
    linarith only [(div_le_iff₀ hβ).mp h]
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  rw [div_le_iff₀ hβ]
  let f := fun r : ℝ => 2*c * (β - 2*max r a)
  let k := fun r : ℝ => b * (β - 2*r) + R r - R (β-r)
  have hf : Continuous f := by unfold f; fun_prop
  have hk : Continuous k := by unfold k; fun_prop
  have he : f 0 ≤ k 0 := by
    apply le_of_tendsto_of_tendsto (hf.continuousWithinAt (x := 0) (s := Set.Ioi 0))
      hk.continuousWithinAt
    filter_upwards [production_tube L N g hβ j hb, self_mem_nhdsWithin,
      (eventually_lt_nhds (half_pos hβ)).filter_mono nhdsWithin_le_nhds] with r hp hr hr'
    have hm : max r a ≤ β/2 := max_le hr'.le (by linarith)
    apply finite_transfer L N g β j (r := r) hr (le_max_left r a) (by linarith only [hm]) hp
    intro s hs
    obtain ⟨d,h,h',h''⟩ := hd r hr s hs
    exact ⟨d,h,h',fun h0 => h'' ⟨(le_max_right _ _).trans h0.1,
      h0.2.trans (sub_le_sub_left (le_max_right _ _) _)⟩⟩
  simp only [f, k, max_eq_right ha, mul_zero, sub_zero] at he
  linarith only [he]

theorem action_window (L N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) (j : Axis) {a c : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ β-a)
    (h : ∀ s ∈ Set.Ioo (0:ℝ) β, s ∈ Set.Icc a (β-a) → ∀ m : Fock L N → Field L N,
      c ≤ ∑ X, conductance j (amplitude (column g (β-s) X) (column g s X)) (m X)) :
    2*c * (β - 2*a) ≤ Z L N g β * stat L N g β⁻¹ j * β := by
  have he (r s) (hs : s ∈ Set.Ioo (0:ℝ) β) (hs' : s ∈ Set.Icc a (β-a)) :
      2*c ≤ totalAction L N g β j r s := by
    apply (mul_le_mul_of_nonneg_left (h s hs hs' (fun X Y => impulse g j r s X Y / column g s X Y))
      (show (0:ℝ) ≤ 2 by norm_num)).trans
    rw [mul_sum]
    exact sum_le_sum fun X _ => action_ge _ _ _ _
      (fun Y => (column_pos g (sub_pos.mpr hs.2) X Y).le) (fun Y => (column_pos g hs.1 X Y).le)
  have ht := transfer L N g hβ j (R := fun _ => 0) (c := 2*c) ha ha' continuous_const (by
    intro r _ s hs
    have hs' : β-s ∈ Set.Ioo (0:ℝ) β := ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩
    refine ⟨0, hasDerivAt_const _ _, add_nonneg (total_action_nonneg L N g β j r hs)
      (total_action_nonneg L N g β j r hs'), fun hx => ?_⟩
    have hy : β-s ∈ Set.Icc a (β-a) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    linarith only [he r s hs hx, he r (β-s) hs' hy])
  linarith only [ht]

end BH

end

/-!
## Entropy dissipation for the two-time distribution
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

/-- An unnormalized entropy difference for two pieces of the heat kernel. -/
def balance (u v : ℝ) : ℝ := u * v * (Real.log v - Real.log u)

theorem continuous_balance {α : Type} [TopologicalSpace α] {u v : α → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun t => balance (u t) (v t)) := by
  have he : (fun t => balance (u t) (v t)) = fun t =>
      u t * (v t * Real.log (v t)) - v t * (u t * Real.log (u t)) := by
    funext t
    unfold balance
    ring
  rw [he]
  exact (hu.mul (Real.continuous_mul_log.comp hv)).sub (hv.mul (Real.continuous_mul_log.comp hu))

theorem balance_deriv {u v : ℝ → ℝ} {a b t : ℝ}
    (hu : HasDerivAt u (-a) t) (hv : HasDerivAt v b t) (hu' : 0 < u t) (hv' : 0 < v t) :
    HasDerivAt (fun s => balance (u s) (v s))
      ((u t * b - v t * a) * (Real.log (v t) - Real.log (u t)) + (u t * b + v t * a)) t := by
  convert (hu.mul hv).mul ((hv.log hv'.ne').sub (hu.log hu'.ne')) using 1
  · rfl
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

theorem root_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (Real.log b - Real.log a) ≤ 2 * (Real.sqrt a * Real.sqrt b - a) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hb) (Real.sqrt_pos.mpr ha))
  rw [Real.log_div (Real.sqrt_pos.mpr hb).ne' (Real.sqrt_pos.mpr ha).ne', Real.log_sqrt ha.le,
    Real.log_sqrt hb.le] at h
  have he : a * (Real.sqrt b / Real.sqrt a) = Real.sqrt a * Real.sqrt b := by
    rw [← mul_div_assoc, div_eq_iff (Real.sqrt_pos.mpr ha).ne']
    nlinarith only [congrArg (fun x => x * Real.sqrt b) (Real.sq_sqrt ha.le)]
  linarith only [he,mul_le_mul_of_nonneg_left h ha.le]

theorem fisher_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a-b) * (Real.log a - Real.log b) ≥ 2 * (Real.sqrt a - Real.sqrt b)^2 := by
  nlinarith only [root_log ha hb, root_log hb ha, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

def fisher (u v : Field L N) : ℝ :=
  ∑ a, ∑ i, ∑ Y, (Real.sqrt (u Y * v (Y + delta i a)) -
                  Real.sqrt (v Y * u (Y + delta i a))) ^ 2

def dissipation (g : ℝ) (u v : Field L N) : ℝ :=
  ∑ Y, (u Y * gen g Y v - v Y * gen g Y u) * (Real.log (v Y) - Real.log (u Y))

theorem by_edges (f : Labels L N → Labels L N → ℝ) (D : Labels L N) :
    (∑ Y, (f Y (Y+D) + f Y (Y-D))) = ∑ Y, (f Y (Y+D) + f (Y+D) Y) := by
  rw [sum_add_distrib, sum_add_distrib]
  congr 1
  rw [← sum_shift (fun Y => f Y (Y-D)) D]
  exact sum_congr rfl fun _ _ => by rw [add_sub_cancel_right]

theorem dissipation_edges (g : ℝ) (u v : Field L N) :
    dissipation g u v = ∑ a, ∑ i, ∑ Y,
      (u Y * v (Y + delta i a) - v Y * u (Y + delta i a)) *
        ((Real.log (v Y) - Real.log (u Y)) -
          (Real.log (v (Y+delta i a)) - Real.log (u (Y+delta i a)))) := by
  let f := fun Y W => (u Y * v W - v Y * u W) * (Real.log (v Y) - Real.log (u Y))
  have he (Y) : (u Y * gen g Y v - v Y * gen g Y u) * (Real.log (v Y) - Real.log (u Y)) =
      ∑ a, ∑ i, (f Y (Y+delta i a) + f Y (Y-delta i a)) := by
    simp only [gen, jump, f, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, mul_add,
      ← mul_sum]
    ring
  rw [dissipation]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [by_edges f (delta i a)]
  exact sum_congr rfl fun Y _ => by unfold f; ring

theorem dissipation_le (g : ℝ) (u v : Field L N) (hu : ∀ Y, 0 < u Y) (hv : ∀ Y, 0 < v Y) :
    dissipation g u v ≤ -(2 * fisher u v) := by
  rw [dissipation_edges, fisher]
  simp only [mul_sum, ← sum_neg_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun i _ => sum_le_sum fun Y _ => ?_
  have h := fisher_log (mul_pos (hu Y) (hv (Y+delta i a))) (mul_pos (hv Y) (hu (Y+delta i a)))
  rw [Real.log_mul (hu _).ne' (hv _).ne', Real.log_mul (hv _).ne' (hu _).ne'] at h
  linarith only [h]

theorem fisher_nonneg (u v : Field L N) : 0 ≤ fisher u v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem fisher_symm (u v : Field L N) : fisher u v = fisher v u := by
  unfold fisher
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sub_sq_comm _ _

theorem dot_jump (a : Axis) (u v : Field L N) :
    ∑ Y, u Y * jump Y a v =
      ∑ i, ∑ Y, (u Y * v (Y+delta i a) + v Y * u (Y+delta i a)) := by
  simp only [jump, mul_sum, mul_add]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [by_edges (fun X Y => u X * v Y) (delta i a)]
  exact sum_congr rfl fun _ _ => by rw [mul_comm (u (_ + _)) (v _)]

theorem fisher_identity (u v : Field L N) (hu : ∀ Y, 0 ≤ u Y) (hv : ∀ Y, 0 ≤ v Y) :
    ∑ a, grad (amplitude u v) a =
      ∑ a, (2 * N * (∑ Y, u Y * v Y) - ∑ Y, u Y * jump Y a v) + fisher u v := by
  rw [fisher, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have he : amplitude u v ⬝ᵥ amplitude u v = ∑ Y, u Y * v Y := by
    rw [dotProduct]
    exact sum_congr rfl fun Y _ => by rw [← sq]; exact Real.sq_sqrt (mul_nonneg (hu Y) (hv Y))
  have hx : (2:ℝ) * N * (∑ Y, u Y * v Y) =
      ∑ _ : Fin N, 2 * (amplitude u v ⬝ᵥ amplitude u v) := by
    rw [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [grad, hx, dot_jump, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [grad_eq, sub_add_eq_add_sub, ← sub_sub_eq_add_sub, sub_right_inj, ← sum_sub_distrib]
  simp only [mul_add]
  rw [by_edges (fun X Y => amplitude u v X * amplitude u v Y) (delta i a)]
  refine sum_congr rfl fun Y _ => ?_
  let W := Y + delta i a
  have hr : amplitude u v Y * amplitude u v W =
      Real.sqrt (u Y * v W) * Real.sqrt (v Y * u W) := by
    unfold amplitude
    rw [← Real.sqrt_mul (mul_nonneg (hu _) (hv _)), ← Real.sqrt_mul (mul_nonneg (hu _) (hv _))]
    exact congrArg Real.sqrt (by ring)
  change _ + amplitude u v W * amplitude u v Y = _
  rw [mul_comm (amplitude u v W), hr]
  nlinarith only [Real.sq_sqrt (mul_nonneg (hu Y) (hv W)), Real.sq_sqrt (mul_nonneg (hv Y) (hu W))]

def extra (L N : ℕ) (g β s : ℝ) : ℝ :=
  ∑ X : Fock L N, fisher (column g (β-s) X) (column g s X)

def diss (L N : ℕ) (g β s : ℝ) : ℝ :=
  ∑ X : Fock L N, dissipation g (column g (β-s) X) (column g s X)

def defect (L N : ℕ) (g β s : ℝ) : ℝ :=
  (∑ X : Fock L N, ∑ Y, balance (column g (β-s) X Y) (column g s X Y)) +
    (2*s-β) * (heat L N g β * H L N g).trace

theorem extra_symm (L N : ℕ) (g β s : ℝ) : extra L N g β (β-s) = extra L N g β s := by
  rw [extra, extra, sub_sub_cancel]
  exact sum_congr rfl fun _ _ => fisher_symm _ _

theorem extra_nonneg (L N : ℕ) (g β s : ℝ) : 0 ≤ extra L N g β s :=
  sum_nonneg fun _ _ => fisher_nonneg _ _

theorem defect_symm (L N : ℕ) (g β s : ℝ) :
    defect L N g β (β-s) = -defect L N g β s := by
  have h (u v : ℝ) : balance v u = - balance u v := by unfold balance; ring
  rw [defect, defect, sub_sub_cancel]
  simp_rw [h (column g (β-s) _ _), sum_neg_distrib]
  ring

theorem defect_continuous (L N : ℕ) (g β : ℝ) : Continuous (defect L N g β) := by
  have hc (X : Fock L N) (Y : Labels L N) : Continuous (fun s => column g s X Y) :=
    continuous_iff_continuousAt.mpr fun s => (heatK_deriv g s Y X).continuousAt
  unfold defect
  refine Continuous.add (continuous_finsetSum _ fun X _ => continuous_finsetSum _ fun Y _ =>
    continuous_balance ((hc X Y).comp (continuous_const.sub continuous_id')) (hc X Y)) ?_
  fun_prop

theorem diss_le (L N : ℕ) (g β : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) β) :
    diss L N g β s ≤ -(2 * extra L N g β s) := by
  rw [diss, extra, mul_sum, ← sum_neg_distrib]
  exact sum_le_sum fun X _ => dissipation_le g _ _ (column_pos g (sub_pos.mpr hs.2) X)
    (column_pos g hs.1 X)

def localChange (g : ℝ) (u v : Field L N) (Y : Labels L N) : ℝ :=
  (u Y * gen g Y v - v Y * gen g Y u) * (Real.log (v Y) - Real.log (u Y)) +
    (u Y * gen g Y v + v Y * gen g Y u)

theorem local_change_sum (g : ℝ) (u v : Field L N) :
    ∑ Y, localChange g u v Y = dissipation g u v + 2 * ∑ Y, u Y * gen g Y v := by
  have he : ∑ Y, v Y * gen g Y u = ∑ Y, u Y * gen g Y v := by
    rw [← gen_symmetric]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [localChange, sum_add_distrib, he, dissipation, two_mul]

theorem gen_energy (L N : ℕ) (g β s : ℝ) :
    ∑ X : Fock L N, ∑ Y, column g (β-s) X Y * gen g Y (column g s X) =
      -(heat L N g β * H L N g).trace := by
  rw [← innerK_heat g β s]
  simp only [innerK, gen_col, ← sum_neg_distrib, ← mul_neg]
  rfl

theorem defect_deriv (L N : ℕ) (g β : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) β) :
    HasDerivAt (defect L N g β) (diss L N g β s) s := by
  have hb : HasDerivAt (fun t => ∑ X : Fock L N, ∑ Y,
      balance (column g (β-t) X Y) (column g t X Y))
      (∑ X : Fock L N, ∑ Y, localChange g (column g (β-s) X) (column g s X) Y) s := by
    refine HasDerivAt.fun_sum fun X _ => HasDerivAt.fun_sum fun Y _ => ?_
    exact balance_deriv (backward_deriv g β s X Y) (heatK_deriv g s Y X)
      (column_pos g (sub_pos.mpr hs.2) X Y) (column_pos g hs.1 X Y)
  have h := hb.add ((((hasDerivAt_id' s).const_mul 2).sub_const β).mul_const
    (heat L N g β * H L N g).trace)
  simp only [local_change_sum, sum_add_distrib, ← mul_sum, gen_energy, mul_neg, mul_one,
    add_assoc, neg_add_cancel, add_zero] at h
  exact h

end BH

end

/-!
## Collision counting, the constant trial vector and canonical energy bounds
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem occ_sum (X : Labels L N) (x : Site L) :
    (occ (pack X) x : ℝ) = ∑ i, if X i = x then (1 : ℝ) else 0 := by
  simp [occ_pack]

theorem pairs_sum (X : Labels L N) :
    2 * pairs (pack X) =
      ∑ i, ∑ k, if i = k then (0:ℝ) else if X i = X k then 1 else 0 := by
  have h (i : Fin N) : (occ (pack X) (X i) : ℝ) - 1 =
      ∑ k, if i = k then (0:ℝ) else if X i = X k then 1 else 0 := by
    rw [occ_sum]
    conv_lhs => rhs; rw [show (1:ℝ) = ∑ k, if i = k then (1:ℝ) else 0 by simp]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases e : i = k
    · subst k; simp
    · simp [e, eq_comm (a := X i)]
  rw [pairs, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  simp_rw [← h]
  conv_lhs =>
    enter [2, x, 1]
    rw [occ_sum]
  simp_rw [sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

theorem collision (i k : Fin N) (h : i ≠ k) :
    volume L * (∑ X : Labels L N, if X i = X k then (1:ℝ) else 0) =
      Fintype.card (Labels L N) := by
  calc
    _ = ∑ x : Site L, ∑ X : Labels L N,
         if (X + (Pi.single i x : Labels L N)) i = (X + (Pi.single i x : Labels L N)) k
         then (1:ℝ) else 0 := by
      simp_rw [sum_shift (fun X => if X i = X k then (1:ℝ) else 0)]
      rw [sum_const, card_univ, nsmul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      have he (X : Labels L N) (x : Site L) : X i + x = X k ↔ x = X k - X i :=
        ⟨fun e => eq_sub_of_add_eq' e, by rintro rfl; simp⟩
      simp [h.symm, he]

theorem pair_mean (L N : ℕ) :
    2 * volume L * (∑ X : Labels L N, pairs (pack X)) =
      N * ((N:ℝ)-1) * Fintype.card (Labels L N) := by
  have he (i k : Fin N) : volume L * (∑ X : Labels L N,
        if i = k then (0:ℝ) else if X i = X k then 1 else 0) =
      Fintype.card (Labels L N) - (if i = k then (Fintype.card (Labels L N) : ℝ) else 0) := by
    by_cases h : i = k
    · simp [h]
    · simpa [h] using (collision (L := L) i k h)
  rw [mul_comm (2:ℝ), mul_assoc, mul_sum]
  simp_rw [pairs_sum]
  rw [sum_comm]
  conv_lhs => rhs; enter [2, i]; rw [sum_comm]
  rw [mul_sum]
  simp_rw [mul_sum (s := univ) (f := fun k : Fin N => _), he, sum_sub_distrib]
  simp
  ring

def trial (L N : ℕ) (g : ℝ) : ℝ := g * N * (N - 1 : ℝ) / (2 * volume L)

theorem energy_labels (g : ℝ) (v : Fock L N → ℝ) :
    v ⬝ᵥ H L N g *ᵥ v + 6 * N * (v ⬝ᵥ v) =
      g * (∑ X, pairs (pack X) * ((B L N *ᵥ v) X)^2) + ∑ j, grad (B L N *ᵥ v) j := by
  have he := B_pair v (diagonal (fun m => g * pairs m) *ᵥ v)
  simp only [dotProduct, B_diag, mulVec_diagonal] at he
  rw [energy_form, sub_add_eq_add_sub, sub_add_cancel, mul_sum]
  congr 1
  convert he.symm using 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem variational {g : ℝ} {i : Fock L N} (hi : ∀ k, energies L N g i ≤ energies L N g k) :
    energies L N g i + 6 * N ≤ trial L N g := by
  let w := (B L N)ᵀ *ᵥ (fun _ => (1 : ℝ))
  have hw : B L N *ᵥ w = fun _ => (1 : ℝ) :=
    projection_fixes (f := fun _ => 1) (by intros; rfl)
  have hw' : w ⬝ᵥ w = Fintype.card (Labels L N) := by
    rw [← B_pair, hw, dotProduct]
    simp
  have hm := min_energy hi w
  have he := energy_labels g w
  simp [hw] at he
  have hz : ∀ j, grad (fun _ : Labels L N => (1:ℝ)) j = 0 := by simp [grad]
  simp_rw [hz, sum_const_zero, add_zero] at he
  have hp : 0 < w ⬝ᵥ w := by rw [hw']; positivity
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul]
  apply (add_le_add_left hm _).trans
  rw [he, hw', trial]
  apply le_of_eq
  have hv := volume_pos L
  field_simp
  linear_combination g * pair_mean L N

variable {α : Type} [Fintype α]

def entropy (p : α → ℝ) : ℝ := ∑ i, p i * (- Real.log (p i))

theorem entropy_bound [Nonempty α] (p : α → ℝ) (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) :
    entropy p ≤ Real.log (Fintype.card α) := by
  let d := (Fintype.card α : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hh (i : α) : p i * (-Real.log (p i)) ≤ p i * Real.log d + (1/d - p i) := by
    rcases (hn i).eq_or_lt with hz | hz
    · rw [← hz]; simp [hd.le]
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hd) hz)) hz.le
    rw [Real.log_div (one_div_pos.mpr hd).ne' hz.ne', Real.log_div one_ne_zero hd.ne',
      Real.log_one, mul_sub (p i) (_ / p i) _, mul_div_cancel₀ _ hz.ne'] at h
    linarith
  apply (sum_le_sum (fun i _ => hh i)).trans
  rw [sum_add_distrib, ← sum_mul, hp, sum_sub_distrib, hp, sum_const, card_univ, nsmul_eq_mul]
  change 1 * Real.log d + (d * (1/d) - 1) ≤ Real.log d
  rw [mul_div_cancel₀ _ hd.ne', sub_self, add_zero, one_mul]

theorem gibbs_entropy [Nonempty α] (E : α → ℝ) {T : ℝ} (hT : 0 < T) :
    ∑ i, prob E T i * E i = T * (entropy (prob E T) - Real.log (∑ i, factor E T i)) := by
  let Z := ∑ i, factor E T i
  rw [entropy, show Real.log Z = ∑ i, prob E T i * Real.log Z by
    rw [← sum_mul, prob_sum, one_mul], ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hf : factor E T i = Real.exp (-E i/T) := ite_eq_right hT.ne'
  have he : Real.log (prob E T i) = -E i/T - Real.log Z := by
    rw [prob, Real.log_div (by rw [hf]; positivity) (Z_pos E T).ne', hf, Real.log_exp]
  rw [he]
  field_simp
  ring

theorem avg_le_sector (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    avg g T (H L N g) + 6 * N ≤ trial L N g + T * Real.log (Fintype.card (Fock L N)) := by
  obtain ⟨i,hi,-⟩ := unique_ground L N g
  rw [avg_energy]
  rcases hT.eq_or_lt with rfl | ht
  · simpa [prob_ground hi] using variational hi
  let E := energies L N g
  have hp : Real.exp (-E i/T) ≤ ∑ k, factor E T k := by
    rw [show Real.exp (-E i/T) = factor E T i from (ite_eq_right ht.ne').symm]
    exact single_le_sum (fun k _ => factor_nonneg E T k) (mem_univ _)
  have hl := Real.log_le_log (Real.exp_pos _) hp
  rw [Real.log_exp, div_le_iff₀ ht] at hl
  have hh := entropy_bound (prob E T) (prob_nonneg E T) (prob_sum E T)
  rw [gibbs_entropy _ ht]
  change T * (entropy (prob E T) - Real.log (∑ k, factor E T k)) + _ ≤ _
  have hm : E i + 6 * N ≤ trial L N g := variational hi
  linarith only [hl, hm, mul_le_mul_of_nonneg_left hh ht.le]

theorem card_log_le (L N : ℕ) :
    Real.log (Fintype.card (Fock L N)) ≤ N * Real.log (volume L) := by
  have hc := Fintype.card_le_of_surjective (@pack L N) (pack_surjective L N)
  rw [Fintype.card_fun, Fintype.card_fin] at hc
  rw [← Real.log_pow, volume, ← Nat.cast_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hc)

def kinetic (L N : ℕ) (g T : ℝ) : ℝ := ∑ j, (2 * N - avg g T (dia L N j))

theorem kinetic_bound (L N : ℕ) {g : ℝ} (hg : 0 ≤ g) (T : ℝ) :
    kinetic L N g T ≤ avg g T (H L N g) + 6 * N := by
  have hp : 0 ≤ avg g T (diagonal (fun m : Fock L N => g * pairs m)) := by
    rw [avg_eq]
    refine sum_nonneg fun i _ => mul_nonneg (prob_nonneg _ _ _) ?_
    rw [dotProduct]
    refine sum_nonneg fun m _ => ?_
    rw [mulVec_diagonal, ← mul_assoc, mul_comm _ (_ * _)]
    nlinarith only [mul_nonneg (mul_nonneg hg (pairs_nonneg m)) (sq_nonneg (mode g i m))]
  rw [H, avg_sub, avg_sum, kinetic, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [hp]

theorem card_log_uniform (L N : ℕ) :
    Real.log (Fintype.card (Fock L N)) ≤ volume L + N := by
  let d := (L+3)^3 + N
  have hc : Fintype.card (Fock L N) ≤ 2 ^ d := by
    rw [card_fock]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le d 1))
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < Fintype.card (Fock L N))
    (show (Fintype.card (Fock L N) : ℝ) ≤ (2 : ℝ)^d by exact_mod_cast hc)
  rw [Real.log_pow] at hl
  apply hl.trans
  calc
    _ ≤ d * (1 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
    _ = _ := by simp [d, volume]

theorem rho_volume (L N : ℕ) : rho L N * volume L = N :=
  div_mul_cancel₀ _ (volume_pos L).ne'

theorem trial_le (L N : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    trial L N g ≤ g * N * rho L N / 2 := by
  have hv := volume_pos L
  rw [trial, rho]
  field_simp
  nlinarith [show 0 ≤ g * N from by positivity]

theorem energy_uniform (L N : ℕ) {g T : ℝ} (hg : 0 ≤ g) (hT : 0 ≤ T)
    (hβ : T ≤ g * rho L N / 262144) :
    avg g T (H L N g) + 6 * N ≤ g * N * (rho L N / 2 + (1 + rho L N)/262144) := by
  apply (avg_le_sector L N g hT).trans
  apply (add_le_add (trial_le L N hg) (mul_le_mul_of_nonneg_left (card_log_uniform L N) hT)).trans
  have hv := volume_pos L
  have h := mul_le_mul_of_nonneg_right hβ (show 0 ≤ volume L + N by positivity)
  apply (add_le_add (le_refl _) h).trans
  apply le_of_eq
  linear_combination (g/262144) * rho_volume L N

end BH

end

/-!
## Boundary entropy and the mean kinetic cost on the time circle
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem column_normalization (g β s : ℝ) (X : Fock L N) :
    ∑ Y, column g (β-s) X Y * column g s X Y = heat L N g β X X := by
  have h := heatK_mul L N g (β-s) s
  rw [sub_add_cancel] at h
  exact congrArg (fun A => A X X) h

theorem columns_sum (L N : ℕ) (g β s : ℝ) :
    ∑ X : Fock L N, ∑ Y, column g (β-s) X Y * column g s X Y = Z L N g β := by
  simp_rw [column_normalization]
  rfl

theorem initial_balance (g : ℝ) {β : ℝ} (hβ : 0 < β) (X : Fock L N) :
    (∑ Y, balance (column g β X Y) (column g 0 X Y)) =
      heat L N g β X X * (- Real.log (heat L N g β X X)) := by
  have hm := column_normalization g β 0 X
  rw [sub_zero] at hm
  conv_rhs => lhs; rw [← hm]
  rw [sum_mul]
  refine sum_congr rfl fun Y _ => ?_
  unfold balance
  change _ * (Real.log (heatK L N g 0 Y X) - Real.log (heatK L N g β Y X)) = _
  by_cases h : pack Y = X
  · have ht := heat_pos g hβ X X
    have hc := Real.sqrt_pos.mpr (copies_pos X)
    rw [heatK_apply, heatK_apply, heat_zero, h, one_apply_eq, Real.log_div one_ne_zero hc.ne',
      Real.log_div ht.ne' hc.ne', Real.log_one]
    ring
  have hz : column g 0 X Y = 0 := by
    change heatK L N g 0 Y X = _
    rw [heatK_zero, B, of_apply, ite_eq_right h]
  rw [hz, mul_zero, zero_mul, zero_mul]

theorem entropy_scale {α : Type} [Fintype α] (p : α → ℝ) (hp : ∀ i, 0 < p i) {z : ℝ}
    (hz : 0 < z) (hs : ∑ i, p i = z) :
    ∑ i, p i * (-Real.log (p i)) =
      z * (entropy (fun i => p i / z) - Real.log z) := by
  rw [entropy, mul_sub, mul_sum]
  conv_rhs => rhs; lhs; rw [← hs]
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.log_div (hp i).ne' hz.ne', ← mul_assoc, mul_div_cancel₀ _ hz.ne']
  ring

theorem thermal_entropy_nonneg (L N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) :
    0 ≤ Real.log (Z L N g β) + β * avg g β⁻¹ (H L N g) := by
  let E := energies L N g
  have hz : Z L N g β = ∑ k, factor E β⁻¹ k := by
    rw [Z_sum]
    simp only [factor, ite_eq_right (inv_pos.mpr hβ).ne', weight_factor _ hβ, E]
  rw [hz, avg_energy, gibbs_entropy _ (inv_pos.mpr hβ), ← mul_assoc, mul_inv_cancel₀ hβ.ne',
    one_mul, add_sub_cancel]
  refine sum_nonneg fun i _ => mul_nonneg (prob_nonneg _ _ _) (neg_nonneg.mpr ?_)
  apply Real.log_nonpos (prob_nonneg _ _ _)
  exact (single_le_sum (fun k _ => prob_nonneg E β⁻¹ k) (mem_univ i)).trans_eq (prob_sum E β⁻¹)

theorem defect_zero (L N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) :
    defect L N g β 0 ≤ Z L N g β * Real.log (Fintype.card (Fock L N)) := by
  let p := fun X => heat L N g β X X
  have hp : ∀ i, 0 < p i := fun i => heat_pos g hβ i i
  have hz := Z_strict L N g β
  have hs : ∑ i, p i = Z L N g β := rfl
  have hh := entropy_bound (fun i => p i / Z L N g β) (fun i => (div_pos (hp i) hz).le)
    (by rw [← sum_div,hs,div_self hz.ne'])
  simp only [defect, sub_zero, mul_zero, zero_sub, initial_balance g hβ, heat_avg g hβ]
  rw [entropy_scale p hp hz hs]
  linarith only [mul_le_mul_of_nonneg_left hh hz.le, mul_nonneg hz.le
    (thermal_entropy_nonneg L N g hβ)]

def psi (g β s : ℝ) (X : Fock L N) : Field L N :=
  amplitude (column g (β-s) X) (column g s X)

theorem psi_mass (L N : ℕ) (g β : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) β) :
    ∑ X : Fock L N, ∑ Y, (psi g β s X Y)^2 = Z L N g β := by
  rw [← columns_sum L N g β s]
  exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ =>
    Real.sq_sqrt (mul_pos (column_pos g (sub_pos.mpr hs.2) X Y) (column_pos g hs.1 X Y)).le

theorem psi_kinetic (L N : ℕ) (g : ℝ) {β s : ℝ} (hβ : 0 < β) (hs : s ∈ Set.Ioo (0:ℝ) β) :
    ∑ X : Fock L N, ∑ a, grad (psi g β s X) a =
      Z L N g β * kinetic L N g β⁻¹ + extra L N g β s := by
  have hi (a : Axis) : (∑ X : Fock L N, ∑ Y, column g (β-s) X Y * jump Y a (column g s X)) =
      Z L N g β * avg g β⁻¹ (dia L N a) := by
    rw [← heat_avg g hβ, ← innerK_heat g β s, innerK]
    simp_rw [jump_col]
    rfl
  simp_rw [psi, fun X => fisher_identity (column g (β-s) X) (column g s X)
    (fun Y => (column_pos g (sub_pos.mpr hs.2) X Y).le) (fun Y => (column_pos g hs.1 X Y).le)]
  rw [sum_add_distrib, extra, sum_comm, kinetic, mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [sum_sub_distrib, ← mul_sum, columns_sum, hi]
  ring

/-- Conductance with an allowed loss proportional to the excess Dirichlet form. -/
theorem action_linear (L N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) (j : Axis)
    {b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ s ∈ Set.Ioo (0:ℝ) β, ∀ m : Fock L N → Field L N,
      Z L N g β * c ≤ 2 * ∑ X, conductance j (psi g β s X) (m X) + b * extra L N g β s) :
    c - b * β⁻¹ * Real.log (Fintype.card (Fock L N)) ≤ stat L N g β⁻¹ j := by
  have he (r s) (hs : s ∈ Set.Ioo (0:ℝ) β) : Z L N g β * c ≤
      totalAction L N g β j r s + b * extra L N g β s := by
    apply (h s hs (fun X Y => impulse g j r s X Y / column g s X Y)).trans
    rw [mul_sum]
    exact add_le_add (sum_le_sum fun X _ => action_ge _ _ _ _
      (fun Y => (column_pos g (sub_pos.mpr hs.2) X Y).le) (fun Y => (column_pos g hs.1 X Y).le))
      le_rfl
  have ht := transfer L N g hβ j (R := fun s => b * defect L N g β s) (c := Z L N g β * c)
    (a := 0) le_rfl (by linarith) (continuous_const.mul (defect_continuous L N g β)) (by
      intro r _ s hs
      have hs' : β-s ∈ Set.Ioo (0:ℝ) β := ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩
      have hd := mul_le_mul_of_nonneg_left (diss_le L N g β hs) hb
      refine ⟨_, (defect_deriv L N g β hs).const_mul b, ?_, fun _ => ?_⟩
      · linarith only [hd, mul_nonneg hb (extra_nonneg L N g β s), total_action_nonneg L N g β j r hs,
          total_action_nonneg L N g β j r hs']
      · have hy := he r (β-s) hs'
        rw [extra_symm] at hy
        linarith only [hd, he r s hs, hy])
  have hh : defect L N g β β = -defect L N g β 0 := by simpa using defect_symm L N g β 0
  rw [hh] at ht
  have hz := Z_strict L N g β
  apply le_of_mul_le_mul_left _ (mul_pos hz hβ)
  have hk : Z L N g β * β * (b * β⁻¹ * Real.log (Fintype.card (Fock L N))) =
      Z L N g β * b * Real.log (Fintype.card (Fock L N)) := by field_simp
  rw [mul_sub, hk]
  linarith only [ht, mul_le_mul_of_nonneg_left (defect_zero L N g hβ) hb]

end BH

end

/-!
## A finite-volume estimate by paths on the cubic torus
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (f n - f 0)^2 ≤ n * ∑ i ∈ range n, (f (i+1) - f i)^2 := by
  simpa [-sum_sub_distrib, sum_range_sub] using
    sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun i => f (i+1) - f i)

def loss (N : ℕ) (g T : ℝ) (x : Site L) : ℝ := rho L N - gamma N g T 0 x

theorem loss_nonneg (N : ℕ) (g T : ℝ) (x : Site L) : 0 ≤ loss N g T x :=
  sub_nonneg.mpr (gamma_le _ _ _ _ _)

theorem loss_sq (N : ℕ) (g T : ℝ) (x y : Site L) :
    2 * loss N g T y = ∑ u, (vector N g T (x+y) u - vector N g T x u)^2 := by
  have he : gamma N g T (x+y) x = gamma N g T 0 y := by
    rw [gamma_symm, add_comm x]
    simpa using gamma_translate N g T x 0 y
  have hv (a b : Site L) : (∑ u, vector N g T a u * vector N g T b u) = gamma N g T a b :=
    (gamma_gram N g T a b).symm
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  simp only [sq, hv, gamma_diag, he]
  unfold loss
  ring

theorem loss_nsmul (N : ℕ) (g T : ℝ) (x : Site L) (n : ℕ) :
    loss N g T (n • x) ≤ (n:ℝ)^2 * loss N g T x := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [loss_sq N g T 0, zero_add]
  apply (sum_le_sum (fun u _ => show _ ≤ n * (∑ i ∈ range n,
      (vector N g T ((i:ℕ) • x + x) u - vector N g T (i • x) u)^2) by
    simpa only [zero_smul, succ_nsmul] using telescope (fun i => vector N g T (i • x) u) n)).trans
  rw [← mul_sum, sum_comm]
  simp_rw [← loss_sq, sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem loss_neg (N : ℕ) (g T : ℝ) (x : Site L) : loss N g T (-x) = loss N g T x := by
  have he := gamma_translate N g T x (-x) 0
  rw [neg_add_cancel,zero_add,gamma_symm N g T (-x) 0] at he
  unfold loss
  rw [he]

theorem cycle (x : Site L) : (L + 3) • x = 0 := by
  funext j
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem loss_period (N : ℕ) (g T : ℝ) (x : Site L) {n : ℕ} (hn : n ≤ L + 3) :
    loss N g T (n • x) ≤ ((L:ℝ)+3)^2 / 4 * loss N g T x := by
  have h := loss_nsmul N g T x (L + 3 - n)
  have he : (L + 3 - n) • x = -(n • x) := by
    rw [eq_neg_iff_add_eq_zero, ← add_smul, Nat.sub_add_cancel hn, cycle]
  rw [he, loss_neg, Nat.cast_sub hn, Nat.cast_add, Nat.cast_ofNat] at h
  have hp := loss_nonneg N g T x
  rcases le_total (n:ℝ) ((L+3)/2) with h1 | h1
  · exact (loss_nsmul N g T x n).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [show (0:ℝ) ≤ n by positivity]) hp)
  · have h2 : (n:ℝ) ≤ L + 3 := by exact_mod_cast hn
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) hp)

theorem loss_sum3 (N : ℕ) (g T : ℝ) (x y z : Site L) :
    loss N g T (x+y+z) ≤ 3 * (loss N g T x + loss N g T y + loss N g T z) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [mul_left_comm (2:ℝ) 3, mul_add (2:ℝ), mul_add (2:ℝ), loss_sq N g T 0, loss_sq N g T 0,
    loss_sq N g T x, loss_sq N g T (x+y), zero_add, zero_add, ← sum_add_distrib,
    ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun u _ => ?_
  generalize vector N g T 0 u = a
  generalize vector N g T x u = b
  generalize vector N g T (x+y) u = c
  generalize vector N g T (x+y+z) u = d
  nlinarith [sq_nonneg ((b-a)-(c-b)), sq_nonneg ((b-a)-(d-c)), sq_nonneg ((c-b)-(d-c))]

theorem kinetic_loss (L N : ℕ) (g T : ℝ) :
    kinetic L N g T = 2 * volume L * ∑ j, loss N g T (step L j) := by
  rw [kinetic, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [dia_avg, loss]
  linear_combination -2 * rho_volume L N

theorem point_cost (N : ℕ) (g T : ℝ) (x : Site L) :
    8 * volume L * loss N g T x ≤ 3 * (L+3:ℝ)^2 * kinetic L N g T := by
  let a (j : Axis) := (x j).val • step L j
  have hx : x = a 0 + a 1 + a 2 := by
    simpa only [Fin.sum_univ_three, a] using (sum_steps x).symm
  have hh : loss N g T x ≤ 3 * ∑ j, loss N g T (a j) := by
    rw [hx, Fin.sum_univ_three]
    exact loss_sum3 _ _ _ _ _ _
  have hb : (∑ j, loss N g T (a j)) ≤ ((L:ℝ)+3)^2 / 4 *
      ∑ j, loss N g T (step L j) := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => loss_period N g T _ (ZMod.val_lt (x j)).le
  have hv := volume_pos L
  rw [kinetic_loss]
  apply (mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 8 * volume L by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (by norm_num : (0:ℝ) ≤ 3)) (show (0:ℝ) ≤ 8 * volume L by positivity)).trans
  exact le_of_eq (by ring)

theorem condensate_cost (L N : ℕ) (g T : ℝ) :
    8 * N * (1 - q L N g T) ≤ 3 * (L+3:ℝ)^2 * kinetic L N g T := by
  have h := sum_le_sum (s := univ) (fun (x : Site L) _ => point_cost N g T x)
  simp only [← mul_sum, loss, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, gamma_rowsum] at h
  change 8 * volume L * (volume L * rho L N - _) ≤ 3 * _ * (volume L * _) at h
  rw [mul_comm (volume L) (rho L N), rho_volume] at h
  apply le_of_mul_le_mul_left _ (volume_pos L)
  linarith only [h]

theorem finite_condensation (hN : 0 < N) {g T : ℝ} (hg : 0 ≤ g) (hT : 0 ≤ T)
    (hβ : T ≤ g * rho L N / 262144)
    (hL : (L+3:ℝ)^2 * g * (rho L N / 2 + (1 + rho L N)/262144) ≤ 8/15) :
    4/5 ≤ q L N g T ∧ ∀ x y : Site L, 3 * rho L N / 5 ≤ gamma N g T x y := by
  have he := (kinetic_bound L N hg T).trans (energy_uniform L N hg hT hβ)
  have h := (condensate_cost L N g T).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  have hq : 4/5 ≤ q L N g T := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
    linarith only [h, mul_le_mul_of_nonneg_right hL (show (0:ℝ) ≤ N by positivity)]
  exact ⟨hq, fun x y => by linarith only [gamma_three_fifths hq x y]⟩

theorem condensation_5900 (hN : 0 < N) (hρ : rho L N ≤ 2)
    {g T : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1/2^26) (hT : 0 ≤ T)
    (hβ : T ≤ g * rho L N / 2^18) (hL : L + 3 ≤ 5900) :
    4/5 ≤ q L N g T ∧ ∀ x y : Site L, 3 * rho L N / 5 ≤ gamma N g T x y := by
  apply finite_condensation hN hg hT (by norm_num at hβ; exact hβ)
  have hr := rho_pos L hN
  have hl : (L:ℝ)+3 ≤ 5900 := by exact_mod_cast hL
  apply (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2) hg' hg (by norm_num))
    (show rho L N / 2 + (1 + rho L N)/262144 ≤ 1 + 3/262144 by linarith)
    (by positivity) (by norm_num)).trans
  norm_num

end BH

end

/-!
## Resistance along periodic coordinate lines and a finite-temperature lower bound
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem two_arcs {d n : ℕ} (hd : 0 < d) (hn : n ≤ d) (f : ℕ → ℝ) (hf : f d = f 0) :
    4 * (f n - f 0)^2 ≤ d * ∑ k ∈ range d, (f (k+1) - f k)^2 := by
  let a := ∑ k ∈ range n, (f (k+1) - f k)^2
  let b := ∑ k ∈ range (d-n), (f (n+k+1) - f (n+k))^2
  have he : (∑ k ∈ range d, (f (k+1) - f k)^2) = a + b := by
    simpa only [Nat.add_sub_of_le hn, Nat.add_assoc, a, b] using
      sum_range_add (fun k => (f (k+1) - f k)^2) n (d-n)
  have h₁ : (f n - f 0)^2 ≤ n * a := telescope f n
  have h₂ : (f n - f 0)^2 ≤ ((d:ℝ)-n) * b := by
    have h := telescope (fun k => f (n+k)) (d-n)
    rw [Nat.add_sub_of_le hn, hf, add_zero, sub_sq_comm, Nat.cast_sub hn] at h
    simpa only [b, Nat.add_assoc] using h
  rw [he]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
  have hab : 0 ≤ a+b := by rw [← he]; exact sum_nonneg fun _ _ => sq_nonneg _
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ d - (n:ℝ) by apply sub_nonneg.mpr; exact_mod_cast hn)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ n by positivity)
  linarith only [h₃,h₄,mul_nonneg (sq_nonneg ((d:ℝ)-2*n)) hab]

theorem orbit_lower {d : ℕ} (hd : 0 < d) (p m : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hp' : p d = p 0) (hm : m d = m 0) :
    (9/10 * p 0 ^ 2 - 9/4 * d * ∑ k ∈ range d, (p (k+1) - p k)^2) * d ≤
    ∑ k ∈ range d, p k * p (k+1) * (1 + m k - m (k+1))^2 := by
  obtain ⟨n,hn,h⟩ := exists_min_image (range (d+1)) p (by simp)
  have ha := two_arcs hd (Nat.le_of_lt_succ (mem_range.mp hn)) p hp'
  have h₁ : 9/10 * p 0 ^ 2 - 9/4 * d * (∑ k ∈ range d, (p (k+1) - p k)^2) ≤ p n ^ 2 := by
    nlinarith only [ha, sq_nonneg (10 * p n - 9 * p 0)]
  have h₂ : ∑ k ∈ range d, (1 + 2 * (m k - m (k+1))) = (d:ℝ) := by
    rw [sum_add_distrib, ← mul_sum, sum_range_sub', hm, sub_self]
    simp
  apply (mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ d by positivity)).trans
  conv_lhs => rhs; rw [← h₂]
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' := mem_range.mp hk
  apply le_trans (b := p n ^ 2 * (1 + m k - m (k+1)) ^ 2)
  · exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (m k - m (k+1))]) (sq_nonneg _)
  rw [sq (p n)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (h k (by simp; omega))
    (h (k+1) (by simp; omega)) (hp _) (hp _)) (sq_nonneg _)

theorem orbit_sum (D : Labels L N) (f : Field L N) (d : ℕ) :
    ∑ Y, ∑ k ∈ range d, f (Y + k • D) = d * ∑ Y, f Y := by
  rw [sum_comm]
  simp_rw [sum_shift]
  rw [sum_const, card_range, nsmul_eq_mul]

theorem line_bound (j : Axis) (p m : Field L N) (hp : ∀ Y, 0 ≤ p Y) (i : Fin N) :
    9/10 * (∑ Y, p Y ^ 2) - 9/4 * (L+3:ℝ)^2 * ∑ Y, (p (Y+delta i j) - p Y)^2 ≤
    ∑ Y, p Y * p (Y + delta i j) * bond j j m i Y ^ 2 := by
  let D := (delta i j : Labels L N)
  let d := L + 3
  have hd : 0 < d := by unfold d; omega
  have hz : d • D = 0 := by
    rw [show D = Pi.single i (step L j) from rfl, ← Pi.single_smul, cycle, Pi.single_zero]
  have he (Y : Labels L N) := orbit_lower hd (fun k => p (Y+k • D)) (fun k => m (Y+k • D))
    (fun k => hp _) (by simp [hz]) (by simp [hz])
  have h := sum_le_sum (s := univ) (fun Y _ => he Y)
  simp only [zero_smul, add_zero, succ_nsmul, ← add_assoc] at h
  have h₁ := orbit_sum D (fun Y => (p (Y+D) - p Y)^2) d
  have h₂ := orbit_sum D (fun Y => p Y * p (Y+D) * (1 + m Y - m (Y+D)) ^ 2) d
  rw [← sum_mul, sum_sub_distrib, ← mul_sum, ← mul_sum, h₁, h₂, mul_comm (d:ℝ)] at h
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by positivity)
  simp only [bond, ↓reduceIte, d, D, Nat.cast_add, Nat.cast_ofNat] at *
  linarith only [h]

theorem straight_bound (j : Axis) (p m : Field L N) (hp : ∀ Y, 0 ≤ p Y) :
    9/10 * N * (∑ Y, p Y ^ 2) - 9/4 * (L+3:ℝ)^2 * ∑ a, grad p a ≤
    conductance j p m := by
  have h := sum_le_sum (s := univ) (fun i _ => line_bound j p m hp i)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h
  have ha := mul_le_mul_of_nonneg_left (single_le_sum (f := grad p) (fun _ _ =>
    grad_nonneg p _) (mem_univ j)) (show (0:ℝ) ≤ 9/4 * (L+3:ℝ)^2 by positivity)
  apply le_trans _ (single_le_sum (f := fun a => ∑ i, ∑ Y, p Y * p (Y + delta i a) * bond j a m i Y ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (hp _) (hp _)) (sq_nonneg _)) (mem_univ j))
  unfold grad at *
  linarith only [h,ha]

theorem straight_thermal (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 < T) (j : Axis) :
    9/5 * N - 9/2 * (L+3:ℝ)^2 *
      (kinetic L N g T + T * Real.log (Fintype.card (Fock L N))) ≤ stat L N g T j := by
  have hβ := inv_pos.mpr hT
  let b := 9/2 * (L+3:ℝ)^2
  let c := 9/5 * N - b * kinetic L N g T
  have h := action_linear L N g hβ j (b := b) (c := c) (by unfold b; positivity) (by
    intro s hs m
    have h₀ := sum_le_sum (s := univ) (fun X _ => straight_bound j (psi g T⁻¹ s X) (m X)
      (fun Y => Real.sqrt_nonneg _))
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, psi_mass _ _ _ _ hs, psi_kinetic L N g hβ hs,
      inv_inv] at h₀
    unfold c b
    linarith only [h₀])
  rw [inv_inv] at h
  unfold c b at h
  linarith only [h]

theorem static_nonneg_thermal (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 < T) (j : Axis) :
    0 ≤ stat L N g T j := by
  have h := action_linear L N g (inv_pos.mpr hT) j (b := 0) (c := 0) le_rfl (by
    intro s _ m
    rw [mul_zero, zero_mul, add_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (sq_nonneg _)))
  simpa using h

end BH

end

/-!
## Zero-temperature limits at fixed volume, including degenerate excited levels
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem decay {a : ℝ} (ha : 0 < a) :
    Tendsto (fun β => weight a β) atTop (𝓝 0) ∧
    Tendsto (fun β => β * weight a β) atTop (𝓝 0) := by
  have h : Tendsto (fun β : ℝ => β * a) atTop atTop := tendsto_id.atTop_mul_const ha
  constructor
  · simpa only [Function.comp_def, weight, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp h
  have he := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h).div_const a
  simp only [Function.comp_def, pow_one, zero_div] at he
  refine he.congr' (Eventually.of_forall fun β => ?_)
  dsimp only
  rw [weight, neg_mul]
  field_simp

variable {ι : Type} [Fintype ι] [Nonempty ι]

def relative (E : ι → ℝ) (k : ι) (β : ℝ) (i : ι) := weight (E i - E k) β

omit [Nonempty ι] in
theorem relative_factor (E : ι → ℝ) (k : ι) {β : ℝ} (hβ : 0 < β) (i : ι) :
    relative E k β i = factor E β⁻¹ i / weight (E k) β := by
  rw [relative, weight_factor _ hβ, factor, ite_eq_right (inv_pos.mpr hβ).ne',
    weight_factor _ hβ, ← Real.exp_sub]
  exact congrArg _ (by ring)

omit [Nonempty ι] in
theorem relative_prob (E : ι → ℝ) (k : ι) {β : ℝ} (hβ : 0 < β) (i : ι) :
    prob E β⁻¹ i = relative E k β i / ∑ m, relative E k β m := by
  simp_rw [relative_factor E k hβ]
  rw [← sum_div, div_div_div_cancel_right₀ (weight_pos _ _).ne']
  rfl

omit [Nonempty ι] in
theorem relative_limit (E : ι → ℝ) {k : ι} (hk : ∀ i, E k ≤ E i) (i : ι) :
    Tendsto (fun β => relative E k β i) atTop (𝓝 (factor E 0 i)) := by
  rcases (hk i).eq_or_lt with he | he
  · have hi : ∀ m, E i ≤ E m := fun m => he ▸ hk m
    simp [relative, factor, hi, he, weight]
  have hi : ¬∀ m, E i ≤ E m := fun h => he.not_ge (h k)
  simp only [factor, ↓reduceIte, hi]
  exact (decay (sub_pos.mpr he)).1

theorem prob_limit (E : ι → ℝ) (i : ι) :
    Tendsto (fun β : ℝ => prob E β⁻¹ i) atTop (𝓝 (prob E 0 i)) := by
  obtain ⟨k,hk⟩ := minimum_exists E
  have ht := tendsto_finsetSum univ (fun m _ => relative_limit E hk m)
  apply ((relative_limit E hk i).div ht (Z_pos E 0).ne').congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
  exact (relative_prob E k hβ i).symm

theorem excited_limit {α : Type} [Fintype α] [Nonempty α] (E : α → ℝ) {i : α}
    (hi : ¬ ∀ a, E i ≤ E a) :
    Tendsto (fun β : ℝ => prob E β⁻¹ i / β⁻¹) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := minimum_exists E
  have he : E k < E i := (hk i).lt_of_ne (fun h => hi fun a => h ▸ hk a)
  have ht := tendsto_finsetSum univ (fun m _ => relative_limit E hk m)
  have h := (decay (sub_pos.mpr he)).2.div ht (Z_pos E 0).ne'
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
  rw [relative_prob E k hβ, div_inv_eq_mul, mul_comm _ β, ← mul_div_assoc]
  rfl

theorem line_limit (g : ℝ) (J : Op L N) (i k : Fock L N) :
    Tendsto (fun β : ℝ => line (energies L N g) β⁻¹ J i k) atTop
      (𝓝 (line (energies L N g) 0 J i k)) := by
  by_cases h : energies L N g i = energies L N g k
  · simp [line, h]
  simp only [line, h, ↓reduceIte]
  exact (((prob_limit _ i).sub (prob_limit _ k)).div_const _).mul_const _

theorem static_line_limit (g : ℝ) {J : Op L N} (hj : Jᵀ = -J) (i k : Fock L N) :
    Tendsto (fun β : ℝ => staticLine (energies L N g) β⁻¹ J i k) atTop
      (𝓝 (staticLine (energies L N g) 0 J i k)) := by
  unfold staticLine
  refine (line_limit g J i k).add ?_
  by_cases h : energies L N g i = energies L N g k
  · simp only [h, ↓reduceIte, div_zero, zero_mul]
    by_cases hi : ∀ a, energies L N g i ≤ energies L N g a
    · have he : i = k := min_unique hi (fun a => h ▸ hi a)
      subst k
      simp [diag_skew hj]
    simpa only [zero_mul] using (excited_limit _ hi).mul_const (J i k ^ 2)
  simp [h]

theorem avg_limit (g : ℝ) (A : Op L N) :
    Tendsto (fun β : ℝ => avg g β⁻¹ A) atTop (𝓝 (avg g 0 A)) := by
  simp only [avg_eq]
  exact tendsto_finsetSum _ fun i _ => (prob_limit _ i).mul_const _

theorem drude_limit (L N : ℕ) (g : ℝ) (j : Axis) :
    Tendsto (fun β : ℝ => drude L N g β⁻¹ j) atTop (𝓝 (drude L N g 0 j)) := by
  simp only [drude]
  exact ((avg_limit g _).sub (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
    line_limit g _ i k)).div_const _

theorem stat_limit (L N : ℕ) (g : ℝ) (j : Axis) :
    Tendsto (fun β : ℝ => stat L N g β⁻¹ j) atTop (𝓝 (stat L N g 0 j)) := by
  simp only [stat, curvature, rotated_average]
  exact (avg_limit g _).sub (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
    static_line_limit g (rotate_skew L N g j) i k)

theorem q_limit (L N : ℕ) (g : ℝ) :
    Tendsto (fun β : ℝ => q L N g β⁻¹) atTop (𝓝 (q L N g 0)) := by
  unfold q gamma
  exact (tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
    avg_limit g _).div_const _

theorem kinetic_limit (L N : ℕ) (g : ℝ) :
    Tendsto (fun β : ℝ => kinetic L N g β⁻¹) atTop (𝓝 (kinetic L N g 0)) := by
  unfold kinetic
  exact tendsto_finsetSum _ fun _ _ => tendsto_const_nhds.sub (avg_limit g _)

theorem stiffness_limit (L N : ℕ) {t : ℝ} (ht : 0 < t) (U : ℝ) (j : Axis) :
    Tendsto (fun β : ℝ => stiffness L N t U β⁻¹ j / t) atTop
      (𝓝 (stiffness L N t U 0 j / t)) := by
  rw [stiffness_eq L N ht U le_rfl j]
  apply ((stat_limit L N (U/t) j).div_const (volume L)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
  exact (stiffness_eq L N ht U (inv_pos.mpr hβ).le j).symm

theorem static_nonneg (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (j : Axis) :
    0 ≤ stat L N g T j := by
  rcases hT.eq_or_lt with rfl | ht
  · apply ge_of_tendsto (stat_limit L N g j)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
    exact static_nonneg_thermal L N g (inv_pos.mpr hβ) j
  exact static_nonneg_thermal L N g ht j

theorem straight (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (j : Axis) :
    9/5 * N - 9/2 * (L+3:ℝ)^2 *
      (kinetic L N g T + T * Real.log (Fintype.card (Fock L N))) ≤ stat L N g T j := by
  rcases hT.eq_or_lt with rfl | ht
  · apply le_of_tendsto_of_tendsto
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul ((kinetic_limit L N g).add
        (tendsto_inv_atTop_zero.mul_const _)))) (stat_limit L N g j)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
    exact straight_thermal L N g (inv_pos.mpr hβ) j
  exact straight_thermal L N g ht j

end BH

end

/-!
## Uniform bounds in the finite-size window
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def orderBounds (L N : ℕ) (t g T : ℝ) : Prop :=
  4/5 ≤ q L N g T ∧
  (∀ x y : Site L, 3 * rho L N / 5 ≤ gamma N g T x y) ∧
  ∀ j : Axis, 8 * rho L N / 5 ≤ stiffness L N t (t*g) T j / t ∧
    stiffness L N t (t*g) T j / t ≤ drude L N g T j ∧ drude L N g T j ≤ 2 * rho L N

theorem order_of_static {t g T : ℝ} (ht : 0 < t) (hT : 0 ≤ T)
    (hq : 4/5 ≤ q L N g T) (hy : ∀ j, 8 * N / 5 ≤ stat L N g T j) :
    orderBounds L N t g T := by
  refine ⟨hq, gamma_three_fifths hq, fun j => ⟨?_,?_⟩⟩
  · rw [stiffness_eq L N ht _ hT j, mul_div_cancel_left₀ _ ht.ne', rho]
    have hv := volume_pos L
    exact (by ring : 8 * ((N:ℝ) / volume L) / 5 = 8 * N / 5 / volume L).trans_le
      (div_le_div_of_nonneg_right (hy j) hv.le)
  simpa only [mul_div_cancel_left₀ _ ht.ne'] using optical_chain L N ht (t*g) hT j

theorem order_from_cost {t g T : ℝ} (hN : 0 < N) (ht : 0 < t) (hT : 0 ≤ T)
    (h : (L+3:ℝ)^2 * (kinetic L N g T + T * Real.log (Fintype.card (Fock L N))) ≤ 2*N/45) :
    orderBounds L N t g T := by
  apply order_of_static ht hT
  · have hlog : 0 ≤ Real.log (Fintype.card (Fock L N)) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := Fock L N))
    have hn : (0:ℝ) < N := by positivity
    apply le_of_mul_le_mul_left _ hn
    linarith only [condensate_cost L N g T, h, hn,
      mul_nonneg (sq_nonneg (L+3:ℝ)) (mul_nonneg hT hlog)]
  intro j
  linarith only [h, straight L N g hT j]

theorem window {t g T : ℝ} (hN : 0 < N) (ht : 0 < t) (hg : 0 ≤ g) (hT : 0 ≤ T)
    (hβ : T ≤ g * rho L N / 2^18)
    (hL : (L+3:ℝ)^2 * g * (rho L N / 2 + (1 + rho L N)/131072) ≤ 2/45) :
    orderBounds L N t g T := by
  norm_num at hβ
  have h₁ := (kinetic_bound L N hg T).trans (energy_uniform L N hg hT hβ)
  have h₂ := (mul_le_mul_of_nonneg_left (card_log_uniform L N) hT).trans
    (mul_le_mul_of_nonneg_right hβ (by have := volume_pos L; positivity))
  have h₃ : kinetic L N g T + T * Real.log (Fintype.card (Fock L N)) ≤
      g * N * (rho L N / 2 + (1 + rho L N)/131072) := by
    linarith only [h₁,h₂,congrArg (fun x => g * x) (rho_volume L N)]
  apply order_from_cost hN ht hT
  apply (mul_le_mul_of_nonneg_left h₃ (sq_nonneg (L+3:ℝ))).trans
  linarith only [mul_le_mul_of_nonneg_right hL (show (0:ℝ) ≤ N by positivity)]

theorem all_bounds_1727 {t g T : ℝ} (hN : 0 < N) (hρ : rho L N ≤ 2) (ht : 0 < t)
    (hg : 0 ≤ g) (hg' : g ≤ 1/2^26) (hT : 0 ≤ T)
    (hβ : T ≤ g * rho L N / 2^18) (hL : L+3 ≤ 1727) :
    orderBounds L N t g T := by
  apply window hN ht hg hT hβ
  have hr := rho_pos L hN
  have hl : (L:ℝ)+3 ≤ 1727 := by exact_mod_cast hL
  apply (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2) hg' hg (by norm_num))
    (show rho L N / 2 + (1 + rho L N)/131072 ≤ 1 + 3/131072 by linarith)
    (by positivity) (by norm_num)).trans
  norm_num

theorem rho_unit (L : ℕ) : rho L ((L+3)^3) = 1 := by
  rw [rho, volume_eq]
  push_cast
  exact div_self (by positivity)

theorem unit_temperature {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^26) (L : ℕ) :
    0 < g^2/2 ∧ g^2/2 ≤ g * rho L ((L+3)^3) / 2^18 := by
  rw [rho_unit]
  constructor
  · positivity
  nlinarith [mul_le_mul_of_nonneg_left hg' hg.le]

theorem unit_bounds_2442 {t g : ℝ} (ht : 0 < t) (hg : 0 < g) (hg' : g ≤ 1/2^26)
    (hL : L+3 ≤ 2442) : orderBounds L ((L+3)^3) t g (g^2/2) := by
  obtain ⟨hT,hβ⟩ := unit_temperature hg hg' L
  apply window (by positivity) ht hg.le hT.le hβ
  rw [rho_unit]
  have hl : (L:ℝ)+3 ≤ 2442 := by exact_mod_cast hL
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2)
    hg' hg.le (by norm_num)) (by norm_num)).trans
  norm_num

end BH

end

/-!
## One-body changes of basis on the full symmetric N-particle sector
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

abbrev Orb (L : ℕ) := Matrix (Site L) (Site L) ℝ
abbrev Raw (L N : ℕ) := Matrix (Labels L N) (Labels L N) ℝ

def tens (A : Fin N → Orb L) : Raw L N := Matrix.of fun X Y => ∏ i, A i (X i) (Y i)

def liftAll (N : ℕ) (R : Orb L) : Raw L N := tens (fun _ => R)

def slot (i : Fin N) (R : Orb L) : Raw L N :=
  tens fun k => if k = i then R else 1

theorem tens_mul (A C : Fin N → Orb L) :
    tens A * tens C = tens (fun i => A i * C i) := by
  ext X Y
  simp only [Matrix.mul_apply, tens, of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin N => Site L) (fun i z =>
    A i (X i) z * C i z (Y i))).symm

theorem tens_one (L N : ℕ) : tens (fun _ : Fin N => (1 : Orb L)) = 1 := by
  ext X Y
  simp only [tens, of_apply, Matrix.one_apply, prod_ite_zero, prod_const_one, mem_univ, forall_const,
    funext_iff]

theorem tens_transpose (A : Fin N → Orb L) :
    (tens A)ᵀ = tens (fun i => (A i)ᵀ) := rfl

theorem tens_ortho (A : Fin N → Orb L) (h : ∀ i, (A i)ᵀ * A i = 1) :
    (tens A)ᵀ * tens A = 1 := by
  rw [tens_transpose, tens_mul]
  simp_rw [h, tens_one]

theorem sum_sq_isometry {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (h : Mᵀ * M = 1) (f : ι → ℝ) :
    (∑ X, (M *ᵥ f) X ^ 2) = ∑ X, f X ^ 2 := by
  simp only [sq]
  change (M *ᵥ f) ⬝ᵥ (M *ᵥ f) = f ⬝ᵥ f
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]

theorem lift_ortho (N : ℕ) {R : Orb L} (h : Rᵀ * R = 1) :
    (liftAll N R)ᵀ * liftAll N R = 1 := tens_ortho _ fun _ => h

theorem lift_transpose (N : ℕ) (R : Orb L) : (liftAll N R)ᵀ = liftAll N Rᵀ := rfl

theorem slot_entry (i : Fin N) (R : Orb L) (X Y : Labels L N) :
    slot i R X Y = if Function.update X i (Y i) = Y then R (X i) (Y i) else 0 := by
  rw [slot, tens, of_apply]
  split_ifs with h
  · rw [prod_eq_single i]
    · simp
    · intro k _ hk
      have he : X k = Y k := by simpa [hk] using congrFun h k
      rw [ite_eq_right hk, he, one_apply_eq]
    simp
  push Not at h
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  have hi : k ≠ i := by rintro rfl; simp at hk
  rw [Function.update_of_ne hi] at hk
  exact prod_eq_zero (mem_univ k) (by simp [hi, hk])

theorem slot_apply (i : Fin N) (R : Orb L) (f : Field L N) (X : Labels L N) :
    (slot i R *ᵥ f) X = ∑ x, R (X i) x * f (Function.update X i x) := by
  have h (Y : Labels L N) : slot i R X Y * f Y =
      ∑ x, if Function.update X i x = Y then R (X i) x * f Y else 0 := by
    rw [Fintype.sum_eq_single (Y i), slot_entry, ite_mul, zero_mul]
    intro x hx
    exact ite_eq_right fun e => hx (by simpa using congrFun e i)
  rw [mulVec, dotProduct]
  simp_rw [h]
  rw [sum_comm]
  simp

theorem lift_slot (i : Fin N) (R A : Orb L) (hr : Rᵀ * R = 1) :
    (liftAll N R)ᵀ * slot i A * liftAll N R = slot i (Rᵀ * A * R) := by
  rw [liftAll, tens_transpose, slot, slot, tens_mul, tens_mul]
  congr 1
  funext k
  by_cases hk : k = i <;> simp [hk,hr]

theorem slot_diag (i : Fin N) (a : Site L → ℝ) (f : Field L N) (X : Labels L N) :
    (slot i (diagonal a) *ᵥ f) X = a (X i) * f X := by
  rw [slot_apply, Fintype.sum_eq_single (X i)]
  · simp
  intro x hx
  rw [diagonal_apply_ne _ hx.symm, zero_mul]

theorem slot_pair (i : Fin N) (R A : Orb L) (hr : Rᵀ * R = 1) (f : Field L N) :
    (liftAll N R *ᵥ f) ⬝ᵥ slot i A *ᵥ liftAll N R *ᵥ f =
      f ⬝ᵥ slot i (Rᵀ * A * R) *ᵥ f := by
  rw [← lift_slot i _ _ hr, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose,
    dotProduct_comm f, ← dotProduct_mulVec, dotProduct_comm]

def secondForm (A : Orb L) (f : Field L N) : ℝ := ∑ i, f ⬝ᵥ slot i A *ᵥ f

def pop (X : Labels L N) (x : Site L) : ℝ := occ (pack X) x

theorem pop_sum (X : Labels L N) (a : Site L → ℝ) :
    ∑ x, a x * pop X x = ∑ i, a (X i) := by
  simp only [pop, occ_sum, mul_sum, mul_ite, mul_zero, mul_one]
  rw [sum_comm]
  simp

theorem pop_nonneg (X : Labels L N) (x : Site L) : 0 ≤ pop X x := Nat.cast_nonneg _

theorem second_diag (a : Site L → ℝ) (f : Field L N) :
    secondForm (diagonal a) f = ∑ X, (∑ x, a x * pop X x) * (f X)^2 := by
  simp only [secondForm, dotProduct, slot_diag, pop_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem second_transform {R : Orb L} (hr : Rᵀ * R = 1) (A : Orb L) (f : Field L N) :
    secondForm A (liftAll N R *ᵥ f) = secondForm (Rᵀ * A * R) f := by
  simp only [secondForm, slot_pair _ _ _ hr]

theorem second_spectral {R A : Orb L} (hr : Rᵀ * R = 1) {a : Site L → ℝ}
    (ha : Rᵀ * A * R = diagonal a) (f : Field L N) :
    secondForm A f = ∑ X, (∑ x, a x * pop X x) * ((liftAll N R)ᵀ *ᵥ f) X ^ 2 := by
  rw [← second_diag, ← ha, ← second_transform hr, mulVec_mulVec,
    mul_eq_one_comm.mp (lift_ortho N hr), one_mulVec]

theorem perm_lift (R : Orb L) (f : Field L N) (σ : Equiv.Perm (Fin N)) (X : Labels L N) :
    (liftAll N R *ᵥ f) (X ∘ σ) = (liftAll N R *ᵥ (fun Y => f (Y ∘ σ))) X := by
  let e : Equiv.Perm (Labels L N) := Equiv.arrowCongr σ.symm (Equiv.refl _)
  rw [mulVec, dotProduct, ← Equiv.sum_comp e, mulVec, dotProduct]
  refine sum_congr rfl fun Y _ => ?_
  change (∏ i, R (X (σ i)) (Y (σ i))) * f (Y ∘ σ) = (∏ i, R (X i) (Y i)) * f (Y ∘ σ)
  rw [Equiv.prod_comp σ (fun i => R (X i) (Y i))]

def induced (N : ℕ) (R : Orb L) : Op L N := (B L N)ᵀ * liftAll N R * B L N

theorem induced_vec (R : Orb L) (v : Fock L N → ℝ) :
    B L N *ᵥ induced N R *ᵥ v = liftAll N R *ᵥ B L N *ᵥ v := by
  rw [induced, ← mulVec_mulVec, ← mulVec_mulVec]
  apply projection_fixes
  intro σ X
  rw [perm_lift]
  have hh : (fun Y => (B L N *ᵥ v) (Y ∘ σ)) = B L N *ᵥ v := by
    funext Y
    rw [B_mulVec, B_mulVec, pack_perm]
  rw [hh]

theorem induced_B (N : ℕ) (R : Orb L) :
    B L N * induced N R = liftAll N R * B L N := by
  ext X m
  have h := induced_vec R (Pi.single m 1)
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one, mulVec_single_one] at h
  exact congrFun h X

theorem induced_ortho (N : ℕ) {R : Orb L} (hr : Rᵀ * R = 1) :
    (induced N R)ᵀ * induced N R = 1 := by
  have he := congrArg (fun M : Kernel L N => Mᵀ * M) (induced_B N R)
  simp only [transpose_mul, Matrix.mul_assoc] at he
  rw [← Matrix.mul_assoc (B L N)ᵀ, B_isometry, one_mul, ← Matrix.mul_assoc (liftAll N R)ᵀ,
    lift_ortho N hr, Matrix.one_mul, B_isometry] at he
  exact he

theorem induced_transpose (N : ℕ) (R : Orb L) : (induced N R)ᵀ = induced N Rᵀ := by
  rw [induced, transpose_mul, transpose_mul, transpose_transpose, lift_transpose,
    ← Matrix.mul_assoc, induced]

end BH

end
