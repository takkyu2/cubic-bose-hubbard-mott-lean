module

public import Mott.DriveCost

/-! Local occupation estimates and absorption of the one-to-two residual by the excess density. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def probAt (u : Vec L) (x : Site L) (n : ℕ) := ip u (unitOp x n n u)
def surplus (u : Vec L) (x : Site L) := corr u x x + probAt u x 0 - 1
def leakage (T : Rates L) (u : Vec L) (x : Site L) :=
  ip u (link12 x (around T x c u))

variable {x : Site L} {u : Vec L} {T : Rates L}

theorem eval_diag (x : Site L) (u : Vec L) (f : ℕ → ℝ) :
    ip u (atSite x f u) = ∑ s ∈ u.support, f (s x) * (u s * u s) := diag_eval _ _ _

theorem prob_nn (u : Vec L) (x : Site L) (n : ℕ) : 0 ≤ probAt u x n := by
  rw [probAt,proj_diag,eval_diag]
  refine sum_nonneg fun s _ => mul_nonneg ?_ (mul_self_nonneg _)
  split <;> norm_num

theorem prob_pair {i j : ℕ} (hi : i ≠ j) (hu : ip u u = 1) (x : Site L) :
    probAt u x i + probAt u x j ≤ 1 := by
  rw [← hu,probAt,probAt,proj_diag,proj_diag,eval_diag,eval_diag,ip_sum u u,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  by_cases h : s x = i
  · simp [h,hi]
  by_cases k : s x = j
  · simp [k,hi.symm]
  simpa [h,k] using mul_self_nonneg (u s)

theorem prob0_le (hu : ip u u = 1) (x : Site L) : probAt u x 0 ≤ 1 :=
  le_trans (le_add_of_nonneg_right (prob_nn u x 1)) (prob_pair (by decide) hu x)

theorem prob1_lower (hu : ip u u = 1) (x : Site L) :
    1 - probAt u x 0 - surplus u x ≤ probAt u x 1 := by
  suffices 2 * ip u u ≤ corr u x x + 2 * probAt u x 0 + probAt u x 1 by
    unfold surplus; linarith
  rw [probAt,probAt,proj_diag,proj_diag,corr_at,num,eval_diag,eval_diag,eval_diag,ip_sum,
    mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  generalize s x = n
  match n with
  | 0 => norm_num
  | 1 => norm_num; linarith
  | n+2 =>
    norm_num
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_self_nonneg (u s))]

theorem prob2_le (hu : ip u u = 1) (x : Site L) : probAt u x 2 ≤ surplus u x := by
  rw [surplus,← hu,probAt,probAt,proj_diag,proj_diag,corr_at,num,eval_diag,eval_diag,eval_diag,
    ip_sum u u,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  generalize s x = n
  match n with
  | 0 | 1 => norm_num
  | 2 => norm_num; linarith
  | n+3 =>
    norm_num
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_self_nonneg (u s)),
      mul_self_nonneg (u s)]

theorem surplus_nn (hu : ip u u = 1) (x : Site L) : 0 ≤ surplus u x :=
  (prob_nn _ _ _).trans (prob2_le hu x)

theorem link12_sq (u : Vec L) (x : Site L) :
    ip (link12 x u) (link12 x u) = 2 * probAt u x 2 := by
  rw [link_dual,← mul_apply_eq_comp,link12,link21,smul_mul_assoc,mul_smul_comm,
    smul_smul,Real.mul_self_sqrt (by norm_num),unit_mul,ite_eq_left rfl,LinearMap.smul_apply,
    map_smul,smul_eq_mul,probAt]

theorem leakage_eq (T : Rates L) (u : Vec L) (x : Site L) :
    leakage T u x = ip (link12 x u) (around T x b u) := by
  have he : around T x c * link12 x = link12 x * around T x c :=
    sub_eq_zero.mp (bracket_around T x c (link12 x)
      (by intro y h; unfold c raise link12 unitOp; apply Commute.smul_right; apply gate_comm h))
  rw [leakage,← mul_apply_eq_comp,← he,mul_apply_eq_comp,← away_dual,ip_comm]

theorem leakage_bound (ht : ∀ x y, x ≠ y → 0 ≤ T x y) (hu : ip u u = 1)
    {R : ℝ} (_hr : 0 ≤ R) (h : fieldSize T u x ≤ R * Real.sqrt (4/3)) :
    leakage T u x ≤ Real.sqrt (2 * surplus u x) * (R * Real.sqrt (4/3)) := by
  rw [leakage_eq]
  refine (field_bound ht u _ _).trans ?_
  rw [link12_sq]
  exact mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (prob2_le hu x) (by norm_num)))
    h (field_nn ht _ _) (Real.sqrt_nonneg _)

theorem leakage_absorb {η R d pen : ℝ} (hd : 0 < d)
    (_hs : 0 ≤ pen) (hpen : η^4 * R^2 * (4/3) ≤ 2*d*pen)
    (hu : ip u u = 1) (ht : ∀ x y, x ≠ y → 0 ≤ T x y) (hr : 0 ≤ R)
    (h : fieldSize T u x ≤ R * Real.sqrt (4/3)) :
    η^2 * leakage T u x ≤ d*surplus u x + pen := by
  have hb := mul_le_mul_of_nonneg_left (leakage_bound ht hu hr h) (sq_nonneg η)
  refine hb.trans ?_
  apply (mul_le_mul_iff_right₀ hd).mp
  have hh := sq_nonneg (d * Real.sqrt (2 * surplus u x) -
    η^2*R*Real.sqrt (4/3))
  rw [sub_sq,mul_pow,Real.sq_sqrt (by exact mul_nonneg (by norm_num) (surplus_nn hu _)),
    mul_pow,Real.sq_sqrt (by norm_num)] at hh
  linarith only [hh,hpen]

end Mott.Gas
