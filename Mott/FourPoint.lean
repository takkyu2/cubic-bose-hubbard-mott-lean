module

public import Mott.Replica

/-! Equal-time replica inequality for arbitrary rotated-positive states. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

/-- Positivity in the two-copy cone at fixed total particle number. -/
def Cone (v : Fock L N → ℝ) : Prop :=
  ∀ (X : Labels L (2*N)) (s : Mask (2*N)), 0 ≤ rot (tensor v v) X s

theorem insert_bound (x y : Site L) {u : Fock L (n+1) → ℝ} (hu : Cone u) (hM : M = 2*(n+1)) (a : Part L M (-1)) :
    Real.sqrt (n+1:ℝ) * |lift M (hop (n+1) x y *ᵥ u) u a| ≤
      -Real.sqrt (((n+1:ℕ):ℝ)+1) * lift M ((ann (n+1) x)ᵀ *ᵥ u) (ann n y *ᵥ u) a := by
  subst M
  have h := rotated_mark_bound x y (tensor u u) hu a.1 _ a.2.property
  have hn (w : Wave L (2*(n+1))) : rot (-w) = -rot w := by
    simpa only [neg_one_smul] using rot_smul (-1) w
  rw [mark_same,hn,Pi.neg_apply,Pi.neg_apply,abs_neg] at h
  have hc := congrArg rot (mark_cross (M := 2*(n+1)) x y u)
  rw [rot_smul,rot_smul] at hc
  have ha := congrFun (congrFun hc a.1) a.2.val
  simp only [Pi.smul_apply,smul_eq_mul] at ha
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq ha

def C (v : Fock L N → ℝ) (x y : Site L) := v ⬝ᵥ hop N x y *ᵥ v

theorem C_down (v : Fock L (n+1) → ℝ) (x y : Site L) :
    ann n x *ᵥ v ⬝ᵥ ann n y *ᵥ v = C v x y := by
  symm
  rw [C,← cre_ann,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]

theorem C_up {v : Fock L n → ℝ} (hv : v ⬝ᵥ v = 1) (x y : Site L) :
    (ann n x)ᵀ *ᵥ v ⬝ᵥ (ann n y)ᵀ *ᵥ v = C v y x + sameSite x y := by
  rw [mulVec_transpose,← dotProduct_mulVec,mulVec_mulVec,ann_cre,
    add_mulVec,dotProduct_add,smul_mulVec,one_mulVec,dotProduct_smul,hv,smul_eq_mul,mul_one,C]

/-- Repulsive four-point inequality (`C1`) in the product ordering needed for the variational state, including the vacuum sector. -/
theorem C1 {v : Fock L N → ℝ} (hv : v ⬝ᵥ v = 1) (hp : Cone v) (x y z w : Site L) :
    (hop N x y *ᵥ v) ⬝ᵥ (hop N z w *ᵥ v) ≤
      C v x y * C v z w + (C v z x + sameSite x z) * C v y w := by
  cases N with
  | zero => simp [C,hop_zero]
  | succ n =>
    let M := 2 * (n+1)
    have hM : M = 2*(n+1) := rfl
    have hh (i j : Part L M (-1)) : 0 ≤ (1 : SqR (Part L M (-1))) i j := by
      simp only [Matrix.one_apply]; split <;> norm_num
    have h := scaled_comparison hh (Real.sqrt_nonneg _) (insert_bound x y hp hM)
      (insert_bound z w hp hM)
    rw [Real.sq_sqrt (by positivity),neg_sq,Real.sq_sqrt (by positivity),one_mulVec,one_mulVec,
      lift_same_dot hM,hv,mul_one,abs_mul,abs_of_pos (normFactor_pos hM),
      lift_cross_dot (show M = n+1+1+n by omega) (by omega),
      ← mul_assoc,← mul_assoc,normFactor_step hM,Nat.cast_add,Nat.cast_one,
      C_up hv,C_down] at h
    have ht : 0 < (n+1:ℝ) * normFactor M (n+1) :=
      mul_pos (by positivity) (normFactor_pos hM)
    have he := (le_abs_self _).trans ((mul_le_mul_iff_right₀ ht).mp h)
    rw [dotProduct_comm (hop (n+1) x y *ᵥ v) v] at he
    exact sub_le_iff_le_add'.mp he

end Mott.Gas
