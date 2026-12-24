module

public import Mott.SplitSite

/-! The lowering operator restricted to particles above single occupation. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def highAmp (n : ℕ) := if n = 1 then 0 else amp n
def high (x : Site L) := lower x highAmp
def low (x : Site L) := lower x (fun n => if n = 1 then 1 else 0)
def highFactor (n : ℕ) : ℝ := if n = 0 then 0 else if n = 1 then 2 else 1
def factorial2 (n : ℕ) := (n:ℝ) * ((n:ℝ)-1)

theorem high_nn (x : Site L) {u : Vec L} (h : 0 ≤ u) : 0 ≤ high x u := by
  unfold high lower
  apply gate_pos _ _ _ h
  intro n; unfold highAmp; split_ifs <;> first | exact le_rfl | exact amp_nn _

theorem number_down (x : Site L) (a : ℕ → ℝ) :
    num x * lower x a = lower x (fun n => ((n:ℝ)-1)*a n) := by
  apply on_ket; intro s
  by_cases h : s x = 0
  · simp [num,lower,mul_apply_eq_comp,h]
  simp [num,lower,mul_apply_eq_comp,smul_smul,h,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h),
    mul_comm]

theorem factorial_form (x : Site L) (a : ℕ → ℝ) (ha : a 0 = 0)
    (u : Vec L) : ip (lower x a u) (num x (lower x a u)) =
      ip u (atSite x (fun n => a n * (((n:ℝ)-1)*a n)) u) := by
  rw [low_high,← mul_apply_eq_comp (num x) (lower x a),number_down,← mul_apply_eq_comp,mul_low _ _ _ ha]

theorem b_fact (x : Site L) (u : Vec L) :
    ip (b x u) (num x (b x u)) = ip u (atSite x factorial2 u) := by
  have h : (fun n => amp n * (((n:ℝ)-1)*amp n)) = factorial2 := by
    funext n; rw [mul_left_comm,amp_sq,mul_comm,factorial2]
  rw [b,factorial_form _ _ amp_zero,h]

@[simp] theorem high_zero : highAmp 0 = 0 := by simp [highAmp]

theorem high_fact (x : Site L) (u : Vec L) :
    ip (high x u) (num x (high x u)) = ip u (atSite x factorial2 u) := by
  have h : (fun n => highAmp n * (((n:ℝ)-1)*highAmp n)) = factorial2 := by
    funext n
    by_cases hn : n = 1
    · simp [hn,highAmp,factorial2]
    simp only [highAmp,ite_eq_right hn]
    rw [mul_left_comm,amp_sq,mul_comm,factorial2]
  rw [high,factorial_form _ _ high_zero,h]

theorem b_high (x : Site L) : bracket (high x) (c x) = atSite x highFactor := by
  rw [bracket,high,c,mul_high,mul_low _ _ _ amp_zero]
  apply on_ket; intro s
  simp only [LinearMap.sub_apply,at_ket,← sub_smul]
  congr 1
  generalize s x = n
  match n with
  | 0 => simp [highFactor,highAmp]
  | 1 => norm_num [highFactor,highAmp]
  | n+2 =>
    simp [highFactor,highAmp]

theorem b_high_pos (x : Site L) {u : Vec L} (hu : 0 ≤ u) :
    0 ≤ bracket (b x) (high x) u := by
  apply pos_ket _ hu
  intro s
  simp only [bracket,b,high,lower,LinearMap.sub_apply,mul_apply_eq_comp,gate_ket,map_smul,
    Function.update_self,Function.update_idem,smul_smul,← sub_smul]
  apply smul_nonneg _ (ket_nn _)
  generalize s x = n
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp [highAmp]; exact mul_nonneg (amp_nn _) (amp_nn _)
  | n+3 => simp [highAmp]

theorem on_lower (x : Site L) (u : ℝ) (a : ℕ → ℝ) :
    bracket (onSite x u) (lower x a) = u • lower x a - num x * lower x a := by
  apply on_ket; intro s
  simp only [bracket,onSite,num,lower,LinearMap.sub_apply,LinearMap.smul_apply,
    mul_apply_eq_comp,at_ket,gate_ket,map_smul,Function.update_self,
    smul_smul,← sub_smul]
  congr 1
  by_cases h : s x = 0
  · simp [h]
  simp [pot,h,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
  ring

theorem op_neg_mul (A B : Ops L) : -A * B = -(A*B) := by
  apply LinearMap.ext; intro v; rfl

theorem gas_b {T : Rates L} (ht : ∀ x y, T x y = T y x) (x : Site L) :
    bracket (gas T) (b x) = T x x • b x - num x * b x + around T x b := by
  have hh : bracket (c x) (b x) = -1 := by
    rw [bracket_flip,bracket,ccr,sameSite,ite_eq_left rfl,one_smul]
    abel
  have h : bracket (gas T) (b x) = bracket (onSite x (T x x)) (b x) -
      (bracket (c x) (b x) * around T x b + bracket (b x) (b x) * around T x c) :=
    bracket_gas ht x Nat.pred (fun n => if n = 0 then 0 else amp n)
  rw [h,hh,bracket_zero (Commute.refl _),zero_mul,add_zero,op_neg_mul,one_mul,b,on_lower]
  abel

theorem gas_high {T : Rates L} (ht : ∀ x y, T x y = T y x) (x : Site L) :
    bracket (gas T) (high x) =
      T x x • high x - num x * high x + atSite x highFactor * around T x b -
      bracket (b x) (high x) * around T x c := by
  have h : bracket (gas T) (high x) = bracket (onSite x (T x x)) (high x) -
      (bracket (c x) (high x) * around T x b + bracket (b x) (high x) * around T x c) :=
    bracket_gas ht x Nat.pred (fun n => if n = 0 then 0 else highAmp n)
  rw [h,bracket_flip (c x),b_high,op_neg_mul,high,on_lower]
  abel

theorem corr_at (u : Vec L) (x : Site L) : corr u x x = ip u (num x u) := by
  rw [corr,bc,← mul_apply_eq_comp,cb]

theorem fact_nn (u : Vec L) (x : Site L) : 0 ≤ ip u (atSite x factorial2 u) := by
  rw [atSite,diag_eval]
  refine sum_nonneg fun s _ => mul_nonneg ?_ (mul_self_nonneg _)
  unfold factorial2
  rcases Nat.eq_zero_or_pos (s x) with h|h
  · simp [h]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))

theorem high_le (u : Vec L) (x : Site L) : ip (high x u) (high x u) ≤ ip u (atSite x factorial2 u) := by
  rw [high,low_high,← mul_apply_eq_comp,mul_low _ _ _ high_zero]
  apply diag_le
  intro s
  generalize s x = n
  match n with
  | 0 => simp [factorial2]
  | 1 => simp [factorial2,highAmp]
  | n+2 =>
    simp [highAmp,factorial2]
    nlinarith

theorem double_le (u : Vec L) (x : Site L) :
    2 * (corr u x x - ip u u) ≤ ip u (atSite x factorial2 u) := by
  rw [corr_at,num,atSite,atSite,diag_eval,diag_eval,ip_sum u u,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h : 2*((s x:ℝ)-1) ≤ factorial2 (s x) := by
    unfold factorial2
    rcases Nat.eq_zero_or_pos (s x) with h|h
    · simp [h]
    by_cases h1 : s x = 1
    · rw [h1]; norm_num
    nlinarith [show (2:ℝ) ≤ s x by exact_mod_cast (show 2 ≤ s x by omega)]
  linarith only [mul_le_mul_of_nonneg_right h (mul_self_nonneg (u s))]

end Mott.Gas
