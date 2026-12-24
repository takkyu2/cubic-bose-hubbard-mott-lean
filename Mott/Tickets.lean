module

public import Mott.Endpoint

/-! Kernel checks of the small collection of single-site inequalities at the endpoint. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

set_option maxHeartbeats 3200000 in
/-- Exactly 21 nonempty nested neighbor counts for single bonds. -/
theorem all_faces (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ 6) : checkFace k j := by
  have hk' : 1 ≤ k := hj.trans hjk
  interval_cases k <;> interval_cases j <;>
    norm_num [checkFace,shape,quotePass,oldUpper,face,Refined.cP,Refined.D,Refined.tax,edgeMax,
      roundRoot,F2,incCost,zeroCost,vacant,lowF,lowC,min_def]

variable {r j k : ℝ}

theorem slope_bound (hr : r ≤ edgeMax) (hj : 0 ≤ j) (hj' : j ≤ 6) :
    131/100 ≤ lowerSlope r j := by
  have he := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hj')
  unfold lowerSlope
  unfold edgeMax at he
  linarith only [he,hj]

theorem old_bound (hr : r ≤ edgeMax) (hj : 0 ≤ j) (hj' : j ≤ 6) :
    (3/2)/lowerSlope r j ≤ oldUpper j := by
  apply div_le_div_of_nonneg_left (by norm_num)
  · unfold edgeMax; linarith
  unfold lowerSlope
  linarith only [mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hj')]

theorem face_bounds (hk : 1 ≤ k) (h6 : k ≤ 6) (hj : 0 ≤ j) (hjk : j ≤ k) :
    0 ≤ face k j ∧ face k j + (573/500)*j*(4/3) ≤ 441/100*k ∧ face k j ≤ Refined.cA*k := by
  unfold face Refined.cP Refined.cA Refined.D Refined.tax
  constructor
  · linarith
  constructor <;> linarith

theorem test_face (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ 6)
    (hr : 0 ≤ r) (hr' : r ≤ edgeMax) :
    Test (j/k) ((3/2)/lowerSlope r j) ((3/2)/lowerSlope r j*k*r^2)
      (face k j*r^2) (face k j/k) (81/500) (2/5) (shape k j) (7/20) (13/10000) := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hj.trans hjk
  have hp : (0:ℝ) < k := by linarith
  have h2 : (j:ℝ) ≤ k := by exact_mod_cast hjk
  have h3 : (j:ℝ) ≤ 6 := by exact_mod_cast hjk.trans hk
  have h4 : (0:ℝ) ≤ j := by positivity
  have hs := slope_bound hr' h4 h3
  have ho := old_bound hr' h4 h3
  have he := pow_le_pow_left₀ hr hr' 2
  have hq := (face_bounds h1 (by exact_mod_cast hk) h4 h2).1
  have hpos : 0 ≤ (3/2)/lowerSlope r j := div_nonneg (by norm_num) (by linarith)
  refine quote_test (all_faces k j hj hjk hk) (by positivity) ((div_le_one hp).mpr h2)
    ho (mul_le_mul (mul_le_mul_of_nonneg_right ho hp.le) he (sq_nonneg _)
      (mul_nonneg (hpos.trans ho) hp.le)) (mul_le_mul_of_nonneg_left he hq) ?_ ?_ ?_ ?_ ?_
  · unfold shape; split_ifs <;> constructor <;> norm_num
  all_goals norm_num

end Mott.Gas
