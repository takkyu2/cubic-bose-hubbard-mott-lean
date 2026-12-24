module

public import Mott.Tickets

/-! All release counts in dimension three and both multiplicities, uniformly in the coupling. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def fee (p : Bool) (r j : ℝ) := if p = true ∧ j ≠ 0 then (3/2)/lowerSlope r j else 0
def earn (p : Bool) (k j : ℝ) := if p then face k j else Refined.cA*k

variable {r j k ν : ℝ}

theorem fee_bounds (p : Bool) (hr : r ≤ edgeMax) (hj : 0 ≤ j) (hj' : j ≤ 6) :
    0 ≤ fee p r j ∧ fee p r j ≤ 23/20 := by
  have h := slope_bound hr hj hj'
  unfold fee; split
  · exact ⟨div_nonneg (by norm_num) (by linarith),
      (div_le_iff₀ (by linarith : 0 < lowerSlope r j)).mpr (by linarith)⟩
  norm_num

theorem fee_tight (p : Bool) (hr : r ≤ edgeMax) (hj : 0 ≤ j) (hj' : j ≤ 6) :
    0 ≤ fee p r j ∧ fee p r j ≤ 573/500 := by
  have h := slope_bound hr hj hj'
  unfold fee; split
  · exact ⟨div_nonneg (by norm_num) (by linarith),
      (div_le_iff₀ (by linarith : 0 < lowerSlope r j)).mpr (by linarith)⟩
  norm_num

theorem correction_bound (p : Bool) (hr : 0 ≤ r) (hr' : r ≤ edgeMax)
    (hj : 0 ≤ j) (hj' : j ≤ 6) (hn : 0 ≤ ν) (hn' : ν ≤ 2) :
    fee p r j * ν * j * r^2 ≤ 12/1000 := by
  have h1 := (fee_bounds p hr' hj hj').1
  have h2 : fee p r j ≤ oldUpper j := by
    have hs := slope_bound hr' hj hj'
    unfold fee; split
    · exact old_bound hr' hj hj'
    exact (div_nonneg (by norm_num) (by linarith : 0 ≤ lowerSlope r j)).trans
      (old_bound hr' hj hj')
  have h3 : 0 ≤ oldUpper j := h1.trans h2
  have he := mul_le_mul_of_nonneg_right (mul_le_mul h2 hn' hn h3) hj
  refine (mul_le_mul he (pow_le_pow_left₀ hr hr' 2) (sq_nonneg _) (by positivity)).trans ?_
  unfold oldUpper edgeMax
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

theorem earn_bounds (p : Bool) (hk : 1 ≤ k) (hk' : k ≤ 6)
    (hj : 0 ≤ j) (hjk : j ≤ k) (hr : r ≤ edgeMax) :
    0 ≤ earn p k j ∧ earn p k j ≤ 3901/1000*k ∧
      earn p k j + fee p r j*j*(4/3) ≤ 441/100*k := by
  obtain ⟨h0,h1,h2⟩ := face_bounds hk hk' hj hjk
  cases p with
  | false =>
    simp only [earn,fee,Bool.false_eq_true,false_and,ite_false,Refined.cA]
    constructor
    · linarith
    constructor <;> linarith
  | true =>
    rw [earn,ite_eq_left rfl]
    exact ⟨h0,h2,by linarith only [h1,
      mul_le_mul_of_nonneg_right (fee_tight true hr hj (hjk.trans hk')).2 hj]⟩

theorem calibration (p : Bool) (k j : ℕ) (hk : 1 ≤ k) (hjk : j ≤ k) (hk' : k ≤ 6)
    (hr : 0 ≤ r) (hr' : r ≤ edgeMax) (hn : ν = 1 ∨ ν = 2) :
    Admission ((j:ℝ)/k) (fee p r j) (fee p r j * ν * k * r^2)
      (earn p k j*r^2) (earn p k j/(ν*k)) := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk6 : (k:ℝ) ≤ 6 := by exact_mod_cast hk'
  have hjk' : (j:ℝ) ≤ k := by exact_mod_cast hjk
  have hj0 : (0:ℝ) ≤ j := by positivity
  have hk0 : (0:ℝ) < k := by linarith
  have hrv := pow_le_pow_left₀ hr hr' 2
  have hn0 : 0 ≤ ν := by rcases hn with rfl|rfl <;> norm_num
  have hn2 : ν ≤ 2 := by rcases hn with rfl|rfl <;> norm_num
  obtain ⟨hf,hf'⟩ := fee_bounds p hr' hj0 (hjk'.trans hk6)
  obtain ⟨hb,hb',ha⟩ := earn_bounds p hk1 hk6 hj0 hjk' hr'
  have he : earn p k j*r^2 ≤ 49/2000 := by
    refine (mul_le_mul (hb'.trans (mul_le_mul_of_nonneg_left hk6 (by norm_num))) hrv
      (sq_nonneg _) (by norm_num)).trans ?_
    norm_num [edgeMax]
  refine ⟨hf,hf',?_,mul_nonneg hb (sq_nonneg _),he,?_⟩
  · have hl := mul_le_mul (mul_le_mul hf' hn2 hn0 (by norm_num)) hk6 hk0.le (by norm_num)
    exact (mul_le_mul hl hrv (sq_nonneg _) (by norm_num)).trans (by norm_num [edgeMax])
  rcases hn with rfl|rfl
  · rw [one_mul,mul_one]
    right
    have hd := (div_le_iff₀ hk0).mpr hb'
    refine ⟨?_,?_⟩
    · have hs := (div_le_iff₀ hk0).mpr ha
      convert hs using 1; ring
    by_cases h : p = true ∧ (j:ℝ) ≠ 0
    · rcases h with ⟨rfl,hj⟩
      simp only [fee,ne_eq,hj,not_false_eq_true,and_self,ite_true,earn]
      exact ⟨_,_,_,test_face k j (Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hj))
        hjk hk' hr hr'⟩
    rw [fee,ite_eq_right h,zero_mul,zero_mul]
    exact ⟨_,_,_,test_zero (by positivity) ((div_le_one hk0).mpr hjk') he hd⟩
  left
  exact (div_le_iff₀ (by positivity : 0 < 2*(k:ℝ))).mpr (by linarith only [hb',hk0])

end Mott.Gas
