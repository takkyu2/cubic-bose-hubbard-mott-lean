module

public import BH.LocalDensity

/-!
# Heat kernels, box coverage and spatial supply
-/

@[expose] public section
noncomputable section

/-!
## The line walk, its Poisson representation and sharp ratio bounds
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

def poisson (t : ℝ) (n : ℕ) := Real.exp (-t) * (t^n / n.factorial)

def incrementLaw (t : ℝ) (z : ℕ × ℕ) := poisson t z.1 * poisson t z.2

def gap (z : ℕ × ℕ) : ℤ := (z.1:ℤ) - z.2

def skellam (t : ℝ) (n : ℕ) := ∑' k : ℕ, poisson t (k+n) * poisson t k

theorem poisson_sum (t : ℝ) : HasSum (poisson t) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp t).mul_left (Real.exp (-t))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  exact h

variable {t : ℝ}

theorem poisson_nn (ht : 0 ≤ t) (k : ℕ) : 0 ≤ poisson t k := by
  unfold poisson
  positivity

theorem poisson_pos (ht : 0 < t) (k : ℕ) : 0 < poisson t k := by
  unfold poisson
  positivity

theorem poisson_step (t : ℝ) (k : ℕ) :
    (k+1:ℝ)*poisson t (k+1) = t*poisson t k := by
  rw [poisson,poisson,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
  have hp := Nat.factorial_pos k
  field_simp

theorem incrementLaw_sum (ht : 0 ≤ t) : HasSum (incrementLaw t) 1 := by
  have h := poisson_sum t
  have hn : 0 ≤ poisson t := poisson_nn ht
  unfold incrementLaw
  simpa only [one_mul] using h.mul h (h.summable.mul_of_nonneg h.summable hn hn)

theorem incrementLaw_nn (ht : 0 ≤ t) (z : ℕ × ℕ) : 0 ≤ incrementLaw t z :=
  mul_nonneg (poisson_nn ht _) (poisson_nn ht _)

theorem skellam_sum (ht : 0 ≤ t) (n : ℕ) :
    HasSum (fun k => poisson t (k+n) * poisson t k) (skellam t n) :=
  ((incrementLaw_sum ht).summable.comp_injective
    (i := fun k => (k+n,k)) (fun _ _ h => (Prod.mk.inj h).2)).hasSum

theorem skellam_pos (ht : 0 < t) (n : ℕ) : 0 < skellam t n :=
  (skellam_sum ht.le n).summable.tsum_pos (fun _ => mul_nonneg (poisson_nn ht.le _) (poisson_nn ht.le _)) 0
    (mul_pos (poisson_pos ht _) (poisson_pos ht _))

theorem skellam_nn (ht : 0 ≤ t) (n : ℕ) : 0 ≤ skellam t n :=
  tsum_nonneg fun _ => mul_nonneg (poisson_nn ht _) (poisson_nn ht _)

def gapSlots (z : ℤ) : ℕ ≃ (gap ⁻¹' {z}) where
  toFun k := ⟨(k+z.toNat,k+(-z).toNat),show (↑(k+z.toNat:ℕ):ℤ)-↑(k+(-z).toNat:ℕ) = z by omega⟩
  invFun p := p.1.1-z.toNat
  left_inv k := Nat.add_sub_cancel _ _
  right_inv p := by
    rcases p with ⟨⟨a,b⟩,hp⟩
    change (a:ℤ)-b = z at hp
    apply Subtype.ext
    exact Prod.ext (show a-z.toNat+z.toNat=a by omega)
      (show a-z.toNat+(-z).toNat=b by omega)

theorem gap_mass (t : ℝ) (z : ℤ) :
    ∑' p : (gap ⁻¹' {z}), incrementLaw t p = skellam t z.natAbs := by
  rw [← (gapSlots z).tsum_eq,skellam]
  apply tsum_congr
  intro k
  change poisson t (k+z.toNat) * poisson t (k+(-z).toNat) = _
  rcases le_total 0 z with h|h
  · rw [show z.toNat = z.natAbs by omega,show (-z).toNat=0 by omega,Nat.add_zero]
  · rw [show (-z).toNat = z.natAbs by omega,show z.toNat=0 by omega,Nat.add_zero,mul_comm]

theorem skellam_total {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun z : ℤ => skellam t z.natAbs) 1 := by
  simpa only [gap_mass] using (incrementLaw_sum ht).tsum_fiberwise gap

theorem skellam_step {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (n+1:ℝ)*skellam t (n+1) + t*skellam t (n+2) = t*skellam t n := by
  let f := fun k : ℕ => (k:ℝ)*(poisson t (k+(n+1))*poisson t k)
  have hh : HasSum f (t*skellam t (n+2)) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [sum_range_one,show f 0 = 0 by simp [f],sub_zero]
    apply HasSum.congr_fun ((skellam_sum ht (n+2)).mul_left t)
    intro k
    unfold f
    rw [Nat.cast_add_one,show k+1+(n+1) = k+(n+2) by omega]
    linarith only [congrArg (fun x => poisson t (k+(n+2))*x) (poisson_step t k)]
  refine HasSum.unique (HasSum.add ((skellam_sum ht (n+1)).mul_left _) hh) ?_
  apply HasSum.congr_fun ((skellam_sum ht n).mul_left _)
  intro k
  unfold f
  have h := congrArg (fun x => x * poisson t k) (poisson_step t (k+n))
  rw [Nat.cast_add,add_assoc k n 1] at h
  linarith only [h]

def stepRatio (t : ℝ) (n : ℕ) := Real.exp (-Real.arsinh (n/(2*t)))

theorem stepRatio_pos (t : ℝ) (n : ℕ) : 0 < stepRatio t n := Real.exp_pos _

theorem stepRatio_eq (t : ℝ) (n : ℕ) :
    stepRatio t n = Real.sqrt (1+(n/(2*t))^2) - n/(2*t) := by
  have hh := Real.sinh_arsinh (n/(2*t))
  rw [Real.sinh_eq,Real.exp_arsinh] at hh
  unfold stepRatio
  linarith only [hh]

theorem stepRatio_mul (ht : 0 < t) (n : ℕ) :
    (n+t*stepRatio t n)*stepRatio t n = t := by
  have hh := Real.sinh_arsinh (n/(2*t))
  rw [Real.sinh_eq,div_eq_div_iff (by norm_num) (by positivity)] at hh
  rw [stepRatio]
  have he := Real.exp_add (Real.arsinh (n/(2*t))) (-Real.arsinh (n/(2*t)))
  rw [add_neg_cancel,Real.exp_zero] at he
  linarith only [congrArg (fun x => x*Real.exp (-Real.arsinh (n/(2*t)))) hh,
    congrArg (fun x => x*t) he]

theorem stepRatio_lip (ht : 0 < t) (n : ℕ) :
    t*stepRatio t n ≤ t*stepRatio t (n+2)+1 := by
  rw [stepRatio_eq,stepRatio_eq,Nat.cast_add,Nat.cast_ofNat]
  have hh := Real.sqrt_le_sqrt (add_le_add_right
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (show (n:ℝ) ≤ n+2 by linarith) (show 0 ≤ 2*t by positivity)) 2)
    1)
  have he (x : ℝ) : t*(x/(2*t)) = x/2 := by field_simp
  linarith only [he n,he (n+2),mul_le_mul_of_nonneg_left hh ht.le]

theorem stepRatio_far (ht : 0 < t) {n : ℕ} (hn : t^2 ≤ n) :
    t*stepRatio t n ≤ 1 := by
  have hh := stepRatio_mul ht n
  have hp := stepRatio_pos t n
  have he : n*stepRatio t n ≤ t := by linarith only [hh,mul_nonneg ht.le (sq_nonneg (stepRatio t n))]
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,mul_le_mul_of_nonneg_right hn hp.le]

theorem skellam_high (ht : 0 < t) (n : ℕ)
    (h : t*stepRatio t n * skellam t (n+1) ≤ skellam t (n+1) + t*skellam t (n+2)) :
    skellam t (n+1) ≤ stepRatio t n * skellam t n := by
  have hu := skellam_step ht.le n
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+t*stepRatio t n from by
    have := stepRatio_pos t n
    positivity)
  linarith only [h,hu,congrArg (fun x => x*skellam t n) (stepRatio_mul ht n)]

theorem skellam_low (ht : 0 < t) (n : ℕ)
    (h : skellam t (n+2) ≤ stepRatio t (n+1)*skellam t (n+1)) :
    stepRatio t (n+1)*skellam t n ≤ skellam t (n+1) := by
  have hh := stepRatio_mul ht (n+1)
  rw [Nat.cast_add_one] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1+t*stepRatio t (n+1) from by
    have := stepRatio_pos t (n+1)
    positivity)
  linarith only [mul_le_mul_of_nonneg_left h ht.le,skellam_step ht.le n,
    congrArg (fun x => x*skellam t n) hh]

theorem skellam_ratios (ht : 0 < t) (n : ℕ) :
    stepRatio t (n+1)*skellam t n ≤ skellam t (n+1) ∧
    skellam t (n+1) ≤ stepRatio t n * skellam t n := by
  have hf (k : ℕ) (hk : t^2 ≤ k) : skellam t (k+1) ≤ stepRatio t k * skellam t k := by
    apply skellam_high ht
    apply le_add_of_le_of_nonneg _ (mul_nonneg ht.le (skellam_nn ht.le _))
    exact mul_le_of_le_one_left (skellam_nn ht.le _) (stepRatio_far ht hk)
  obtain ⟨k,hk⟩ := exists_nat_gt (t^2+n)
  have hn : n ≤ k := by exact_mod_cast (by linarith [sq_nonneg t] : (n:ℝ) ≤ k)
  have hu : t^2 ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) n]
  clear hk
  induction hn using Nat.decreasingInduction with
  | self =>
    exact ⟨skellam_low ht _ (hf _ (by rw [Nat.cast_add_one]; linarith)),hf k hu⟩
  | of_succ m _ ih =>
    refine ⟨skellam_low ht m ih.2,skellam_high ht m ?_⟩
    linarith only [mul_le_mul_of_nonneg_right (stepRatio_lip ht m) (skellam_nn ht.le (m+1)),
      mul_le_mul_of_nonneg_left ih.1 ht.le]

end BH

end

/-!
## Discrete Gaussian envelopes from a continued fraction
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

theorem asinh_top {x : ℝ} (hx : 0 ≤ x) : Real.arsinh x ≤ x := by
  have hh := rate_cap (b := 1) hx (fun z => Real.hasDerivAt_arsinh z)
    (fun t _ => inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
      (le_add_of_nonneg_right (sq_nonneg t))))
  simpa using hh

theorem asinh_bottom {x b : ℝ} (hx : 0 ≤ x)
    (ht : b^2*(1+x^2) ≤ 1) : b*x ≤ Real.arsinh x := by
  have hh (z : ℝ) (hz : z ∈ Set.Icc 0 x) : -(Real.sqrt (1+z^2))⁻¹ ≤ -b := by
    rw [neg_le_neg_iff,← one_div,le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt (by positivity),one_pow]
    linarith only [ht,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 2) (sq_nonneg b)]
  have hu := rate_cap hx (fun z => (Real.hasDerivAt_arsinh z).neg) hh
  simp only [Pi.neg_apply,Real.arsinh_zero] at hu
  linarith only [hu]

variable {t : ℝ}

theorem stepRatio_le_one (ht : 0 < t) (n : ℕ) : stepRatio t n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.arsinh_nonneg_iff.mpr (by positivity)))

theorem skellam_decr (ht : 0 < t) : Antitone (skellam t) :=
  antitone_nat_of_succ_le fun n => (skellam_ratios ht n).2.trans
    (mul_le_of_le_one_left (skellam_nn ht.le _) (stepRatio_le_one ht n))

theorem skellam_min (ht : 0 < t) (n : ℕ) :
    skellam t 0 * Real.exp (-(n:ℝ)*(n+1)/(4*t)) ≤ skellam t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : -(n+1:ℝ)*(n+1+1)/(4*t) = -(n+1)/(2*t) + (-(n:ℝ)*(n+1)/(4*t)) := by
      field_simp
      ring
    rw [Nat.cast_add_one,he,Real.exp_add,mul_left_comm]
    apply le_trans _ (skellam_ratios ht n).1
    apply mul_le_mul _ ih (mul_nonneg (skellam_nn ht.le _) (Real.exp_pos _).le)
      (stepRatio_pos _ _).le
    rw [stepRatio,Nat.cast_add_one,neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg (asinh_top (by positivity)))

theorem skellam_max (ht : 0 < t) {n : ℕ} {b : ℝ}
    (hb : b^2*(1+(n/(2*t))^2) ≤ 1) :
    skellam t n ≤ skellam t 0 * Real.exp (-b*n*(n-1)/(4*t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : b^2*(1+(n/(2*t))^2) ≤ 1 := by
      apply le_trans _ hb
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg b)
      exact add_le_add_right (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by simp) (by positivity)) _) _
    have he : -b*(n+1:ℝ)*(n+1-1)/(4*t) = -(b*(n/(2*t)))+(-b*n*(n-1)/(4*t)) := by
      field_simp
      ring
    rw [Nat.cast_add_one,he,Real.exp_add,mul_left_comm]
    apply (skellam_ratios ht n).2.trans
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (asinh_bottom (by positivity) h))) (ih h)
      (skellam_nn ht.le _) (Real.exp_pos _).le

theorem skellam_exponential (ht : 0 < t) {u a : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hw : a ≤ Real.arsinh u) (n : ℕ) :
    skellam t n ≤ skellam t 0 * Real.exp ((2*u*t+1-n)*a) := by
  induction n with
  | zero =>
    exact le_mul_of_one_le_right (skellam_nn ht.le _) (Real.one_le_exp_iff.mpr
      (by rw [Nat.cast_zero,sub_zero]; positivity))
  | succ n ih =>
    rcases le_total (n:ℝ) (2*u*t) with hn|hn
    · apply (skellam_decr ht (Nat.zero_le _)).trans
      exact le_mul_of_one_le_right (skellam_nn ht.le _) (Real.one_le_exp_iff.mpr
        (mul_nonneg (by rw [Nat.cast_add_one]; linarith) ha))
    have hs : stepRatio t n ≤ Real.exp (-a) :=
      Real.exp_le_exp.mpr (neg_le_neg (hw.trans (Real.arsinh_le_arsinh.mpr
        ((le_div_iff₀ (by positivity)).mpr (by linarith only [hn])))))
    apply (skellam_ratios ht n).2.trans
    apply (mul_le_mul hs ih (skellam_nn ht.le _) (Real.exp_pos _).le).trans
    rw [mul_left_comm,← Real.exp_add,Nat.cast_add_one]
    exact le_of_eq (by congr 2; ring)

theorem skellam_exponential' (ht : 0 < t) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/2) (n : ℕ) :
    skellam t n ≤ skellam t 0 * Real.exp ((4*a*t+1-n)*a) := by
  have hs := asinh_bottom (x := 2*a) (b := 1/2) (by positivity) (by nlinarith)
  rw [show (4:ℝ)*a = 2*(2*a) by ring]
  exact skellam_exponential ht ha (by positivity) (by linarith) _

def curve (b : ℝ) (n : ℕ) := Real.exp (-b*n^2)

theorem curve_sum {b : ℝ} (hb : 0 < b) : Summable (curve b) := by
  apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _
    (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hb))
  intro n
  apply Real.exp_le_exp.mpr
  have hh : (n:ℝ) ≤ n^2 := by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  linarith only [mul_le_mul_of_nonneg_left hh hb.le]

theorem curve_gaussian {b : ℝ} (hb : 0 < b) :
    Real.sqrt (Real.pi / b)/2 ≤ ∑' n, curve b n ∧
    (∑' n, curve b n) ≤ 1+Real.sqrt (Real.pi / b)/2 := by
  have hm : AntitoneOn (fun x : ℝ => Real.exp (-b*x^2)) (Set.Ici 0) := by
    intro x hx y _ he
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx he _)
      (neg_nonpos.mpr hb.le))
  have hh := hm.integral_le_tsum (curve_sum hb) (fun _ _ => (Real.exp_pos _).le)
  have ht := hm.tsum_le_integral (integrable_exp_neg_mul_sq hb).integrableOn
    (fun _ _ => (Real.exp_pos _).le)
  rw [integral_gaussian_Ioi] at hh ht
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,Real.exp_zero] at ht
  exact ⟨hh,ht⟩

theorem even_sum {f : ℕ → ℝ} {a : ℝ}
    (hf : HasSum (fun z : ℤ => f z.natAbs) a) :
    HasSum f ((a+f 0)/2) := by
  have hs : Summable f := hf.summable.comp_injective Int.ofNat_injective
  have hg := (hasSum_nat_add_iff' 1).mpr hs.hasSum
  simp only [Finset.sum_range_one] at hg
  have ht : (fun x : ℤ => Int.rec f (fun n => f (n+1)) x) = (fun z => f z.natAbs) := by
    funext x
    cases x <;> rfl
  have hx := hs.hasSum.int_rec hg
  rw [ht] at hx
  exact hs.hasSum_iff.mpr (by linarith only [hf.unique hx])

theorem central_upper {t : ℝ} (ht : 0 < t) :
    (Real.sqrt (4*Real.pi*t)-3)*skellam t 0 ≤ 1 := by
  let b := 1/(4*t)
  have hb : 0 < b := by unfold b; positivity
  have hh := even_sum (skellam_total ht.le)
  have hs := (hasSum_nat_add_iff' 1).mpr (curve_sum hb).hasSum
  rw [sum_range_one,show curve b 0 = 1 by simp [curve]] at hs
  have he (n : ℕ) : skellam t 0 * curve b (n+1) ≤ skellam t n := by
    apply le_trans _ (skellam_min ht _)
    apply mul_le_mul_of_nonneg_left _ (skellam_nn ht.le _)
    rw [curve,Real.exp_le_exp,Nat.cast_add_one]
    unfold b
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx := hasSum_le he (hs.mul_left _) hh
  have hg := (curve_gaussian hb).1
  rw [show Real.pi/b = 4*Real.pi*t by unfold b; field_simp] at hg
  linarith only [hx,mul_le_mul_of_nonneg_right hg (skellam_nn ht.le 0)]

end BH

end

/-!
## Normalizing the Gaussian comparison and controlling its remainder
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

theorem exp_inv_gap {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + 1/x := by
  have hh : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hh),Real.exp_neg]
  have ht := Real.exp_pos x
  field_simp
  linarith only [Real.add_one_le_exp x]

theorem exp_nat_lower (n : ℕ) : 2^n ≤ Real.exp n := by
  rw [← mul_one (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _

theorem tiny_tail :
    Real.exp (-15) * (1 - Real.exp (-1/1250))⁻¹ ≤ 1 := by
  have ht := exp_inv_gap (x := 1/1250) (by norm_num)
  rw [neg_div,Real.exp_neg 15,inv_mul_le_iff₀ (Real.exp_pos _)]
  have hh := exp_nat_lower 15
  norm_num at hh
  linarith only [ht,hh]

theorem skellam_far {t : ℝ} (ht : 250000 ≤ t) (n : ℕ) :
    skellam t (n+1) ≤ skellam t 0 *
      (curve ((4999/5000)/(4*t)) n + Real.exp (-15) * Real.exp (-1/1250)^n) := by
  have hp : 0 < t := by linarith
  rw [mul_add]
  rcases le_total ((n:ℝ)+1) (t/25) with hn|hn
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (skellam_nn hp.le 0) (by positivity))
    have ha : ((n+1:ℕ):ℝ)/(2*t) ≤ 1/50 := by
      rw [div_le_iff₀ (by positivity),Nat.cast_add_one]
      linarith
    have he : (4999/5000:ℝ)^2*(1+(((n+1:ℕ):ℝ)/(2*t))^2) ≤ 1 := by
      linarith only [pow_le_pow_left₀ (by positivity) ha 2]
    apply (skellam_max hp he).trans
    apply mul_le_mul_of_nonneg_left _ (skellam_nn hp.le 0)
    rw [curve,Real.exp_le_exp,Nat.cast_add_one]
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · apply le_add_of_nonneg_of_le (mul_nonneg (skellam_nn hp.le _) (Real.exp_pos _).le)
    apply (skellam_exponential' hp (a := 1/250) (by norm_num) (by norm_num) (n+1)).trans
    apply mul_le_mul_of_nonneg_left _ (skellam_nn hp.le 0)
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_add_one]
    linarith

theorem central_lower {t : ℝ} (ht : 250000 ≤ t) :
    1 ≤ (Real.sqrt (4*Real.pi*t/(4999/5000))+5)*skellam t 0 := by
  have hp : 0 < t := by linarith
  let b := (4999/5000)/(4*t)
  have hb : 0 < b := by unfold b; positivity
  have hh := (hasSum_nat_add_iff' 1).mpr (even_sum (skellam_total hp.le))
  rw [sum_range_one] at hh
  have hs := hasSum_geometric_of_lt_one (Real.exp_pos (-1/1250)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))
  have hx := hasSum_le (skellam_far ht) hh (((curve_sum hb).hasSum.add
    (hs.mul_left (Real.exp (-15)))).mul_left (skellam t 0))
  have hg := (curve_gaussian hb).2
  rw [show Real.pi/b = 4*Real.pi*t/(4999/5000) by unfold b; field_simp] at hg
  linarith only [hx,mul_le_mul_of_nonneg_right hg (skellam_nn hp.le 0),
    mul_le_mul_of_nonneg_left tiny_tail (skellam_nn hp.le 0)]

theorem central_band {t : ℝ} (ht : 250000 ≤ t) :
    281/1000 ≤ skellam t 0 * Real.sqrt t ∧ skellam t 0 * Real.sqrt t ≤ 283/1000 := by
  have hp : 0 < t := by linarith
  have hv : 500 ≤ Real.sqrt t := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith only [ht])
  have hh : Real.sqrt (4*Real.pi*t/(4999/5000)) ≤ 3546/1000 * Real.sqrt t := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hp.le]
    exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_d20.le hp.le,hp]⟩
  have hu : 3544/1000*Real.sqrt t ≤ Real.sqrt (4*Real.pi*t) := by
    rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt hp.le]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d20.le hp.le,hp]
  have hs := skellam_nn hp.le 0
  constructor
  · linarith only [central_lower ht,mul_le_mul_of_nonneg_right hh hs,
      mul_le_mul_of_nonneg_right hv hs]
  · linarith only [central_upper hp,mul_le_mul_of_nonneg_right hu hs,
      mul_le_mul_of_nonneg_right hv hs]

theorem central_one {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : skellam t n ≤ 1 := by
  have h := skellam_total ht
  simpa using (h.summable.le_tsum (n:ℤ) (fun z _ => skellam_nn ht z.natAbs)).trans_eq h.tsum_eq

theorem central_all {t : ℝ} (ht : 0 < t) (n : ℕ) :
    skellam t n * Real.sqrt (1+t) ≤ 2 := by
  rcases le_total t 3 with h|h
  · exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (central_one ht.le n)).trans
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  have hv : 3+Real.sqrt (1+t) ≤ Real.sqrt (4*Real.pi*t) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d20.le ht.le,h,
      Real.sq_sqrt (by positivity : 0 ≤ 1+t),sq_nonneg (Real.sqrt (1+t)-2)]
  apply (mul_le_mul_of_nonneg_right (skellam_decr ht (Nat.zero_le n)) (Real.sqrt_nonneg _)).trans
  linarith only [central_upper ht,mul_le_mul_of_nonneg_right hv (skellam_nn ht.le 0)]

end BH

end

/-!
## Poisson clocks and exact periodization on the cubic torus
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

open NormedSpace
open scoped Matrix.Norms.L2Operator

def slide (a : Site L) : Orb L := Matrix.of fun x y => if x+a = y then 1 else 0

theorem slide_zero (L : ℕ) : slide (0 : Site L) = 1 := by
  ext x y
  simp [slide,Matrix.one_apply]

theorem slide_add (a b : Site L) : slide a * slide b = slide (a+b) := by
  ext x y
  simp only [slide,Matrix.mul_apply,of_apply,ite_mul,zero_mul,one_mul,sum_ite_eq,
    mem_univ,ite_true,add_assoc]

theorem slide_pow (a : Site L) (n : ℕ) : slide a ^ n = slide (n • a) := by
  induction n with
  | zero => rw [pow_zero,zero_smul,slide_zero]
  | succ n ih => rw [pow_succ,ih,slide_add,add_smul,one_smul]

def turn (a : Site L) := slide a - 1

theorem turn_comm (a b : Site L) : Commute (turn a) (turn b) :=
  Commute.sub_left (Commute.sub_right (show Commute (slide a) (slide b) from by
    rw [Commute,SemiconjBy,slide_add,slide_add,add_comm]) (Commute.one_right _)) (Commute.one_left _)

def roll (a : Site L) (t : ℝ) := exp (t • turn a)

theorem roll_sum (a x y : Site L) (t : ℝ) :
    HasSum (fun n => poisson t n * slide (n • a) x y) (roll a t x y) := by
  have hs := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • slide a)).mapL
    (entryLinearMap ℝ ℝ x y).toContinuousLinearMap
  rw [roll,turn,smul_sub,sub_eq_add_neg,← neg_smul,scalar_shift,Matrix.smul_apply,smul_eq_mul]
  apply (hs.mul_left (Real.exp (-t))).congr_fun
  intro n
  change _ = Real.exp (-t) * ((n.factorial : ℝ)⁻¹ • (t • slide a)^n) x y
  rw [smul_pow,slide_pow,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,poisson,
    div_eq_mul_inv]
  ring

def stripe (a : Site L) := turn a + turn (-a)

theorem stripe_comm (a b : Site L) : Commute (stripe a) (stripe b) :=
  ((turn_comm a b).add_right (turn_comm a (-b))).add_left
    ((turn_comm (-a) b).add_right (turn_comm (-a) (-b)))

def rail (a : Site L) (t : ℝ) := exp (t • stripe a)

theorem rail_pair (a : Site L) (t : ℝ) : rail a t = roll a t * roll (-a) t := by
  rw [rail,stripe,smul_add,Matrix.exp_add_of_commute _ _ (((turn_comm _ _).smul_left _).smul_right _)]
  rfl

theorem positive_series_pair {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf' : ∀ i, 0 ≤ f i) (hg' : ∀ k, 0 ≤ g k) :
    HasSum (fun p : ι × κ => f p.1 * g p.2) (a*b) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf' hg')

theorem roll_nn {t : ℝ} (ht : 0 ≤ t) (u v w : Site L) (n : ℕ) :
    0 ≤ poisson t n * slide (n • u) v w := by
  apply mul_nonneg (poisson_nn ht _)
  rw [slide,of_apply]
  split <;> norm_num

theorem roll_pair_sum {t : ℝ} (ht : 0 ≤ t) (u v x z y : Site L) :
    HasSum (fun p : ℕ × ℕ =>
      (poisson t p.1 * slide (p.1 • u) x z) * (poisson t p.2 * slide (p.2 • v) z y))
      (roll u t x z * roll v t z y) :=
  @positive_series_pair ℕ ℕ (fun n => poisson t n * slide (n • u) x z)
    (fun n => poisson t n * slide (n • v) z y) (roll u t x z) (roll v t z y)
    (roll_sum u x z t) (roll_sum v z y t)
    (roll_nn ht u x z) (roll_nn ht v z y)

theorem rail_sum {t : ℝ} (ht : 0 ≤ t) (a x y : Site L) :
    HasSum (fun p => incrementLaw t p * slide (gap p • a) x y) (rail a t x y) := by
  have he := hasSum_sum (s := univ)
    (f := fun z (p : ℕ × ℕ) => (poisson t p.1 * slide (p.1 • a) x z) *
      (poisson t p.2 * slide (p.2 • (-a)) z y))
    (a := fun z => roll a t x z * roll (-a) t z y) (fun z _ => roll_pair_sum ht a (-a) x z y)
  rw [rail_pair,Matrix.mul_apply]
  refine he.congr_fun ?_
  intro p
  rw [gap,sub_smul,natCast_zsmul,natCast_zsmul,sub_eq_add_neg,← smul_neg,← slide_add,
    Matrix.mul_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [incrementLaw]
  exact mul_mul_mul_comm _ _ _ _

def periodic (L : ℕ) (t : ℝ) (z : Coord L) :=
  ∑' n : ℤ, if (n : Coord L) = z then skellam t n.natAbs else 0

variable {t : ℝ}

theorem periodic_sum (L : ℕ) (ht : 0 ≤ t) : ∑ z, periodic L t z = 1 := by
  have h := ((skellam_total ht).tsum_fiberwise (fun n : ℤ => (n : Coord L))).tsum_eq
  simpa only [tsum_fintype,_root_.tsum_subtype _ (fun n : ℤ => skellam t n.natAbs),Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,
    periodic] using h

theorem periodic_hasSum (ht : 0 ≤ t) (z : Coord L) :
    HasSum (fun n : ℤ => if (n : Coord L) = z then skellam t n.natAbs else 0) (periodic L t z) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ (skellam_total ht).summable
  · intro i
    split <;> simp [skellam_nn ht]
  · intro i
    split <;> simp [skellam_nn ht]

theorem periodic_lift (ht : 0 ≤ t) (n : ℤ) :
    skellam t n.natAbs ≤ periodic L t n := by
  have hh := periodic_hasSum ht (n : Coord L)
  have he := hh.summable.le_tsum n (fun i _ => by split <;> simp [skellam_nn ht])
  simpa only [ite_true] using he.trans_eq hh.tsum_eq

theorem periodic_pos (ht : 0 < t) (z : Coord L) :
    0 < periodic L t z := by
  have hh := (skellam_pos ht _).trans_le (periodic_lift (L := L) ht.le (z.val:ℤ))
  rwa [Int.cast_natCast,ZMod.natCast_zmod_val] at hh

theorem rail_int (ht : 0 ≤ t) (a x y : Site L) :
    HasSum (fun n : ℤ => skellam t n.natAbs * slide (n • a) x y) (rail a t x y) := by
  apply ((rail_sum ht a x y).tsum_fiberwise gap).congr_fun
  intro n
  rw [← gap_mass,← tsum_mul_right]
  apply tsum_congr
  intro p
  rw [show gap p = n from p.2]

theorem rail_step (ht : 0 ≤ t) (j : Axis) (x y : Site L) :
    rail (step L j) t x y = ∑ z, periodic L t z * slide (Pi.single j z) x y := by
  have h := (rail_int ht (step L j) x y).tsum_fiberwise (fun n : ℤ => (n : Coord L))
  rw [← h.tsum_eq,tsum_fintype]
  refine sum_congr rfl fun z _ => ?_
  have he (n : ℤ) : n • step L j = Pi.single j (n : Coord L) := by
    rw [step,← Pi.single_smul,zsmul_eq_mul,mul_one]
  rw [periodic,_root_.tsum_subtype _ (fun n : ℤ => skellam t n.natAbs * slide (n • step L j) x y),← tsum_mul_right]
  apply tsum_congr
  intro n
  simp only [Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,he]
  split_ifs with hn <;> simp [hn]

end BH

end

/-!
## Separation of coordinates and image sums
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem stripe_sum (L : ℕ) :
    -lap L = stripe (step L 0) + stripe (step L 1) + stripe (step L 2) := by
  ext x y
  simp only [lap,neighbors,Matrix.neg_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,of_apply,Axis,Fin.sum_univ_three,stripe,turn,slide,sub_eq_add_neg]
  ring

theorem walk_rail (L : ℕ) (t : ℝ) :
    walk L t = rail (step L 0) t * rail (step L 1) t * rail (step L 2) t := by
  rw [walk,thermal,neg_smul,← smul_neg,stripe_sum,smul_add,smul_add,
    Matrix.exp_add_of_commute _ _ ((((stripe_comm _ _).smul_left t).smul_right t).add_left
      (((stripe_comm _ _).smul_left t).smul_right t)),
    Matrix.exp_add_of_commute _ _ (((stripe_comm _ _).smul_left t).smul_right t)]
  rfl

theorem rail_vec {t : ℝ} (ht : 0 ≤ t) (j : Axis) (f : Landscape L) (x : Site L) :
    (rail (step L j) t *ᵥ f) x = ∑ z, periodic L t z * f (x + Pi.single j z) := by
  simp only [mulVec,dotProduct,rail_step ht,Finset.sum_mul]
  rw [sum_comm]
  simp [slide,ite_mul]

theorem three_eq (x y : Site L) (a b c : Coord L) :
    x + Pi.single 0 a + Pi.single 1 b + Pi.single 2 c = y ↔
      c = (y-x) 2 ∧ b = (y-x) 1 ∧ a = (y-x) 0 := by
  constructor
  · rintro rfl
    simp [Axis]
  · rintro ⟨rfl,rfl,rfl⟩
    funext j
    fin_cases j <;> simp [Axis]

theorem walk_product {t : ℝ} (ht : 0 ≤ t) (x y : Site L) :
    walk L t x y = ∏ j, periodic L t ((y-x) j) := by
  have he := congrArg (fun M : Orb L => (M *ᵥ Pi.single y (1:ℝ)) x) (walk_rail L t)
  simp only [← Matrix.mulVec_mulVec,rail_vec ht,Pi.single_apply,three_eq,ite_and,
    mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true] at he
  simp only [mulVec,dotProduct,Pi.single_apply,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true] at he
  simpa only [Axis,Fin.prod_univ_three,mul_assoc] using he

theorem periodic_series {t : ℝ} (ht : 0 ≤ t) (a : ℤ) :
    HasSum (fun k : ℤ => skellam t (a + ((L+3:ℕ):ℤ)*k).natAbs) (periodic L t a) := by
  let S := (fun n : ℤ => (n : Coord L)) ⁻¹' {(a : Coord L)}
  let e : ℤ ≃ S := {
    toFun := fun k => ⟨a + (↑(L+3:ℕ):ℤ) * k, show (↑(a+↑(L+3:ℕ)*k:ℤ) : Coord L) = a by
      rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero]⟩
    invFun := fun z => (z.1-a)/↑(L+3:ℕ)
    left_inv := by
      intro k
      change (a + ↑(L+3:ℕ)*k-a)/↑(L+3:ℕ) = k
      rw [add_comm,add_sub_cancel_right,Int.mul_ediv_cancel_left _ (by positivity)]
    right_inv := by
      intro z
      have h := (ZMod.intCast_eq_intCast_iff_dvd_sub a z.1 (L+3)).mp
        (show (z.1 : Coord L) = a from z.2).symm
      apply Subtype.ext
      change a + ↑(L+3:ℕ)*((z.1-a)/↑(L+3:ℕ)) = z.1
      rw [Int.mul_ediv_cancel' h]
      abel }
  have hs : Summable (fun n : S => skellam t n.1.natAbs) :=
    (skellam_total ht).summable.subtype _
  have he : (∑' n : S, skellam t n.1.natAbs) = periodic L t a := by
    rw [_root_.tsum_subtype S (fun n : ℤ => skellam t n.natAbs)]
    simp only [S,Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,periodic]
  exact e.hasSum_iff.mpr (hs.hasSum_iff.mpr he)

theorem walk_strict {t : ℝ} (ht : 0 < t) (x y : Site L) :
    0 < walk L t x y := by
  rw [walk_product ht.le]
  exact prod_pos fun _ _ => periodic_pos ht _

end BH

end

/-!
## Periodic images and the minimal lift
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem both_ends {f : ℤ → ℝ} {M : ℝ} (hf : HasSum f M) {b : ℕ → ℝ} {c : ℝ}
    (hc : HasSum b c) (h : ∀ n : ℤ, ∀ k : ℕ, n.natAbs = k+1 → f n ≤ b k) :
    M ≤ f 0 + 2*c := by
  let F : ℤ → ℝ := fun n => if n = 0 then f 0 else b (n.natAbs - 1)
  have hh : HasSum F ((f 0+c)+(f 0+c) - F 0) := by
    apply HasSum.of_nat_of_neg
    · apply HasSum.zero_add
      apply hc.congr_fun
      intro n
      unfold F
      rw [ite_eq_right (by omega)]
      congr 1
    · apply HasSum.zero_add
      apply hc.congr_fun
      intro n
      unfold F
      rw [ite_eq_right (by omega)]
      congr 1
  have hle := hasSum_le (f := f) (g := F) (fun n => by
    unfold F
    split_ifs with hn
    · simp [hn]
    · apply h
      omega) hf hh
  rw [show F 0 = f 0 by simp [F]] at hle
  linarith only [hle]

theorem image_dist (a n : ℤ) {k : ℕ} (ha : 2*a.natAbs ≤ L+3) (hn : n.natAbs = k+1) :
    (L+3:ℝ)*k+(L+3:ℝ)/2 ≤ (a + ((L+3:ℕ):ℤ)*n).natAbs := by
  have hh := Int.natAbs_sub_le (a + ((L+3:ℕ):ℤ)*n) a
  rw [add_sub_cancel_left,Int.natAbs_mul,Int.natAbs_natCast,hn,mul_add,mul_one] at hh
  have hc : 2*((L+3)*k)+(L+3) ≤ 2*(a + ((L+3:ℕ):ℤ)*n).natAbs := by omega
  have he : 2*((L+3:ℝ)*k)+(L+3) ≤ 2*(a + ((L+3:ℕ):ℤ)*n).natAbs := by exact_mod_cast hc
  linarith only [he]

theorem periodic_bound {h t : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (ht : 0 < t)
    (ht' : t ≤ 4*h^2) {a : ℤ} (ha : 2*a.natAbs ≤ L+3) :
    periodic L t a ≤ skellam t a.natAbs + skellam t 0 * Real.exp (-600) := by
  have hp : 0 < h := by linarith
  let b := skellam t 0 * Real.exp (-610)
  have hb : 0 ≤ b := mul_nonneg (skellam_nn ht.le 0) (Real.exp_pos _).le
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left b
  have hu := both_ends (periodic_series (L := L) ht.le a) hs
  have he (n : ℤ) (k : ℕ) (hn : n.natAbs = k+1) :
      skellam t (a + ((L+3:ℕ):ℤ)*n).natAbs ≤ b*(1/2)^k := by
    have hd := image_dist a n ha hn
    have hv := skellam_exponential' ht (a := 3/h) (by positivity)
      ((div_le_iff₀ hp).mpr (by linarith)) (a + ((L+3:ℕ):ℤ)*n).natAbs
    apply hv.trans
    have hc : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith only [Real.exp_one_gt_d9]
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hc k) hb)
    unfold b
    rw [← Real.exp_nat_mul,mul_assoc (skellam t 0),← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (skellam_nn ht.le _)
    apply Real.exp_le_exp.mpr
    field_simp
    linarith only [ht',mul_le_mul_of_nonneg_right hd hp.le,
      mul_le_mul_of_nonneg_right hl hp.le, mul_le_mul_of_nonneg_right hl
        (show 0 ≤ h*k by positivity),mul_le_mul_of_nonneg_right hh hp.le,
      show 0 ≤ (k:ℝ)*h^2 by positivity,hp]
  have hx := hu he
  rw [mul_zero,add_zero] at hx
  apply hx.trans
  rw [show (-600:ℝ) = -610+10 by norm_num,Real.exp_add,← mul_assoc (skellam t 0)]
  change _ ≤ _ + b*Real.exp 10
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 10) hb,hb]

def radius (a : Coord L) := a.valMinAbs.natAbs

theorem radius_bound (a : Coord L) : 2*radius a ≤ L+3 := by
  unfold radius
  have := ZMod.natAbs_valMinAbs_le a
  omega

theorem radius_cast (z : Coord L) : (z.valMinAbs : Coord L) = z :=
  ((ZMod.valMinAbs_spec z z.valMinAbs).mp rfl).1.symm

theorem radius_min (L : ℕ) (a : ℤ) : radius (a : Coord L) ≤ a.natAbs := by
  by_cases h : 2*a.natAbs < L+3
  · unfold radius
    rw [(ZMod.valMinAbs_spec _ _).mpr ⟨rfl,show a*2 ∈ Set.Ioc (-↑(L+3:ℕ)) ↑(L+3:ℕ) from by
      constructor <;> omega⟩]
  have := radius_bound (a : Coord L)
  omega

theorem radius_add (x y : Coord L) : radius (x+y) ≤ radius x + radius y := by
  have h := radius_min L (x.valMinAbs + y.valMinAbs)
  rw [Int.cast_add,radius_cast,radius_cast] at h
  exact h.trans (Int.natAbs_add_le _ _)

theorem radius_neg (x : Coord L) : radius (-x) = radius x := by
  have h (z : Coord L) : radius (-z) ≤ radius z := by
    have hh := radius_min L (-z.valMinAbs)
    rw [Int.cast_neg,radius_cast,Int.natAbs_neg] at hh
    exact hh
  exact le_antisymm (h _) (by simpa only [neg_neg] using h (-x))

theorem periodic_lower {t : ℝ} (ht : 0 ≤ t) (z : Coord L) :
    skellam t (radius z) ≤ periodic L t z := by
  simpa only [radius_cast,radius] using periodic_lift (L := L) ht z.valMinAbs

theorem periodic_upper {h t : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (ht : 0 < t)
    (ht' : t ≤ 4*h^2) (z : Coord L) :
    periodic L t z ≤ skellam t (radius z) + skellam t 0 * Real.exp (-600) := by
  simpa only [radius_cast,radius] using periodic_bound hh hl ht ht' (radius_bound z)

theorem periodic_all {h t : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (ht : 0 < t)
    (ht' : t ≤ 4*h^2) (z : Coord L) :
    periodic L t z ≤ 10001/10000 * skellam t 0 := by
  apply (periodic_upper hh hl ht ht' z).trans
  have he : Real.exp (-600) ≤ 1/10000 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    apply le_trans _ (Real.exp_le_exp.mpr (by norm_num : ((14:ℕ):ℝ) ≤ 600))
    exact le_trans (by norm_num) (exp_nat_lower 14)
  linarith only [skellam_decr ht (Nat.zero_le (radius z)),
    mul_le_mul_of_nonneg_left he (skellam_nn ht.le 0)]

end BH

end

/-!
## A lower bound for the contribution of the smoothed donor
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem period_sparse (L : ℕ) {t : ℝ} (ht : 0 < t) :
    periodic L t 0 ≤ skellam t 0 + 2/(L+3:ℝ) := by
  let e := (Nat.divModEquiv (L+3)).symm
  have hs := even_sum (skellam_total ht.le)
  have hs' := e.hasSum_iff.mpr hs
  have hm := hs'.prod_fiberwise (fun k => hasSum_fintype
    (fun i : Fin (L+3) => skellam t (e (k,i))))
  have he := both_ends (periodic_series (L := L) ht.le 0) (hm.div_const (L+3:ℝ))
  have hh (n : ℤ) (k : ℕ) (hn : n.natAbs = k+1) :
      skellam t (0+((L+3:ℕ):ℤ)*n).natAbs ≤
        (∑ i : Fin (L+3), skellam t (e (k,i))) / (L+3:ℝ) := by
    rw [le_div_iff₀ (by positivity),zero_add,Int.natAbs_mul,Int.natAbs_natCast,hn]
    have hk := sum_le_sum (s := univ) (f := fun _ : Fin (L+3) =>
      skellam t ((L+3)*(k+1))) (g := fun i => skellam t (e (k,i))) fun i _ =>
        skellam_decr ht (by
          simp only [e,Nat.divModEquiv_symm_apply,mul_add,mul_one,Nat.mul_comm (L+3) k]
          omega)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,
      mul_comm] at hk
    exact hk
  have hh' := he hh
  simp only [Int.cast_zero,mul_zero,zero_add,Int.natAbs_zero] at hh'
  apply hh'.trans
  apply add_le_add_right
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
  linarith only [le_hasSum hs 0 (fun i _ => skellam_nn ht.le i)]

def reservoirTime (h : ℝ) := 121*h^2

theorem center_scaled {h t b : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (hb : 1 ≤ b)
    (ht : (b*h)^2 ≤ t) (x : Site L) :
    walk L t x x * h^3 ≤ (283/1000/b+1/256)^3 := by
  have hh' : 0 < h := by linarith
  have hp : 0 < b := by linarith
  have hv : 5000 ≤ b*h := by linarith only [hh,mul_le_mul_of_nonneg_right hb hh'.le]
  have ht' : 250000 ≤ t := by nlinarith only [hv,ht]
  have hp' : 0 < t := by linarith
  have hm := (Real.le_sqrt (by positivity : 0 ≤ b*h) hp'.le).mpr ht
  have hu : skellam t 0 * h ≤ 283/1000/b :=
    (le_div_iff₀ hp).mpr (by linarith only [(central_band ht').2,
      mul_le_mul_of_nonneg_left hm (skellam_nn hp'.le 0)])
  have hr : 2/(L+3:ℝ)*h ≤ 1/256 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hl]
  rw [walk_product hp'.le,sub_self]
  simp only [Pi.zero_apply,prod_const,card_univ,Fintype.card_fin,← mul_pow]
  apply pow_le_pow_left₀ (mul_pos (periodic_pos hp' _) hh').le
  linarith only [hu,hr,mul_le_mul_of_nonneg_right (period_sparse L hp') hh'.le]

theorem reservoir_trace {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) :
    (walk L (reservoirTime h)).trace * h^3 ≤ volume L / 30000 ∧
    total (lap L) (reservoirTime h / 2) * h^3 ≤ volume L / 10000 := by
  have hh' : 0 < h := by linarith
  have he (t b d : ℝ) (hb : 1 ≤ b) (ht : (b*h)^2 ≤ t) (hd : (283/1000/b+1/256)^3 ≤ 1/d) :
      (walk L t).trace * h^3 ≤ volume L / d := by
    rw [trace,sum_mul]
    apply le_trans (sum_le_sum fun x _ => (center_scaled hh hl hb ht x).trans hd)
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact le_rfl
  exact ⟨he _ 11 _ (by norm_num) (by unfold reservoirTime;exact le_of_eq (by ring)) (by norm_num),
    he _ (77/10) _ (by norm_num)
      (by unfold reservoirTime; linarith only [sq_nonneg h]) (by norm_num)⟩

theorem Scale.faint_energy {g h β : ℝ} (s : Scale L N g h) (hβ : h^2 ≤ β)
    (w : Landscape L) (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, w x ≤ g * rho L N / 10^6) :
    reservoirTime h * meanK N g β w ≤ N/1000 := by
  have hp := (pow_pos s.pos 2).trans_le hβ
  have hu := s.ext_upper hβ w
  have ht := ext_trial N g hp w
  have hf : rho L N * ∑ x, w x ≤ g * rho L N * N / 10^6 := by
    apply (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hw' x) s.ρ.le).trans
    rw [sum_const, card_univ, nsmul_eq_mul]
    change rho L N * (volume L * _) ≤ _
    rw [← mul_assoc, rho_volume]
    exact le_of_eq (by ring)
  have hk := s.ext_lower β w
  have ht0 := testAvg_nonneg N g hp.le w (countW w) (countW_nonneg hw)
  have he : errorScale L N g ≤ (g * rho L N * N) / 2^26 := by
    unfold errorScale
    linarith only [mul_le_mul_of_nonneg_right s.small
      (mul_nonneg (mul_pos s.coupling s.ρ).le (Nat.cast_nonneg (α := ℝ) N))]
  have hx : meanK N g β w ≤ 82/10^7 * (g*rho L N)*N := by
    linarith only [hu,ht,hf,hk,ht0,he,mul_nonneg (mul_pos s.coupling s.ρ).le
      (Nat.cast_nonneg (α := ℝ) N)]
  unfold reservoirTime
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg h),congrArg (· * (N:ℝ)) s.identity,
    Nat.cast_nonneg (α := ℝ) N]

theorem diagonal_body (N : ℕ) {g β : ℝ} (_hg : 0 ≤ g) (hb : 0 ≤ β)
    (w : Landscape L) (hw : ∀ x, 0 ≤ w x) :
    2*g*testAvg g β w (@pairs L (N+1)) ≤ ∑ x, bodyRate N g β w x x := by
  have he (x : Site L) :
      (lap L *ᵥ occupationMean (N+1) g β w) x / 2 + g * contactMean (N+1) g β w x ≤
       bodyRate N g β w x x := by
    rw [bodyRate,siteCost_eq,siteCost]
    have hp := sum_nonneg (s := univ) fun j _ => add_nonneg
      (spread_pos (N+1) g β w x (x+step L j)) (spread_pos (N+1) g β w x (x-step L j))
    linarith only [hp,mul_nonneg (hw x) (occupationMean_pos (N+1) g hb w x)]
  apply le_trans _ (sum_le_sum fun x _ => he x)
  rw [sum_add_distrib,← sum_div,lap_vanish, ← mul_sum,contactMean_sum]
  exact le_of_eq (by ring)

theorem Scale.reservoir_rate {g h β : ℝ} (s : Scale L (N+1) g h)
    (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (w : Landscape L) (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, w x ≤ g*rho L (N+1)/10^6) :
    996/1000*(g*rho L (N+1))*(N+1:ℕ) ≤
      blockSum (walk L (reservoirTime h)) (bodyRate N g β w) := by
  have ht : h^2 ≤ β := by linarith only [hb,sq_nonneg h]
  have hβ := (pow_pos s.pos 2).trans_le ht
  have hu := mul_pos s.coupling s.ρ
  have hh' : 0 ≤ reservoirTime h := by unfold reservoirTime; positivity
  have h₁ := s.smooth_rate hl hb w hw
    (fun x => by rw [abs_of_nonneg (hw x)];linarith only [hw' x,hu]) hh'
  have h₂ := s.faint_energy ht w hw hw'
  have h₃ := s.positive_contact (by linarith only [hl,s.pos]) ht w hw
    (fun x => by linarith only [hw' x,hu])
  have h₄ := diagonal_body N s.coupling.le hβ.le w hw
  linarith only [h₁,h₃,h₄,mul_le_mul_of_nonneg_left h₂ hu.le,
    mul_nonneg hu.le (Nat.cast_nonneg (α := ℝ) (N+1))]

theorem reservoir_diag (L : ℕ) (t : ℝ) (f : Landscape L) :
    ∑ x, walk L t x x * f x = (walk L t).trace / volume L * ∑ x, f x := by
  have he (x : Site L) : walk L t x x = walk L t 0 0 := by simpa using walk_shift t 0 0 x
  simp only [he,← mul_sum,trace,diag_apply,sum_const,card_univ,nsmul_eq_mul]
  change _ = volume L * _ / volume L * _
  rw [mul_div_cancel_left₀ _ (volume_pos _).ne']

end BH

end

/-!
## Local supply with a coherent number-preserving transfer
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ} {h g β : ℝ}

theorem Scale.reservoir_bill (s : Scale L N g h) (hl : 512*h ≤ L+3)
    (w : Landscape L) (hw : ∀ x, w x ≤ g*rho L N/10^6) :
    let u := g*rho L N
    let F := walk L (reservoirTime h)
    F.trace * (rho L N*h^3) ≤ N/30000 ∧
    blockSum F (fun x y => oneSite w x y) * (rho L N*h^3) ≤ u*N/10^6 := by
  let t := reservoirTime h
  let u := g*rho L N
  let F := walk L t
  let B := rho L N*h^3
  have hu : 0 < u := mul_pos s.coupling s.ρ
  have ht : 0 < t := by unfold t reservoirTime;have := s.pos;positivity
  have hp : 0 < B := mul_pos s.ρ (pow_pos s.pos 3)
  obtain ⟨h₁,h₂⟩ := reservoir_trace s.size hl
  have he : F.trace*B ≤ N/30000 := by
    unfold F B t
    linarith only [mul_le_mul_of_nonneg_left h₁ s.ρ.le,rho_volume L N]
  refine ⟨he,?_⟩
  have hh : total (lap L) (t/2)/t * B ≤ u*N/(121*10000) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ht]
    unfold B u t reservoirTime
    unfold reservoirTime at h₂
    linarith only [mul_le_mul_of_nonneg_left h₂ s.ρ.le,rho_volume L N,
      congrArg (· * (N:ℝ)) s.identity]
  change blockSum F _ * B ≤ u*N/10^6
  apply le_trans (mul_le_mul_of_nonneg_right (walk_energy w hw ht) hp.le)
  change (total (lap L) (t/2)/t + u/10^6*F.trace)*B ≤ _
  linarith only [hh,mul_le_mul_of_nonneg_left he hu.le,mul_nonneg hu.le
    (Nat.cast_nonneg (α := ℝ) N)]

def available (N : ℕ) (g β : ℝ) (w p : Landscape L) :=
  ∑ x, p x^2 * occupationMean N g β w x

theorem available_nonneg (N : ℕ) (g : ℝ) (hβ : 0 ≤ β) (w p : Landscape L) :
    0 ≤ available N g β w p :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (occupationMean_pos _ _ hβ _ _)

theorem mixing_arithmetic {κ T u n m B Γ R : ℝ}
    (hT : 0 ≤ T) (hu : 0 < u) (hn : 0 ≤ n) (hm : 0 ≤ m) (hB : 0 < B) (hΓ : 0 ≤ Γ)
    (h₁ : T*B ≤ n/30000) (h₂ : κ*B ≤ u*n/10^6)
    (h₃ : Γ ≤ 142*B*m) (h₄ : -(2*u*(142*B*m)) ≤ R) :
    κ*Γ+2*u*T*Γ-T*R ≤ 1/50*(u*n*m) := by
  have hx : κ*Γ ≤ 142*(u*n*m)/10^6 := by
    apply le_of_mul_le_mul_right _ hB
    linarith only [mul_le_mul_of_nonneg_right h₂ hΓ,mul_le_mul_of_nonneg_left h₃
      (mul_nonneg hu.le hn)]
  have hy : u*T*Γ ≤ u*T*(142*B*m) :=
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hu.le hT)
  linarith only [hx,hy,mul_le_mul_of_nonneg_left h₄ hT,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg hu.le hm),mul_nonneg (mul_nonneg hu.le hn) hm]

theorem Scale.mixing_reverse (s : Scale L (N+1) g h) (hl : 512*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (w p : Landscape L) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, w x ≤ g*rho L (N+1)/10^6) (hp : ∀ x, 0 ≤ p x)
    (hp' : (∑ x, p x)^2 ≤ 140*h^3 * weightSize p)
    (hd : ∀ x, (lap L *ᵥ p) x ≤ 2*(g*rho L (N+1)) * p x) :
    mixing N g β w (walk L (reservoirTime h)) (packet p) ≤
      1/50*(g*rho L (N+1)*(N+1:ℕ)*weightSize p) := by
  let t := reservoirTime h
  let u := g*rho L (N+1)
  let Γ := blockSum (packet p) (oneBody (N+1) g β w)
  let T := (walk L t).trace
  have ht : 0 ≤ t := by unfold t reservoirTime; positivity
  have hu : 0 < u := mul_pos s.coupling s.ρ
  have hβ : 0 < β := by linarith only [hb,pow_pos s.pos 2]
  have hΓ : 0 ≤ Γ := packet_nonneg (N+1) g hβ.le w p hp
  have hT : 0 ≤ T := sum_nonneg fun x _ => walk_nonneg ht x x
  have hh := s.field_density (by linarith only [hl,s.pos]) hb w
    (fun x => by rw [abs_of_nonneg (hw x)];unfold u at hu;linarith only [hw' x,hu])
  have hz : 0 ≤ weightSize p := sum_nonneg fun _ _ => sq_nonneg _
  have hv : 101/100*rho L (N+1)*(∑ x, p x)^2 ≤ 142*(rho L (N+1)*h^3)*weightSize p := by
    linarith only [mul_le_mul_of_nonneg_left hp' s.ρ.le,
      mul_nonneg (mul_pos s.ρ (pow_pos s.pos 3)).le hz]
  obtain ⟨h₁,h₂⟩ := s.reservoir_bill hl w hw'
  have hr := packet_rate N s.coupling.le hβ.le w p hw hp hh
    (show 0 ≤ 2*u by positivity) hd
  have ha := mixing_arithmetic hT hu (Nat.cast_nonneg _) hz
    (mul_pos s.ρ (pow_pos s.pos 3)) hΓ h₁ h₂ ((packet_one p hp hh).trans hv)
    ((neg_le_neg (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*u))).trans hr)
  rw [mixing_eq,reservoir_diag,localPair_sum]
  apply le_trans _ ha
  apply sub_le_sub _ le_rfl
  apply add_le_add le_rfl
  change 2*g*(T / volume L * (N*Γ)) ≤ 2*u*T*Γ
  unfold u rho
  have hv' := volume_pos L
  field_simp
  push_cast
  nlinarith only [show 0 ≤ g*T*Γ by have := s.coupling;positivity]

theorem Scale.mixing_forward (s : Scale L (N+1) g h) (hl : 512*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (w p : Landscape L) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, w x ≤ g*rho L (N+1)/10^6) :
    mixing N g β w (packet p) (walk L (reservoirTime h)) ≤
      ((N+1:ℕ):ℝ) * (p ⬝ᵥ lap L *ᵥ p + 2*g*available (N+1) g β w p -
        995/1000*(g*rho L (N+1))*weightSize p) := by
  let t := reservoirTime h
  let u := g*rho L (N+1)
  let Γ := blockSum (walk L t) (oneBody (N+1) g β w)
  have ht : 0 ≤ t := by unfold t reservoirTime; positivity
  have hu : 0 < u := mul_pos s.coupling s.ρ
  have hβ : 0 < β := by linarith only [hb,pow_pos s.pos 2]
  have hm : 0 ≤ weightSize p := sum_nonneg fun _ _ => sq_nonneg _
  have hΓ : 0 ≤ Γ := sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (walk_nonneg ht x y) (oneBody_nonneg _ _ hβ.le _ _ _)
  have he : 0 ≤ p ⬝ᵥ lap L *ᵥ p := by
    rw [lap_form]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hv := mul_le_mul (packet_field w p hw') (block_ceiling (N+1) g β w ht) hΓ
    (add_nonneg he (mul_nonneg (by positivity : 0 ≤ g*rho L (N+1)/10^6) hm))
  have hs : (∑ x, packet p x x * localPair N g β w (walk L t) x) ≤
      ((N+1:ℕ):ℝ) * available (N+1) g β w p := by
    simp only [available,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm,packet,of_apply,← sq]
    exact mul_le_mul_of_nonneg_left ((localPair_walk N g β w ht _).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N)
        (occupationMean_pos (N+1) g hβ.le w x))) (sq_nonneg _)
  have hr := s.reservoir_rate (by linarith only [hl,s.pos]) hb w hw hw'
  rw [mixing_eq,packet_trace]
  unfold t at hv hs
  linarith only [hv,mul_le_mul_of_nonneg_left hs s.coupling.le,
    mul_le_mul_of_nonneg_left hr hm,mul_nonneg (mul_nonneg
      (mul_pos s.coupling s.ρ).le (Nat.cast_nonneg (α := ℝ) (N+1))) hm]

theorem Scale.donor {g h β : ℝ} (s : Scale L N g h) (hl : 512*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (w p : Landscape L) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, w x ≤ g*rho L N/10^6) (hp : ∀ x, 0 ≤ p x)
    (hp' : (∑ x, p x)^2 ≤ 140*h^3 * weightSize p)
    (hd : ∀ x, (lap L *ᵥ p) x ≤ 2*(g*rho L N) * p x) :
    975/1000 * (g*rho L N) * weightSize p ≤
      p ⬝ᵥ lap L *ᵥ p + 2*g*available N g β w p := by
  cases N with
  | zero => exact (Nat.not_lt_zero 0 s.number).elim
  | succ N =>
    have hβ : 0 < β := by linarith only [hb,pow_pos s.pos 2]
    have ht : 0 ≤ reservoirTime h := by unfold reservoirTime; positivity
    have hh := (smooth_exchange N s.coupling.le hβ w p hp ht).trans
      (add_le_add (s.mixing_forward hl hb w p hw hw') (s.mixing_reverse hl hb w p hw hw' hp hp' hd))
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr (Nat.succ_pos N))
    linarith only [hh]

theorem Scale.donor_size {g h β : ℝ} (s : Scale L N g h) (hl : 512*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (w p : Landscape L) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, w x ≤ g*rho L N/10^6) (hp : ∀ x, 0 ≤ p x)
    (hp' : (∑ x, p x)^2 ≤ 140*h^3 * weightSize p)
    (hd : ∀ x, (lap L *ᵥ p) x ≤ 2*(g*rho L N) * p x)
    (he : p ⬝ᵥ lap L *ᵥ p ≤ 752/1000*(g*rho L N)*weightSize p) :
    223/2000 * rho L N * weightSize p ≤ available N g β w p := by
  have hh := s.donor hl hb w p hw hw' hp hp' hd
  apply le_of_mul_le_mul_left _ s.coupling
  linarith only [he,hh]

end BH

end

/-!
## Products of tent functions and their edge energies on the torus
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def cubical (v : Coord L → ℝ) (x : Site L) := ∏ j, v (x j)

theorem cubical_size (v : Coord L → ℝ) :
    weightSize (cubical v) = lineSize v ^ 3 := by
  have hh := Fintype.prod_sum (κ := fun _ : Axis => Coord L) (fun _ i => v i^2)
  simp only [prod_const, card_univ,Axis,Fintype.card_fin, prod_pow] at hh
  exact hh.symm

theorem cubical_unit {v : Coord L → ℝ} (h : ∀ z, 0 ≤ v z ∧ v z ≤ 1) (x : Site L) :
    0 ≤ cubical v x ∧ cubical v x ≤ 1 := by
  refine ⟨prod_nonneg fun j _ => (h _).1,?_⟩
  apply (prod_le_prod₀ (s := univ) (f := fun j => v (x j)) (fun i _ => (h _).1)
    (fun i _ => (h _).2)).trans
  simp

theorem cubical_step (v : Coord L → ℝ) (x : Site L) (j : Axis) :
    cubical v (x + step L j) - cubical v x =
      (∏ k ∈ univ.erase j, v (x k)) * (v (x j + 1) - v (x j)) := by
  have he (k) (hk : k ∈ univ.erase j) : v ((x+step L j) k) = v (x k) := by
    simp [step,Pi.single_eq_of_ne (mem_erase.mp hk).1]
  rw [cubical,cubical,← prod_erase_mul _ _ (mem_univ j),prod_congr rfl he]
  rw [← prod_erase_mul (univ : Finset Axis) (fun k => v (x k)) (mem_univ j)]
  simp only [mul_sub,Pi.add_apply,step,Pi.single_eq_same]

theorem cubical_axis (v : Coord L → ℝ) (j : Axis) :
    (∑ x, (cubical v (x+step L j)-cubical v x)^2) = lineSize v ^ 2 * lineEnergy v := by
  let F (k : Axis) (z : Coord L) := if k = j then (v (z+1)-v z)^2 else v z^2
  have he (x : Site L) : (cubical v (x+step L j)-cubical v x)^2 = ∏ k, F k (x k) := by
    rw [cubical_step,mul_pow,← prod_pow,← prod_erase_mul _ (fun k => F k (x k)) (mem_univ j)]
    have hh (k) (hk : k ∈ univ.erase j) : F k (x k) = v (x k)^2 :=
      ite_eq_right (mem_erase.mp hk).1
    rw [prod_congr rfl hh]
    simp [F]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ : Axis => Coord L) F,← prod_erase_mul _ _ (mem_univ j)]
  have hh (k) (hk : k ∈ univ.erase j) : ∑ z, F k z = lineSize v := by
    simp [F,(mem_erase.mp hk).1,lineSize]
  rw [prod_congr rfl hh,prod_const,card_erase_of_mem (mem_univ _)]
  simp [F,Axis,lineEnergy]

theorem fgrad_sum (p : Landscape L) :
    ∑ x, fgrad p x = 2 * ∑ j, ∑ x, (p (x+step L j) - p x)^2 := by
  have hh (x : Site L) : fgrad p x = ∑ j,
      ((p x - p (x+step L j))^2+(p x - p (x-step L j))^2) :=
    neighbors_apply _ (fun y => (p x-p y)^2)
  simp_rw [hh]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_add_distrib,two_mul]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x _ => sub_sq_comm _ _) ?_
  rw [← Equiv.sum_comp (Equiv.addRight (step L j))]
  simp only [Equiv.coe_addRight,add_sub_cancel_right]

theorem cubical_effort (v : Coord L → ℝ) :
    ∑ x, fgrad (cubical v) x = 6*lineSize v^2*lineEnergy v := by
  simp only [fgrad_sum,cubical_axis,sum_const,card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,
    Nat.cast_ofNat]
  ring

theorem strip_slope (a b : ℕ) {c : ℕ} (hc : c < L+3) (x : Site L) (j : Axis) :
    |cubical (strip L a b c) (x+step L j) - cubical (strip L a b c) x| ≤ 1/(b:ℝ) := by
  have hs := strip_unit (L := L) a b c
  rw [cubical_step,abs_mul,abs_of_nonneg
    (prod_nonneg fun k _ => (hs (x k)).1)]
  apply le_trans _ (strip_edge a b c hc (x j))
  apply mul_le_of_le_one_left (abs_nonneg _)
  apply (prod_le_prod₀ (fun i _ => (hs (x i)).1) (fun i _ => (hs (x i)).2)).trans
  simp

theorem strip_grad (a b : ℕ) {c : ℕ} (hc : c < L+3) (x : Site L) :
    fgrad (cubical (strip L a b c)) x ≤ 6*(1/(b:ℝ))^2 := by
  let p := cubical (strip L a b c)
  have hf (y : Site L) (j : Axis) : (p (y+step L j)-p y)^2 ≤ (1/(b:ℝ))^2 :=
    by simpa only [p,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (strip_slope a b hc y j) 2
  have hr (j) : (p x - p (x-step L j))^2 ≤ (1/(b:ℝ))^2 := by
    simpa only [sub_add_cancel] using hf (x-step L j) j
  change fgrad p _ ≤ _
  rw [fgrad,neighbors_apply x (fun y => (p x-p y)^2)]
  have ht := sum_le_sum (s := univ) fun j _ => add_le_add
    ((sub_sq_comm _ _).le.trans (hf x j)) (hr j)
  simp only [sum_const,card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,Nat.cast_ofNat] at ht
  linarith only [ht]

theorem strip_support (a b c : ℕ) {x : Site L} (hx : cubical (strip L a b c) x ≠ 0)
    (j : Axis) : a < (x j).val ∧ (x j).val < c := by
  by_contra! hh
  apply hx
  apply prod_eq_zero (mem_univ j)
  exact strip_zero a b c _ (by omega)

theorem strip_within (a b c : ℕ) {x : Site L} (hx : x ∉ cube L c) :
    cubical (strip L a b c) x = 0 := by
  by_contra he
  exact hx ((cube_mem x _).mpr fun j => (strip_support a b c he j).2)

def innerTent (L m : ℕ) := cubical (strip L m (4*m) (9*m))

def outerTent (L m : ℕ) := cubical (strip L 0 m (10*m))

variable {m : ℕ}

theorem plateau (hm : 0 < m) {x : Site L}
    (hx : ∀ j, m ≤ (x j).val ∧ (x j).val ≤ 9*m) : outerTent L m x = 1 := by
  unfold outerTent cubical
  refine prod_eq_one fun j _ => ?_
  have := hx j
  rw [strip,show ramp 0 m (10*m) (x j).val = m by unfold ramp;omega,div_self (by positivity)]

theorem tent_reach (hm : 0 < m) (hl : 10*m < L+3) {x : Site L} (hx : innerTent L m x ≠ 0) :
    outerTent L m x = 1 ∧
    ∀ j, outerTent L m (x+step L j) = 1 ∧ outerTent L m (x-step L j) = 1 := by
  have he := strip_support m (4*m) (9*m) hx
  have hc : x ∈ cube L (10*m) := (cube_mem _ _).mpr fun j => by have := he j;omega
  refine ⟨plateau hm (fun j => by have := he j;omega),fun j => ⟨plateau hm ?_, plateau hm ?_⟩⟩
  · intro k
    by_cases hk : k = j
    · subst k
      have := he j
      have ht := (step_forward hl.le (j := j) (x := x) ⟨hc,by omega⟩).2
      omega
    simp only [Pi.add_apply,step,Pi.single_eq_of_ne hk,add_zero]
    have := he k
    omega
  intro k
  by_cases hk : k = j
  · subst k
    have := he j
    have ht := (step_back hc (j := j) (by omega)).2
    omega
  simp only [Pi.sub_apply,step,Pi.single_eq_of_ne hk,sub_zero]
  have := he k
  omega

theorem tent_off (hm : 0 < m) (hl : 10*m < L+3) {x : Site L} (hx : outerTent L m x ≠ 1) :
    innerTent L m x = 0 ∧ fgrad (innerTent L m) x = 0 := by
  have h₀ : innerTent L m x = 0 := by_contra fun he => hx (tent_reach hm hl he).1
  refine ⟨h₀,?_⟩
  rw [fgrad,neighbors_apply x (fun y => (innerTent L m x-innerTent L m y)^2)]
  refine sum_eq_zero fun j _ => ?_
  have h₁ : innerTent L m (x+step L j) = 0 := by
    by_contra he
    apply hx
    simpa only [add_sub_cancel_right] using ((tent_reach hm hl he).2 j).2
  have h₂ : innerTent L m (x-step L j) = 0 := by
    by_contra he
    apply hx
    simpa only [sub_add_cancel] using ((tent_reach hm hl he).2 j).1
  simp only [h₀,h₁,h₂,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero]

end BH

end

/-!
## Certified volume and cost of one compact trial on a cube
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

variable {m : ℕ}

theorem triangle_data (hm : 0 < m) (hl : 10*m < L+3) :
    8/3*(m:ℝ) ≤ lineSize (strip L m (4*m) (9*m)) ∧
    lineEnergy (strip L m (4*m) (9*m)) ≤ 1/(2*(m:ℝ)) := by
  have ht := triangle_size (a := m) (b := 4*m) (by positivity) (by omega : m+(4*m+4*m)<L+3)
  rw [show m+(4*m+4*m) = 9*m by omega,Nat.cast_mul, Nat.cast_ofNat] at ht
  have he := strip_energy (a := m) (b := 4*m) (by omega) (by omega : 9*m < L+3)
  rw [Nat.cast_mul, Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at he
  exact ⟨by linarith only [ht], he.trans (le_of_eq (by field_simp;ring))⟩

theorem inner_size (hm : 0 < m) (hl : 10*m < L+3) :
    18*(m:ℝ)^3 ≤ weightSize (innerTent L m) := by
  rw [innerTent,cubical_size]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (triangle_data hm hl).1 3)
  linarith only [show (0:ℝ) ≤ (m:ℝ)^3 by positivity]

theorem inner_energy (hm : 0 < m) (hl : 10*m < L+3) :
    ∑ x, fgrad (innerTent L m) x ≤ 3/2 * (1/(m:ℝ)^2) * weightSize (innerTent L m) := by
  rw [innerTent,cubical_effort,cubical_size]
  obtain ⟨hs,he⟩ := triangle_data hm hl
  have hh : 6 * lineEnergy (strip L m (4*m) (9*m)) ≤
      3/2*(1/(m:ℝ)^2)*lineSize (strip L m (4*m) (9*m)) := by
    apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 6)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
    field_simp
    norm_num
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (lineSize (strip L m (4*m) (9*m))))]

theorem outer_energy (hm : 0 < m) (hl : 10*m < L+3) :
    ∑ x, fgrad (outerTent L m) x ≤ 6000*(m:ℝ) := by
  rw [outerTent,cubical_effort]
  have he := strip_energy (a := 0) (b := m) (Nat.zero_le _) hl
  have hs := strip_size_upper 0 m hl
  have hn : 0 ≤ lineEnergy (strip L 0 m (10*m)) := sum_nonneg fun _ _ => sq_nonneg _
  have hs' : 0 ≤ lineSize (strip L 0 m (10*m)) := sum_nonneg fun _ _ => sq_nonneg _
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs' hs 2)
    (show (0:ℝ) ≤ 6 by norm_num)) he hn (by positivity)).trans
  push_cast
  field_simp
  norm_num
  linarith

theorem tent_zero {a b : ℕ} (hl : 10*m < L+3) (ha : b ≤ 10*m)
    {x : Site L} (hx : x ∉ cube L (10*m+1)) (c : ℕ) :
    cubical (strip L a c b) x = 0 ∧ fgrad (cubical (strip L a c b)) x = 0 := by
  let p := cubical (strip L a c b)
  have h₀ : p x = 0 := strip_within _ _ _ (fun h => hx (cube_mono L (by omega : b ≤ 10*m+1) h))
  have he (z : Site L) (hz : p z ≠ 0) (j : Axis) :
      z+step L j ∈ cube L (10*m+1) ∧ z-step L j ∈ cube L (10*m+1) := by
    have ht := strip_support a c b hz
    have hu : z ∈ cube L (10*m+1) := (cube_mem z _).mpr fun k => by have := ht k;omega
    have := ht j
    exact ⟨(step_forward (by omega : 10*m+1 ≤ L+3) (x := z) (j := j) ⟨hu,by omega⟩).1,
      (step_back hu (j := j) (by omega)).1.1⟩
  refine ⟨h₀,?_⟩
  change fgrad p _ = _
  rw [fgrad,neighbors_apply x (fun y => (p x-p y)^2)]
  refine sum_eq_zero fun j _ => ?_
  have h₁ : p (x+step L j) = 0 := by
    by_contra hy
    apply hx
    simpa only [add_sub_cancel_right] using (he _ hy j).2
  have h₂ : p (x-step L j) = 0 := by
    by_contra hy
    apply hx
    simpa only [sub_add_cancel] using (he _ hy j).1
  simp only [h₀,h₁,h₂,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero]

theorem inner_grad (hm : 0 < m) (hl : 10*m < L+3) (x : Site L) :
    fgrad (innerTent L m) x ≤ 1/(m:ℝ)^2 := by
  apply (strip_grad m (4*m) (show 9*m < L+3 by omega) x).trans
  push_cast
  field_simp
  norm_num

theorem outer_grad (m : ℕ) (hl : 10*m < L+3) (x : Site L) :
    fgrad (outerTent L m) x ≤ 6/(m:ℝ)^2 := by
  apply (strip_grad 0 m hl x).trans
  exact le_of_eq (by ring)

/-- A pair of compact functions testing the lower tail of a region. -/
structure Coverage (u : ℝ) (D : Finset (Site L)) (p q : Landscape L) : Prop where
  outside : ∀ x, x ∉ D → p x = 0 ∧ q x = 0 ∧ fgrad q x = 0
  positive : ∀ x, 0 ≤ p x
  unit : ∀ x, 0 ≤ q x ∧ q x ≤ 1
  kinetic : ∑ x, fgrad p x ≤ 3/2*u*weightSize p
  bound : ∀ x, price p (u/100000) u x ≤ 5*u*q x
  slope : ∀ x, 2*(1/200000:ℝ)^2 * fgrad q x ≤ u/100000
  total : 2*(1/200000:ℝ)^2 * ∑ x, fgrad q x ≤ u/100000/140*weightSize p

theorem tent_coverage {m : ℕ} (hm : 0 < m) (hl : 10*m < L+3)
    {u : ℝ} (hu : 1/(m:ℝ)^2 ≤ u) :
    Coverage u (cube L (10*m+1)) (innerTent L m) (outerTent L m) := by
  have hp := cubical_unit (strip_unit (L := L) m (4*m) (9*m))
  have hq := cubical_unit (strip_unit (L := L) 0 m (10*m))
  have ht : 0 ≤ u := le_trans (by positivity) hu
  have hs : 0 ≤ weightSize (innerTent L m) := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_,fun x => (hp x).1,hq,?_,?_,?_,?_⟩
  · intro x hx
    exact ⟨(tent_zero (a := m) hl (by omega : 9*m ≤ 10*m) hx (4*m)).1,
      tent_zero (a := 0) hl le_rfl hx m⟩
  · exact (inner_energy hm hl).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by norm_num)) hs)
  · intro x
    rw [price,effort]
    by_cases he : outerTent L m x = 1
    · have hv : innerTent L m x ^2 ≤ 1 := pow_le_one₀ (hp x).1 (hp x).2
      rw [he]
      linarith only [ht,mul_le_mul_of_nonneg_left hv ht,(inner_grad hm hl x).trans hu]
    obtain ⟨ha,hb⟩ := tent_off hm hl he
    rw [ha,hb]
    have hh : 0 ≤ u * outerTent L m x := mul_nonneg ht (hq x).1
    linarith only [hh]
  · intro x
    have hv := outer_grad m hl x
    rw [show 6/(m:ℝ)^2 = 6*(1/(m:ℝ)^2) by ring] at hv
    linarith only [hv,hu,ht]
  · have he : 18*(m:ℝ) ≤ u * weightSize (innerTent L m) := by
      apply le_trans _ (mul_le_mul hu (inner_size hm hl) (by positivity) ht)
      exact le_of_eq (by field_simp)
    linarith only [he,outer_energy hm hl,Nat.cast_nonneg (α := ℝ) m]

end BH

end

/-!
## Simultaneous exponential suppression of particle deficits in disjoint cubes
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem fgrad_disjoint {p r : Landscape L} (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (h : ∀ x, p x * r x = 0) (x : Site L) :
    fgrad (p+r) x ≤ fgrad p x + fgrad r x := by
  rw [fgrad,fgrad,fgrad,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_add, Pi.add_apply,Pi.add_apply]
  apply mul_le_mul_of_nonneg_left _ (neighbors_nonneg _ _)
  linarith only [h x,h y,mul_nonneg (hp x) (hr y),mul_nonneg (hp y) (hr x)]

variable {D E : Finset (Site L)} {u : ℝ} {p q r t : Landscape L}

theorem Coverage.orthogonal (a : Coverage u D p q) (b : Coverage u E r t)
    (h : Disjoint D E) (x : Site L) :
    p x * r x = 0 ∧ q x * t x = 0 ∧ fgrad q x * fgrad t x = 0 := by
  by_cases hx : x ∈ D
  · obtain ⟨h₁,h₂,h₃⟩ := b.outside x (fun he => disjoint_left.mp h hx he)
    simp [h₁,h₂,h₃]
  obtain ⟨h₁,h₂,h₃⟩ := a.outside _ hx
  simp [h₁,h₂,h₃]

theorem Coverage.size_add (a : Coverage u D p q) (b : Coverage u E r t)
    (h : Disjoint D E) : weightSize (p+r) = weightSize p + weightSize r := by
  rw [weightSize,weightSize,weightSize,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.add_apply]
  linarith only [(a.orthogonal b h x).1]

theorem Coverage.combine (a : Coverage u D p q) (b : Coverage u E r t)
    (h : Disjoint D E) : Coverage u (D ∪ E) (p+r) (q+t) := by
  have hp := fgrad_disjoint a.positive b.positive (fun x => (a.orthogonal b h x).1)
  have hq := fgrad_disjoint (fun x => (a.unit x).1) (fun x => (b.unit x).1)
    (fun x => (a.orthogonal b h x).2.1)
  refine ⟨?_,fun x => add_nonneg (a.positive x) (b.positive x),?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [mem_union,not_or] at hx
    obtain ⟨ha,hb,hc⟩ := a.outside _ hx.1
    obtain ⟨hd,he,hf⟩ := b.outside _ hx.2
    simp only [Pi.add_apply, ha,hb,hd,he,add_zero,true_and]
    linarith only [hq x,hc,hf,fgrad_pos (q+t) x]
  · intro x
    rw [Pi.add_apply]
    refine ⟨add_nonneg (a.unit x).1 (b.unit x).1,?_⟩
    rcases mul_eq_zero.mp (a.orthogonal b h x).2.1 with hh|hh
    · rw [hh,zero_add]; exact (b.unit x).2
    rw [hh,add_zero]; exact (a.unit x).2
  · apply (sum_le_sum (s := univ) fun x _ => hp x).trans
    rw [sum_add_distrib,a.size_add b h,mul_add]
    exact add_le_add a.kinetic b.kinetic
  · intro x
    have hh := add_le_add (a.bound x) (b.bound x)
    simp only [price,effort,Pi.add_apply] at hh ⊢
    have he : (p x+r x)^2 = p x^2+r x^2 := by linarith only [(a.orthogonal b h x).1]
    rw [he]
    linarith only [hp x,hh]
  · intro x
    apply (mul_le_mul_of_nonneg_left (hq x) (by norm_num :
      (0:ℝ) ≤ 2*(1/200000:ℝ)^2)).trans
    rcases mul_eq_zero.mp (a.orthogonal b h x).2.2 with hh|hh
    · rw [hh,zero_add]; exact b.slope x
    rw [hh,add_zero]; exact a.slope x
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun x _ => hq x)
    (by norm_num : (0:ℝ) ≤ 2*(1/200000:ℝ)^2)).trans
  rw [sum_add_distrib,a.size_add b h,mul_add,mul_add _ (weightSize _)]
  exact add_le_add a.total b.total

def packedRegion (u v : ℝ) (D : Finset (Site L)) : Prop :=
  ∃ p q, Coverage u D p q ∧ v ≤ weightSize p

variable {v z : ℝ}

theorem packedRegion.add (a : packedRegion u v D) (b : packedRegion u z E)
    (h : Disjoint D E) : packedRegion u (v+z) (D ∪ E) := by
  obtain ⟨p,q,ha,hp⟩ := a
  obtain ⟨r,t,hb,hr⟩ := b
  exact ⟨_,_,ha.combine hb h,by rw [ha.size_add hb h];exact add_le_add hp hr⟩

theorem packed_empty (L : ℕ) (hu : 0 ≤ u) : packedRegion u 0 (∅ : Finset (Site L)) := by
  refine ⟨0,0,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    simp [price,effort,weightSize,fgrad]
  exact div_nonneg hu (by norm_num)

theorem packedRegion.family {ι : Type} (I : Finset ι) (W : ι → Finset (Site L))
    (hu : 0 ≤ u) (a : ∀ i ∈ I, packedRegion u v (W i)) (d : (I:Set ι).PairwiseDisjoint W) :
    packedRegion u (I.card * v) (I.biUnion W) := by
  induction I using Finset.induction_on with
  | empty => simpa using packed_empty L hu
  | @insert i I hi ih =>
    have hh := ih (fun j hj => a j (mem_insert_of_mem hj))
      (fun _ hj _ hk h => d (mem_insert_of_mem hj) (mem_insert_of_mem hk) h)
    have he : Disjoint (W i) (I.biUnion W) := by
      rw [disjoint_biUnion_right]
      intro j hj
      exact d (mem_insert_self i I) (mem_insert_of_mem hj) (by rintro rfl;contradiction)
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (a i (mem_insert_self i I)).add hh he

def relocation (a : Site L) (p : Landscape L) : Landscape L := fun x => p (x-a)

theorem fgrad_move (a : Site L) (p : Landscape L) (x : Site L) :
    fgrad (relocation a p) x = fgrad p (x-a) := by
  rw [fgrad,neighbors_apply x (fun y => (relocation a p x - relocation a p y)^2),
    fgrad,neighbors_apply (x-a) (fun y => (p (x-a) - p y)^2)]
  simp only [relocation,show ∀ z, x+z-a = x-a+z by intro;abel,
    show ∀ z, x-z-a = x-a-z by intro;abel]

theorem total_move (a : Site L) (p : Landscape L) :
    ∑ x, fgrad (relocation a p) x = ∑ x, fgrad p x := by
  simp only [fgrad_move]
  exact Equiv.sum_comp (Equiv.subRight a) (fgrad p)

theorem size_move (a : Site L) (p : Landscape L) :
    weightSize (relocation a p) = weightSize p :=
  Equiv.sum_comp (Equiv.subRight a) (fun x => p x^2)

def translateSet (D : Finset (Site L)) (a : Site L) := D.image fun x => x+a

theorem mem_translate (D : Finset (Site L)) (a x : Site L) :
    x ∈ translateSet D a ↔ x-a ∈ D := by
  rw [translateSet,mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [add_sub_cancel_right]
  exact fun h => ⟨_,h,sub_add_cancel _ _⟩

theorem packedRegion.move (h : packedRegion u v D)
    (a : Site L) : packedRegion u v (translateSet D a) := by
  obtain ⟨p,q,hp,hs⟩ := h
  refine ⟨relocation a p,relocation a q,⟨?_,fun x => hp.positive _,fun x => hp.unit _,
    ?_,?_,?_,?_⟩,by rwa [size_move]⟩
  · intro x hx
    rw [fgrad_move]
    exact hp.outside _ (mt (mem_translate _ _ _).mpr hx)
  · rw [total_move,size_move]
    exact hp.kinetic
  · intro x
    rw [price,effort,fgrad_move]
    exact hp.bound (x-a)
  · intro x
    rw [fgrad_move]
    exact hp.slope _
  rw [total_move,size_move]
  exact hp.total

def regionNumber (D : Finset (Site L)) (m : Fock L N) : ℝ := ∑ x ∈ D, (occ m x:ℝ)

theorem Coverage.count (a : Coverage u D p q)
    (m : Fock L N) : countW q m ≤ regionNumber D m := by
  rw [countW,← sum_subset (subset_univ D) (fun x _ hx => by rw [(a.outside _ hx).2.1,zero_mul])]
  exact sum_le_sum fun x _ => mul_le_of_le_one_left (Nat.cast_nonneg _) (a.unit x).2

theorem canonical_mono (g : ℝ) {β : ℝ} (hb : 0 < β)
    {P Q : Fock L N → Prop} (h : ∀ m, P m → Q m) :
    canonicalProb g β⁻¹ P ≤ canonicalProb g β⁻¹ Q := by
  refine sum_le_sum fun m _ => ?_
  have hs := Gibbs_pos_diag g hb.le (0 : Landscape L) m
  rw [ext_state L N g hb] at hs
  split_ifs <;> first | exact hs | exact le_rfl | grind

variable {g h β : ℝ}

theorem Scale.region_tail (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    {D : Finset (Site L)} {v : ℝ} (hr : packedRegion (g*rho L N) v D) :
    canonicalProb (N := N) g β⁻¹ (fun m => regionNumber D m ≤ rho L N * v / 100) ≤
    Real.exp (-(rho L N * v / 10000000)) := by
  obtain ⟨p,q,ha,hs⟩ := hr
  have hh := s.pos
  have ht := s.underload hl hb p q ha.positive (fun x => (ha.unit x).1)
    (fun x => (ha.unit x).2) ha.kinetic ha.bound (by norm_num) (by norm_num :
    (1:ℝ)/200000 ≤ 1/2) ha.slope ha.total
  have hp := mul_le_mul_of_nonneg_left hs s.ρ.le
  apply le_trans _ (ht.trans (Real.exp_le_exp.mpr (by linarith only [hp])))
  apply canonical_mono g (lt_of_lt_of_le (by positivity) hb)
  intro m hm
  exact (ha.count m).trans (hm.trans (by linarith only [hp]))

theorem Scale.cube_shortage {ι : Type} (s : Scale L N g h)
    (hb : 2^18*h^2 ≤ β) {m : ℕ} (hm : h ≤ m) (hl : 10*m < L+3)
    (I : Finset ι) (c : ι → Site L)
    (hd : (I:Set ι).PairwiseDisjoint (fun i => translateSet (cube L (10*m+1)) (c i))) :
    canonicalProb (N := N) g β⁻¹ (fun Y => ∀ i ∈ I,
        regionNumber (translateSet (cube L (10*m+1)) (c i)) Y ≤ 18/100 * (rho L N*m^3)) ≤
    Real.exp (-(18/10000000*(rho L N*h^3)*I.card)) := by
  let W := fun i => translateSet (cube L (10*m+1)) (c i)
  have hn : 0 < m := by exact_mod_cast s.pos.trans_le hm
  have hu : 1/(m:ℝ)^2 ≤ g*rho L N := by
    rw [div_le_iff₀ (by positivity)]
    exact s.identity.ge.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ s.pos.le hm 2) (mul_pos s.coupling s.ρ).le)
  have he : packedRegion (g*rho L N) (18*(m:ℝ)^3) (cube L (10*m+1)) :=
    ⟨_,_,tent_coverage hn hl hu,inner_size hn hl⟩
  have ht := packedRegion.family I W (mul_pos s.coupling s.ρ).le (fun i _ => he.move (c i)) hd
  have hl' : 2*h ≤ L+3 := by
    have hx : (10:ℝ)*m < L+3 := by exact_mod_cast hl
    linarith only [hx,s.pos,hm]
  have hh := s.pos
  apply le_trans _ ((s.region_tail hl' hb ht).trans (Real.exp_le_exp.mpr ?_))
  · apply canonical_mono g (lt_of_lt_of_le (by positivity) hb)
    intro Y hY
    rw [regionNumber,sum_biUnion hd]
    apply (sum_le_sum hY).trans
    rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.pos.le hm 3)
    (mul_nonneg s.ρ.le (Nat.cast_nonneg (α := ℝ) I.card))]

end BH

end

/-!
## A simultaneous lower-tail test for compact profiles
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem sharp_decay (f d : ℝ → ℝ) (h : ∀ r, HasDerivAt f (d r) r)
    (hf : f 0 ≤ 1) {b c a : ℝ} (ha : 0 ≤ a) (hac : a ≤ b) (hc : 0 ≤ c)
    (ht : ∀ r ∈ Set.Icc 0 a, (1+b*c)*f r ≤ -b*d r + Real.exp (-(a*c))) :
    f a ≤ Real.exp (-(a*c)) := by
  let u := fun r => f r * Real.exp (r*c)
  have hd (r) : HasDerivAt u (d r * Real.exp (r*c) + f r * (Real.exp (r*c) * c)) r := by
    simpa only [one_mul] using! (h r).mul (((hasDerivAt_id' r).mul_const c).exp)
  have hcon : ContinuousOn u (Set.Icc 0 a) := fun r _ => (hd r).continuousAt.continuousWithinAt
  obtain ⟨t,ht',hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ha) hcon
  rw [isMaxOn_iff] at hm
  suffices hu : u t ≤ 1 by
    have hh := (hm a (Set.right_mem_Icc.mpr ha)).trans hu
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    exact hh
  rcases ht'.1.eq_or_lt with h0|h0
  · rw [← h0]
    simpa [u] using hf
  have he := min_left (f := -u) h0 (fun r hr =>
    neg_le_neg (hm r ⟨hr.1,hr.2.trans ht'.2⟩)) (hd t).neg
  have hp : 0 ≤ d t + f t * c := by
    apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (t*c))
    linarith only [he]
  have hg : f t ≤ Real.exp (-(t*c)) := by
    apply le_trans _ (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right ht'.2 hc)))
    linarith only [ht t ht',mul_nonneg (ha.trans hac) hp]
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at hg
  exact hg

theorem sharp_short (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (ha' : a ≤ β*d/2)
    (p : Landscape L) (hn : ∀ x, 0 ≤ p x) (hp : ∀ x y, a * |p y - p x| ≤ 1/2)
    (w : Landscape L) (hw : ∀ x, 2*a^2 * fgrad p x + w x ≤ d * p x)
    {C D : ℝ} (hc : 0 ≤ C) (hC : β*(d*C + pot (extH N g (0 : Landscape L)) β - pot (extH N g w) β) ≤ -2*a*C) :
    canonicalProb (N := N) g β⁻¹ (fun m => countW p m ≤ D) ≤ Real.exp (-2*a*(C-D)) := by
  have hp' (x y) : a * |(-p) y - (-p) x| ≤ 1/2 := by
    rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg]
    exact hp y x
  have hw' (x) : 2*a^2 * fgrad (-p) x + w x ≤ -d * (-p) x := by
    rw [fgrad_neg,Pi.neg_apply,neg_mul_neg]
    exact hw x
  have hi : β * (-d * (-C) + pot (extH N g (0 : Landscape L)) β - pot (extH N g w) β) +
      2*a*0 ≤ -(a*(2*C)) := by linarith only [hC]
  have hh := sharp_decay (stoppedMean N g β (-p) 0) _ (stopped_deriv N g β (-p) 0)
    (stopped_init N g β (-p) 0).le ha ha' (show 0 ≤ 2*C by positivity) (by
      intro r hr
      have hh := stopped_exp N g hb hr.1 hr.2 hd (-p) (le_refl 0) hp' w hw' (-C) _ hi
      linarith only [hh])
  have hs : Real.exp (-2*a*D) *
      canonicalProb (N := N) g β⁻¹ (fun m => countW p m ≤ D) ≤ stoppedMean N g β (-p) 0 a := by
    rw [stoppedMean,testAvg_diag,ext_state L N g hb,canonicalProb,mul_sum]
    refine sum_le_sum fun m _ => ?_
    have hq := Gibbs_pos_diag g hb.le (0 : Landscape L) m
    rw [ext_state L N g hb] at hq
    split_ifs with hm
    · rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ hq
      rw [stopped,count_neg,min_eq_left (neg_nonpos.mpr (countW_nonneg hn m)),
        sq,← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hm ha]
    rw [mul_zero]
    exact mul_nonneg hq (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-2*a*D))
  rw [← Real.exp_add,show -2*a*D + -2*a*(C-D) = -(a*(2*C)) by ring]
  exact hs.trans hh

variable {g h β : ℝ}

theorem Scale.firm (s : Scale L N g h) (hl : 512*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (q : Landscape L)
    (hq : ∀ x, 0 ≤ q x) (hm : ∀ x, q x ≤ 1) {S : ℝ} (hS : 0 ≤ S)
    (hf : ∀ x, fgrad q x ≤ 100*(g*rho L N))
    (ht' : ∑ x, fgrad q x ≤ 128*(g*rho L N)*S)
    (hs : ∀ w : Landscape L, (∀ x, 0 ≤ w x) → (∀ x, w x ≤ g*rho L N/10^6) →
      7/4*rho L N*S ≤ testAvg (N := N) g β w (countW q)) :
    canonicalProb (N := N) g β⁻¹ (fun m => countW q m ≤ 17/10*rho L N*S) ≤
      Real.exp (-(16/10^8*(rho L N*S))) := by
  let u := g*rho L N
  let d := u/10^6
  let a : ℝ := 2/10^6
  let w := fun x => d*q x
  let v := fun x => 2*a^2*fgrad q x
  let z := fun x => w x - v x
  let C := 174/100*rho L N*S
  have hρ := s.ρ
  have hu : 0 < u := mul_pos s.coupling hρ
  have hd : 0 ≤ d := by unfold d; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hβ : 0 < β := by linarith only [hb,pow_pos s.pos 2]
  have hx : 2^18 ≤ β*u := by unfold u;linarith only [mul_le_mul_of_nonneg_right hb hu.le,s.identity]
  have hw (x) : 0 ≤ w x := mul_nonneg hd (hq x)
  have hw' (x) : w x ≤ d := mul_le_of_le_one_right hd (hm x)
  have hv (x) : 0 ≤ v x := mul_nonneg (by positivity) (fgrad_pos _ _)
  have hz (x) : |z x| ≤ g*rho L N/100000 := by
    have hu' := hw' x
    unfold z v a
    unfold d u at hu'
    unfold u at hu
    rw [abs_le]
    constructor
    · linarith only [hw x,hf x,hu]
    have hi := hv x
    unfold v a at hi
    linarith only [hu',hi,hu]
  have h₁ := s.field_gap (by linarith only [hl,s.pos]) hb z hz v hv
  rw [show z+v = w by ext x; exact sub_add_cancel (w x) (v x)] at h₁
  have h₂ := pot_comparison (ext_symm N g w) (ext_symm N g 0) hβ
  rw [show extH N g 0 - extH N g w = -(diagonal (countW w)) by
    rw [ext_field N g w,sub_add_cancel_left],mul_neg,trace_neg,← testAvg] at h₂
  have hu' : d*(7/4*rho L N*S) ≤ testAvg (N := N) g β w (countW w) := by
    rw [show testAvg (N := N) g β w (countW w) =
      d * testAvg (N := N) g β w (countW q) from count_scale N g β w q d]
    exact mul_le_mul_of_nonneg_left (hs w hw hw') hd
  have h₃ : (∑ x, v x) ≤ 2*a^2*(128*u*S) := by
    unfold v
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ht' (by positivity)
  rw [show -(16/10^8*(rho L N*S)) = -2*a*(C-17/10*rho L N*S) by unfold a C; ring]
  refine sharp_short N g hβ ha hd (by unfold a d;linarith only [hx]) q hq ?_
    z (fun x => ?_) (by unfold C; positivity) ?_
  · intro x y
    apply le_trans (mul_le_of_le_one_right ha (abs_le.mpr (show -(1:ℝ) ≤ q y-q x ∧
      q y-q x ≤ 1 from ⟨by linarith only [hm x,hq y],by linarith only [hm y,hq x]⟩)))
    unfold a
    norm_num
  · unfold z v w
    linarith
  have h₄ : d*C + pot (extH N g (0 : Landscape L)) β - pot (extH N g z) β ≤
      -1/10^9*(u*(rho L N*S)) := by
    unfold a d C at *
    linarith only [h₁,h₂,hu',mul_le_mul_of_nonneg_left h₃ hρ.le,mul_nonneg
      hu.le (mul_nonneg hρ.le hS)]
  apply (mul_le_mul_of_nonneg_left h₄ hβ.le).trans
  unfold a C
  linarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg hρ.le hS),mul_nonneg hρ.le hS]

structure LoadTest (u S : ℝ) (D : Finset (Site L)) (q : Landscape L) : Prop where
  outside : ∀ x, x ∉ D → q x = 0 ∧ fgrad q x = 0
  nn : ∀ x, 0 ≤ q x
  unit : ∀ x, q x ≤ 1
  point : ∀ x, fgrad q x ≤ 100*u
  all : ∑ x, fgrad q x ≤ 128*u*S

theorem LoadTest.add {u S T : ℝ} {D E : Finset (Site L)} {q r : Landscape L}
    (a : LoadTest u S D q) (b : LoadTest u T E r) (hd : Disjoint D E) :
    LoadTest u (S+T) (D ∪ E) (q+r) := by
  have he (x) : q x*r x = 0 := by
    by_cases hx : x ∈ D
    · rw [(b.outside x (fun h => disjoint_left.mp hd hx h)).1,mul_zero]
    rw [(a.outside x hx).1,zero_mul]
  have hh := fgrad_disjoint a.nn b.nn he
  refine ⟨?_,fun x => add_nonneg (a.nn x) (b.nn x),?_,?_,?_⟩
  · intro x hx
    rw [mem_union,not_or] at hx
    obtain ⟨a₁,a₂⟩ := a.outside _ hx.1
    obtain ⟨b₁,b₂⟩ := b.outside _ hx.2
    rw [Pi.add_apply,a₁,b₁,zero_add]
    exact ⟨rfl, le_antisymm ((hh x).trans_eq (by rw [a₂,b₂,zero_add])) (fgrad_pos _ _)⟩
  · intro x
    rw [Pi.add_apply]
    rcases mul_eq_zero.mp (he x) with h|h
    · rw [h,zero_add]; exact b.unit x
    rw [h,add_zero]; exact a.unit x
  · intro x
    apply (hh x).trans
    by_cases hx : x ∈ D
    · rw [(b.outside x (fun h => disjoint_left.mp hd hx h)).2,add_zero]
      exact a.point x
    rw [(a.outside x hx).2,zero_add]
    exact b.point x
  apply (sum_le_sum fun x _ => hh x).trans
  rw [sum_add_distrib,mul_add]
  exact add_le_add a.all b.all

theorem LoadTest.family {ι : Type} {u S : ℝ} (hu : 0 ≤ u)
    (I : Finset ι) (W : ι → Finset (Site L)) (q : ι → Landscape L)
    (a : ∀ i ∈ I, LoadTest u S (W i) (q i)) (d : (I:Set ι).PairwiseDisjoint W) :
    LoadTest u (I.card * S) (I.biUnion W) (∑ i ∈ I, q i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [card_empty,Nat.cast_zero,zero_mul,sum_empty]
    constructor <;> simp [fgrad]
    positivity
  | @insert i I hi ih =>
    have hh := ih (fun j hj => a j (mem_insert_of_mem hj))
      (fun _ hj _ hk h => d (mem_insert_of_mem hj) (mem_insert_of_mem hk) h)
    have he : Disjoint (W i) (I.biUnion W) := by
      rw [disjoint_biUnion_right]
      intro j hj
      exact d (mem_insert_self i I) (mem_insert_of_mem hj) (by rintro rfl;contradiction)
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm,
      sum_insert hi]
    exact (a i (mem_insert_self i I)).add hh he

def powerWeight (p : Landscape L) (x : Site L) := p x^2

structure TrialProfile (h : ℝ) (D : Finset (Site L)) (p : Landscape L) : Prop where
  region : LoadTest (h^2)⁻¹ (h^3) D (powerWeight p)
  nn : ∀ x, 0 ≤ p x
  size : 157/10*h^3 ≤ weightSize p
  mass : (∑ x, p x)^2 ≤ 140*h^3*weightSize p
  weak : ∀ x, (lap L *ᵥ p) x ≤ 2*(h^2)⁻¹ * p x
  cost : p ⬝ᵥ lap L *ᵥ p ≤ 752/1000*(h^2)⁻¹ * weightSize p

theorem Scale.profile_supply {ι : Type} {g h β : ℝ} (s : Scale L N g h) (hl : 512*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (I : Finset ι) (W : ι → Finset (Site L)) (p : ι → Landscape L)
    (hp : ∀ i ∈ I, TrialProfile h (W i) (p i)) (d : (I:Set ι).PairwiseDisjoint W) :
    canonicalProb (N := N) g β⁻¹ (fun m =>
       (∑ i ∈ I, countW (powerWeight (p i)) m) ≤ 17/10*(rho L N*h^3)*I.card) ≤
      Real.exp (-(16/10^8*(rho L N*h^3)*I.card)) := by
  let q := fun i => powerWeight (p i)
  have hh : (h^2)⁻¹ = g*rho L N := by rw [s.square,inv_inv]
  have he := LoadTest.family (inv_nonneg.mpr (sq_nonneg h)) I W q
    (fun i hi => (hp i hi).region) d
  rw [hh] at he
  have hv (m : Fock L N) : (∑ i ∈ I, countW (powerWeight (p i)) m) =
      countW (∑ i ∈ I, q i) m := by
    simp only [q,countW,Finset.sum_apply,sum_mul]
    rw [sum_comm]
  simp_rw [hv]
  rw [show 17/10*(rho L N*h^3)*I.card = 17/10*rho L N*(I.card * h^3) by ring,
    show 16/10^8*(rho L N*h^3)*I.card = 16/10^8*(rho L N*(I.card*h^3)) by ring]
  have h₀ := s.pos
  refine s.firm hl hb _ he.nn he.unit (by positivity) he.point he.all ?_
  intro w hw hw'
  have hs (i) (hi : i ∈ I) : 7/4*rho L N*h^3 ≤ available N g β w (p i) := by
    have ht := hp i hi
    have hw₁ := ht.weak
    have hw₂ := ht.cost
    rw [hh] at hw₁ hw₂
    apply le_trans _ (s.donor_size hl hb w _ hw hw' ht.nn ht.mass hw₁ hw₂)
    linarith only [mul_le_mul_of_nonneg_left ht.size s.ρ.le,mul_nonneg s.ρ.le (pow_pos h₀ 3).le]
  rw [field_linear]
  simp only [Finset.sum_apply,sum_mul]
  rw [sum_comm]
  apply le_trans _ (sum_le_sum hs)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end BH

end

/-!
## The finite-difference cost of a clipped Gaussian
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem exp_trapezoid {a b : ℝ} (h : b ≤ a) :
    2*(Real.exp a - Real.exp b) ≤ (a-b)*(Real.exp a + Real.exp b) := by
  let f := fun x : ℝ => x*(Real.exp x + 1) - 2*(Real.exp x-1)
  have hf (x : ℝ) :
      HasDerivAt f (1+(x-1)*Real.exp x) x := by
    have he := ((hasDerivAt_id' x).mul ((Real.hasDerivAt_exp x).add_const 1)).sub
      (((Real.hasDerivAt_exp x).sub_const 1).const_mul 2)
    convert he using 1
    ring
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg hf fun x => by
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
    change 0 ≤ 1+(x-1)*Real.exp x
    linarith only [he]
  have hp := mul_le_mul_of_nonneg_right (hm (sub_nonneg.mpr h)) (Real.exp_pos b).le
  have he : Real.exp (a-b)*Real.exp b = Real.exp a := by
    rw [← Real.exp_add,sub_add_cancel]
  unfold f at hp
  rw [Real.exp_zero] at hp
  linarith only [hp,he,congrArg ((a-b) * ·) he]

theorem curve_step {c u v : ℝ} (hc : 0 ≤ c) :
    2*(Real.exp (-c*u)-Real.exp (-c*v))^2 ≤
      c*((Real.exp (-c*u))^2-(Real.exp (-c*v))^2)*(v-u) := by
  have he (x y : ℝ) (h : x ≤ y) :
      2*(Real.exp (-c*x)-Real.exp (-c*y))^2 ≤
        c*((Real.exp (-c*x))^2-(Real.exp (-c*y))^2)*(y-x) := by
    have hx := mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hc)
    linarith only [mul_le_mul_of_nonneg_right (exp_trapezoid hx)
      (sub_nonneg.mpr (Real.exp_le_exp.mpr hx))]
  rcases le_total u v with h|h
  · exact he _ _ h
  linarith only [he _ _ h]

def curveOn (c : ℝ) (z : Coord L) := Real.exp (-c*(radius z:ℝ)^2)
def clipped (h : ℝ) (z : Coord L) :=
  max (curveOn (1/(4*h^2)) z - Real.exp (-16)) 0

theorem radiusLift_sq (z : Coord L) : (radius z:ℝ)^2 = (z.valMinAbs:ℝ)^2 := by
  rw [radius, Nat.cast_natAbs,Int.cast_abs, sq_abs]

theorem radius_next (z : Coord L) : (radius (z+1):ℝ)^2 ≤ ((z.valMinAbs:ℝ)+1)^2 := by
  have hh := radius_min L (z.valMinAbs+1)
  rw [Int.cast_add,Int.cast_one,radius_cast] at hh
  simpa only [Nat.cast_natAbs,Int.cast_abs,Int.cast_add,Int.cast_one,sq_abs] using
    pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _)
      ((Nat.cast_le (α := ℝ)).mpr hh) 2

theorem radius_prev (z : Coord L) : (radius (z-1):ℝ)^2 ≤ ((z.valMinAbs:ℝ)-1)^2 := by
  have hh := radius_min L (z.valMinAbs-1)
  rw [Int.cast_sub,Int.cast_one,radius_cast] at hh
  simpa only [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_one,sq_abs] using
    pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _)
      ((Nat.cast_le (α := ℝ)).mpr hh) 2

theorem ring_diff (f q : Coord L → ℝ) :
    ∑ z, (f z-f (z+1))*(q (z+1)-q z) =
      ∑ z, f z * (q (z+1)+q (z-1)-2*q z) := by
  have he := Equiv.sum_comp (Equiv.addRight (1 : Coord L))
    (fun z => f z * (q z-q (z-1)))
  simp only [Equiv.coe_addRight,add_sub_cancel_right] at he
  simp only [sub_mul,sum_sub_distrib]
  rw [he,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  ring

theorem clipped_jump (h : ℝ) (z w : Coord L) :
    (clipped h z - clipped h w)^2 ≤
      (curveOn (1/(4*h^2)) z - curveOn (1/(4*h^2)) w)^2 := by
  have he := abs_max_sub_max_le_max
    (curveOn (1/(4*h^2)) z - Real.exp (-16)) 0
    (curveOn (1/(4*h^2)) w - Real.exp (-16)) 0
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  simpa only [clipped,sub_sub_sub_cancel_right,sub_self,abs_zero,max_eq_left (abs_nonneg (_ : ℝ)),
    sq_abs] using hh

theorem clip_energy (L : ℕ) (h : ℝ) :
    lineEnergy (clipped (L := L) h) ≤ 1/(4*h^2) * lineSize (curveOn (1/(4*h^2)) (L := L)) := by
  let c := 1/(4*h^2)
  let v := curveOn (L := L) c
  let q := fun z : Coord L => (radius z:ℝ)^2
  have hc : 0 ≤ c := by unfold c; positivity
  have he (z : Coord L) :
      2*(clipped h (z+1)-clipped h z)^2 ≤
       c*((v z)^2-(v (z+1))^2)*(q (z+1)-q z) := by
    rw [sub_sq_comm]
    apply le_trans _ (curve_step (u := q z) (v := q (z+1)) hc)
    exact mul_le_mul_of_nonneg_left (clipped_jump h z (z+1)) (by norm_num)
  have hh := sum_le_sum (s := univ) fun z _ => he z
  simp only [mul_assoc c,← mul_sum] at hh
  rw [ring_diff (fun z => v z ^2) q] at hh
  have hu (z : Coord L) : q (z+1)+q (z-1)-2*q z ≤ 2 := by
    unfold q
    rw [radiusLift_sq z]
    linarith only [radius_next z,radius_prev z]
  have hv := sum_le_sum (s := univ) fun z _ => mul_le_mul_of_nonneg_left (hu z) (sq_nonneg (v z))
  rw [← sum_mul] at hv
  change lineEnergy _ ≤ c*lineSize v
  unfold lineEnergy lineSize
  linarith only [hh,mul_le_mul_of_nonneg_left hv hc]

theorem curveOn_unit {c : ℝ} (hc : 0 ≤ c) (z : Coord L) :
    0 < curveOn c z ∧ curveOn c z ≤ 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hc) (sq_nonneg _))⟩

theorem clip_range (h : ℝ) (z : Coord L) :
    0 ≤ clipped h z ∧ clipped h z ≤ curveOn (1/(4*h^2)) z := by
  rw [clipped]
  exact ⟨le_max_right _ _,max_le (sub_le_self _ (Real.exp_pos _).le) (Real.exp_pos _).le⟩

theorem clip_unit (h : ℝ) (z : Coord L) : 0 ≤ clipped h z ∧ clipped h z ≤ 1 :=
  ⟨(clip_range h z).1,(clip_range h z).2.trans (curveOn_unit (by positivity) z).2⟩

end BH

end

/-!
## Lattice Gaussian mass and Dirichlet bounds
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def gauSum (b : ℝ) := 2*(∑' n, curve b n)-1

theorem gau_Z {b : ℝ} (hb : 0 < b) :
    HasSum (fun n : ℤ => curve b n.natAbs) (gauSum b) := by
  unfold gauSum
  rw [two_mul,show (1:ℝ) = curve b (0:ℤ).natAbs by simp [curve]]
  apply HasSum.of_nat_of_neg <;> simpa using (curve_sum hb).hasSum

theorem gau_size {b : ℝ} (hb : 0 < b) :
    Real.sqrt (Real.pi/b)-1 ≤ gauSum b ∧ gauSum b ≤ Real.sqrt (Real.pi/b)+1 := by
  unfold gauSum
  constructor <;> linarith only [(curve_gaussian hb).1,(curve_gaussian hb).2]

theorem lifted_inj (L : ℕ) : Function.Injective (fun z : Coord L => z.valMinAbs) := by
  intro x y he
  have hh := congrArg (fun a : ℤ => (a:Coord L)) he
  simpa only [radius_cast] using hh

theorem curveOn_sum (L : ℕ) {b : ℝ} (hb : 0 < b) :
    (∑ z : Coord L, curveOn b z) ≤ gauSum b := by
  rw [← (gau_Z hb).tsum_eq,← (hasSum_fintype (curveOn (L := L) b)).tsum_eq]
  exact Summable.tsum_le_tsum_of_inj _ (lifted_inj L)
    (fun _ _ => (Real.exp_pos _).le) (fun _ => le_rfl) (hasSum_fintype _).summable (gau_Z hb).summable

theorem curveOn_squares (L : ℕ) {b : ℝ} (hb : 0 < b) :
    lineSize (curveOn (L := L) b) ≤ gauSum (2*b) := by
  apply le_trans _ (curveOn_sum L (show 0 < 2*b by positivity))
  refine sum_le_sum fun z _ => ?_
  rw [curveOn,curveOn,sq,← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

theorem far_zero {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 8*h ≤ n) :
    max (curve (1/(4*h^2)) n - Real.exp (-16)) 0 = 0 := by
  rw [max_eq_right_iff,sub_nonpos,curve,Real.exp_le_exp]
  field_simp
  linarith only [pow_le_pow_left₀ (by positivity) hn 2]

theorem lower_gau {h : ℝ} (hh : 0 < h) (hl : 512*h ≤ L+3) :
    gauSum (2*(1/(4*h^2))) - (2*Real.exp (-16))*gauSum (1/(4*h^2)) ≤
      lineSize (clipped (L := L) h) := by
  let c := 1/(4*h^2)
  have hc : 0 < c := by unfold c;positivity
  let f := fun n : ℤ => max (curve c n.natAbs - Real.exp (-16)) 0 ^ 2
  have he (n : ℤ) (hn : n ∉ Set.range (fun z : Coord L => z.valMinAbs)) : f n = 0 := by
    have hm : 8*h ≤ n.natAbs := by
      by_contra! hx
      have hr : 2*n.natAbs < L+3 := by
        have : 2*(n.natAbs : ℝ) < L+3 := by linarith only [hx,hh,hl]
        exact_mod_cast this
      exact hn ⟨(n:Coord L),(ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by rw [Set.mem_Ioc]; omega⟩⟩
    unfold f c
    rw [far_zero hh hm,zero_pow (by decide : 2 ≠ 0)]
  have hs : HasSum f (lineSize (clipped (L := L) h)) :=
    ((lifted_inj L).hasSum_iff he).mp (hasSum_fintype _)
  refine hasSum_le (fun n => ?_) ((gau_Z (show 0 < 2*c by positivity)).sub
    ((gau_Z hc).mul_left (2*Real.exp (-16)))) hs
  have hu : curve (2*c) n.natAbs = (curve c n.natAbs)^2 := by
    rw [curve,curve,sq (Real.exp _),← Real.exp_add];congr 1;ring
  change curve (2*c) _ - 2*Real.exp (-16)*curve c _ ≤ _
  rw [hu]
  unfold f
  rcases le_total (curve c n.natAbs) (Real.exp (-16)) with hn|hn
  · rw [max_eq_right (sub_nonpos.mpr hn)]
    linarith only [mul_le_mul_of_nonneg_right hn
      (show 0 ≤ curve c n.natAbs from (Real.exp_pos _).le),sq_nonneg (curve c n.natAbs)]
  rw [max_eq_left (sub_nonneg.mpr hn)]
  linarith only [sq_nonneg (Real.exp (-16))]

theorem gau_bound {h : ℝ} (hh : 5000 ≤ h) :
    gauSum (1/(4*h^2)) ≤ 3546/1000*h ∧
    25063/10000*h ≤ gauSum (2*(1/(4*h^2))) ∧
    gauSum (2*(1/(4*h^2))) ≤ 2507/1000*h := by
  have hp : 0 < h := by linarith
  have h₁ := (gau_size (b := 1/(4*h^2)) (by positivity)).2
  have h₂ := gau_size (b := 2*(1/(4*h^2))) (by positivity)
  rw [show Real.pi/(1/(4*h^2)) = 4*Real.pi*h^2 by field_simp] at h₁
  rw [show Real.pi/(2*(1/(4*h^2))) = 2*Real.pi*h^2 by field_simp;ring] at h₂
  have ha : Real.sqrt (4*Real.pi*h^2) ≤ 35455/10000*h := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_d20.le (sq_nonneg h),sq_nonneg h]⟩
  have hb : Real.sqrt (2*Real.pi*h^2) ≤ 25068/10000*h := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_d20.le (sq_nonneg h),sq_nonneg h]⟩
  have hc : 25065/10000*h ≤ Real.sqrt (2*Real.pi*h^2) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d20.le (sq_nonneg h),sq_nonneg h]
  exact ⟨by linarith only [ha,h₁,hh], by linarith only [hc,h₂.1,hh],
    by linarith only [hb,h₂.2,hh]⟩

theorem clipped_size {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) :
    2506/1000*h ≤ lineSize (clipped (L := L) h) ∧
    lineSize (clipped (L := L) h) ≤ 2507/1000*h ∧
    (∑ z : Coord L, clipped h z) ≤ 3546/1000*h ∧
    lineEnergy (clipped (L := L) h) ≤ 1/(4*h^2) * (2507/1000*h) := by
  obtain ⟨h₁,h₂,h₃⟩ := gau_bound hh
  have hp : 0 < h := by linarith
  have hc := (curveOn_squares L (b := 1/(4*h^2)) (by positivity)).trans h₃
  have hv : Real.exp (-16) ≤ 1/60000 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have he := exp_nat_lower 16
    norm_num at he
    linarith
  refine ⟨?_,?_,?_,(clip_energy _ _).trans (mul_le_mul_of_nonneg_left hc (by positivity))⟩
  · apply le_trans _ (lower_gau hp hl)
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-16)).le,
      mul_le_mul_of_nonneg_right hv hp.le,hp]
  · apply le_trans _ hc
    exact sum_le_sum fun z _ => pow_le_pow_left₀ (clip_range h z).1 (clip_range h z).2 _
  exact (sum_le_sum fun z _ => (clip_range h z).2).trans
    ((curveOn_sum _ (by positivity)).trans h₁)

def cloud (L : ℕ) (h : ℝ) := cubical (clipped (L := L) h)

theorem cloud_unit (h : ℝ) (x : Site L) : 0 ≤ cloud L h x ∧ cloud L h x ≤ 1 :=
  cubical_unit (clip_unit h) x

theorem cloud_size {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) :
    157/10*h^3 ≤ weightSize (cloud L h) ∧ weightSize (cloud L h) ≤ 16*h^3 ∧
    (∑ x, cloud L h x)^2 ≤ 140*h^3 * weightSize (cloud L h) ∧
    cloud L h ⬝ᵥ lap L *ᵥ cloud L h ≤ 752/1000*(h^2)⁻¹ * weightSize (cloud L h) := by
  have hp : 0 < h := by linarith
  let v := clipped (L := L) h
  obtain ⟨lo,hi,hs,he⟩ := clipped_size hh hl
  have h₁ := pow_le_pow_left₀ (by positivity) lo 3
  have h₂ := pow_le_pow_left₀ (le_trans (by positivity) lo) hi 3
  have h₃ := pow_le_pow_left₀ (sum_nonneg fun z _ => (clip_unit h z).1) hs 6
  have hh' : (∑ x, cloud L h x) = (∑ z, v z)^3 := by
    have ht := Fintype.prod_sum (κ := fun _ : Axis => Coord L) (fun _ z => v z)
    simp only [prod_const,card_univ,Axis,Fintype.card_fin] at ht
    exact ht.symm
  rw [hh',← pow_mul,show (3:ℕ)*2=6 by rfl,cloud,cubical_size,lap_form]
  refine ⟨by linarith only [h₁,pow_pos hp 3],by linarith only [h₂,pow_pos hp 3],?_,?_⟩
  · unfold v
    linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (pow_pos hp 3).le,pow_pos hp 6]
  simp only [cubical_axis,sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have hv : 3*lineEnergy v ≤ 752/1000*(h^2)⁻¹*lineSize v := by
    apply le_trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3))
    apply le_trans _ (mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ 752/1000*(h^2)⁻¹))
    field_simp
    norm_num
  change 3*(lineSize v^2*lineEnergy v) ≤ 752/1000*(h^2)⁻¹*lineSize v^3
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (lineSize v))]

end BH

end

/-!
## Pointwise Laplacian and edge estimates for the Gaussian trial
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem symmetric_growth (x : ℝ) : 2+x^2/4 ≤ Real.exp x+Real.exp (-x) := by
  have he : (x/2)^2 ≤ (Real.exp (x/2)-Real.exp (-(x/2)))^2 := by
    rcases le_total 0 x with h|h
    · apply pow_le_pow_left₀ (by positivity)
      linarith only [Real.add_one_le_exp (x/2),
        Real.exp_le_one_iff.mpr (by linarith : -(x/2) ≤ 0)]
    rw [← neg_sq (x/2),sub_sq_comm]
    apply pow_le_pow_left₀ (by linarith)
    linarith only [Real.add_one_le_exp (-(x/2)),
      Real.exp_le_one_iff.mpr (by linarith : x/2 ≤ 0)]
  rw [sub_sq,sq (Real.exp _),sq (Real.exp _),mul_assoc 2,
    ← Real.exp_add,← Real.exp_add,← Real.exp_add,add_neg_cancel,Real.exp_zero,add_halves,
    show -(x/2)+-(x/2) = -x by ring] at he
  linarith only [he]

theorem cut_pressure {c v x : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) (hv : 0 ≤ v)
    (hh : 4*c ≤ x^2/4 ∨ 4*Real.exp (-16) ≤ v) :
    2*v - v*Real.exp (-c)*(Real.exp x+Real.exp (-x)) ≤
      8/3*c*(v - Real.exp (-16)) ∨
    2*v - v*Real.exp (-c)*(Real.exp x+Real.exp (-x)) ≤ 0 := by
  have hm := mul_le_mul_of_nonneg_left (symmetric_growth x)
    (mul_nonneg hv (Real.exp_pos (-c)).le)
  rcases hh with h|h
  · right
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-c)) (show 0 ≤ 2+4*c by positivity)
    have hu := mul_le_mul_of_nonneg_right h (Real.exp_pos (-c)).le
    have hs : 2 ≤ Real.exp (-c)*(2+x^2/4) := by
      linarith only [he,hu,mul_le_mul_of_nonneg_left hc' hc.le]
    linarith only [hm,mul_le_mul_of_nonneg_left hs hv]
  left
  linarith only [hm,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-c)) hv,
    mul_le_mul_of_nonneg_left h hc.le,mul_nonneg (mul_nonneg hv
      (Real.exp_pos (-c)).le) (sq_nonneg x)]

theorem clip_lap {h : ℝ} (hh : 5000 ≤ h) (z : Coord L) :
    2 * clipped h z - (clipped h (z+1) + clipped h (z-1)) ≤
      2/3*(h^2)⁻¹ * clipped h z := by
  let c := 1/(4*h^2)
  let u := (z.valMinAbs:ℝ)
  let v := curveOn c z
  let a := 2*c*u
  have hp : 0 < h := by linarith
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hr : v = Real.exp (-c*u^2) := by rw [show v = curveOn c z from rfl,curveOn,radiusLift_sq]
  have hi : 4*c ≤ a^2/4 ∨ 4*Real.exp (-16) ≤ v := by
    by_cases hx : 4 ≤ c*u^2
    · left; unfold a
      linarith only [mul_le_mul_of_nonneg_left hx hc.le]
    right
    rw [hr]
    have he := Real.exp_le_exp.mpr (show -16+12 ≤ -c*u^2 by linarith)
    rw [Real.exp_add] at he
    linarith only [he,mul_le_mul_of_nonneg_left (Real.add_one_le_exp 12)
      (Real.exp_pos (-16)).le,Real.exp_pos (-16)]
  have h₁ : v*Real.exp (-c)*Real.exp (-a) ≤ curveOn c (z+1) := by
    rw [hr,curveOn,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    unfold a u
    linarith only [mul_le_mul_of_nonneg_left (radius_next z) hc.le]
  have h₂ : v*Real.exp (-c)*Real.exp a ≤ curveOn c (z-1) := by
    rw [hr,curveOn,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    unfold a u
    linarith only [mul_le_mul_of_nonneg_left (radius_prev z) hc.le]
  have ht := cut_pressure (v := v) hc hc' (Real.exp_pos _).le hi
  by_cases hz : clipped h z = 0
  · rw [hz,mul_zero,mul_zero,zero_sub]
    exact neg_nonpos.mpr (add_nonneg (clip_unit _ _).1 (clip_unit _ _).1)
  have hd : clipped h z = v - Real.exp (-16) := max_eq_left (le_of_not_ge
    (fun hx => hz (max_eq_right hx)))
  have hx (y : Coord L) : curveOn c y - Real.exp (-16) ≤ clipped h y := le_max_left _ _
  rw [show (2/3:ℝ)*(h^2)⁻¹ = 8/3*c by unfold c; ring, hd]
  have hpos : 0 ≤ 8/3*c*(v-Real.exp (-16)) := by
    rw [← hd]; exact mul_nonneg (by positivity) (clip_unit _ _).1
  rcases ht with ht|ht <;> linarith only [ht,hpos,h₁,h₂,hx (z+1),hx (z-1)]

theorem curve_diff {h : ℝ} (hh : 5000 ≤ h) {x y : Coord L}
    (hy : (radius y : ℝ) ≤ radius x + 1) :
    curveOn (1/(4*h^2)) x - curveOn (1/(4*h^2)) y ≤ 2/h := by
  let u : ℝ := radius x
  let v : ℝ := radius y
  let c := 1/(4*h^2)
  have hp : 0 < h := by linarith
  have hc : 0 < c := by unfold c; positivity
  have hy' : v^2 ≤ (u+1)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hy 2
  have hx := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-c*(v^2-u^2)))
    (Real.exp_pos (-c*u^2)).le
  rw [← Real.exp_add,show -c*u^2+ -c*(v^2-u^2) = -c*v^2 by ring] at hx
  have hh' : c*(2*u+1) ≤ (2/h)*(1+c*u^2) := by
    unfold c
    field_simp
    linarith only [sq_nonneg u,sq_nonneg (u-h),mul_le_mul_of_nonneg_right hh hp.le,hp]
  have ht := (mul_le_mul_of_nonneg_right hy' hc.le)
  have he : c*(v^2-u^2) ≤ 2/h * Real.exp (c*u^2) := by
    linarith only [hh',ht,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c*u^2))
      (show 0 ≤ 2/h by positivity)]
  have hs := mul_le_mul_of_nonneg_right he (Real.exp_pos (-c*u^2)).le
  rw [mul_assoc (2/h),← Real.exp_add,show c*u^2+ -c*u^2 = 0 by ring,Real.exp_zero] at hs
  change Real.exp (-c*u^2)-Real.exp (-c*v^2) ≤ _
  linarith only [hx,hs]

theorem radius_one_bound (L : ℕ) : radius (1:Coord L) ≤ 1 := by
  simpa using radius_min L 1

theorem radius_front (z : Coord L) : radius (z+1) ≤ radius z + 1 :=
  (radius_add _ _).trans (Nat.add_le_add_left (radius_one_bound L) _)

theorem radius_back (z : Coord L) : radius (z-1) ≤ radius z + 1 := by
  rw [sub_eq_add_neg]
  apply le_trans (radius_add _ _)
  rw [radius_neg]
  exact Nat.add_le_add_left (radius_one_bound L) _

theorem clip_front {h : ℝ} (hh : 5000 ≤ h) (z : Coord L) :
    (clipped h (z+1)-clipped h z)^2 ≤ (2/h)^2 := by
  have hi := radius_back (z+1)
  rw [add_sub_cancel_right] at hi
  apply (clipped_jump _ _ _).trans
  have he : |curveOn (1/(4*h^2)) (z+1)-curveOn (1/(4*h^2)) z| ≤ 2/h :=
    abs_le.mpr ⟨by
      rw [neg_le,neg_sub]
      exact curve_diff hh (by exact_mod_cast radius_front z),
      curve_diff hh (by exact_mod_cast hi)⟩
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2

theorem cloud_lap {h : ℝ} (hh : 5000 ≤ h) (x : Site L) :
    (lap L *ᵥ cloud L h) x ≤ 2*(h^2)⁻¹ * cloud L h x := by
  let v := clipped (L := L) h
  have he (j : Axis) : (2-2/3*(h^2)⁻¹)*cloud L h x ≤
      cloud L h (x+step L j) + cloud L h (x-step L j) := by
    let P := ∏ k ∈ univ.erase j, v (x k)
    have hp : 0 ≤ P := prod_nonneg fun _ _ => (clip_unit _ _).1
    have hu : cloud L h x = P*v (x j) :=
      (prod_erase_mul _ (fun k => v (x k)) (mem_univ j)).symm
    have hv : cloud L h (x-step L j) = P * v (x j - 1) := by
      rw [cloud,cubical,← prod_erase_mul _ _ (mem_univ j)]
      simp only [step,Pi.sub_apply,Pi.single_eq_same]
      congr 1
      apply prod_congr rfl
      intro k hk
      simp [v,Pi.single_eq_of_ne (mem_erase.mp hk).1]
    have hq : cloud L h (x+step L j) - cloud L h x =
        P*(v (x j+1)-v (x j)) := cubical_step _ _ _
    have hz : 2*v (x j) - (v (x j + 1) + v (x j - 1)) ≤ 2/3*(h^2)⁻¹*v (x j) :=
      clip_lap hh _
    rw [hu] at hq
    rw [hu,hv]
    linarith only [hq,mul_le_mul_of_nonneg_left hz hp]
  have ht := sum_le_sum (s := univ) fun j _ => he j
  simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht
  rw [lap_vec]
  linarith only [ht]

theorem cloud_grad {h : ℝ} (hh : 5000 ≤ h) (x : Site L) :
    fgrad (cloud L h) x ≤ 24*(h^2)⁻¹ := by
  have hf (z : Site L) (j : Axis) :
      (cloud L h (z+step L j)-cloud L h z)^2 ≤ (2/h)^2 := by
    rw [cloud,cubical_step,mul_pow]
    apply le_trans _ (clip_front hh (z j))
    apply mul_le_of_le_one_left (sq_nonneg _)
    rw [← prod_pow]
    apply (prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun k _ =>
      pow_le_one₀ (clip_unit h (z k)).1 (clip_unit h (z k)).2)).trans
    simp
  have hr (j : Axis) : (cloud L h x-cloud L h (x-step L j))^2 ≤ (2/h)^2 := by
    simpa only [sub_add_cancel] using hf (x-step L j) j
  rw [fgrad,neighbors_apply x (fun y => (cloud L h x - cloud L h y)^2)]
  have ht := sum_le_sum (s := univ) fun j _ => add_le_add
    ((sub_sq_comm _ _).le.trans (hf x j)) (hr j)
  simp only [sum_const,card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,Nat.cast_ofNat] at ht
  rw [div_pow,div_eq_mul_inv] at ht
  linarith only [ht]

end BH

end

/-!
## Tilted upper bounds for the split walk
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem gaussian_linear {n t a : ℝ} (ht : 0 < t) (hn : 1 ≤ n) :
    -(4999/5000)*n*(n-1)/(4*t) ≤ 1001/1000*t*a^2 + a - n*a := by
  field_simp
  linarith only [hn,sq_nonneg (n-1 - (10000/4999)*t*a),sq_nonneg (t*a)]

theorem skellam_tilt {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (ha' : a ≤ 1/100) (n : ℕ) :
    skellam t n ≤ skellam t 0 * Real.exp (1001/1000*t*a^2 + 2*a - n*a) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,sub_zero]
    exact le_mul_of_one_le_right (skellam_nn ht.le _) (Real.one_le_exp_iff.mpr (by positivity))
  | succ n ih =>
    rw [Nat.cast_add_one]
    rcases le_total ((n:ℝ)/(2*t)) (1/50) with h|h
    · apply (skellam_decr ht (Nat.le_succ n)).trans
      have he : (4999/5000:ℝ)^2*(1+((n:ℝ)/(2*t))^2) ≤ 1 := by
        linarith only [pow_le_pow_left₀ (by positivity) h 2]
      apply (skellam_max ht he).trans
      apply mul_le_mul_of_nonneg_left _ (skellam_nn ht.le 0)
      apply Real.exp_le_exp.mpr
      rcases Nat.eq_zero_or_pos n with hn|hn
      · subst n
        simp only [Nat.cast_zero,mul_zero,zero_mul,zero_div,zero_add,one_mul]
        linarith only [ha,mul_nonneg ht.le (sq_nonneg a)]
      exact le_trans (gaussian_linear (a := a) ht (by exact_mod_cast hn : (1:ℝ) ≤ n))
        (le_of_eq (by ring))
    · have hl : stepRatio t n ≤ Real.exp (-a) := by
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        apply le_trans _ (Real.arsinh_le_arsinh.mpr h)
        have hb := asinh_bottom (x := 1/50) (b := 1/2) (by norm_num) (by norm_num)
        linarith only [ha',hb]
      apply (skellam_ratios ht n).2.trans
      apply (mul_le_mul hl ih (skellam_nn ht.le n) (Real.exp_pos _).le).trans
      rw [mul_left_comm,← Real.exp_add]
      exact le_of_eq (by congr 2;ring)

theorem periodic_tilt {h t a : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (ht : 0 < t)
    (ht' : t ≤ 4*h^2) (ha : 0 ≤ a) (ha' : a ≤ 1/100) (x : Coord L) :
    periodic L t x ≤ skellam t 0 *
      (Real.exp (1001/1000*t*a^2 + 2*a - radius x*a) + Real.exp (-600)) := by
  rw [mul_add]
  exact (periodic_upper hh hl ht ht' x).trans
    (add_le_add_left (skellam_tilt ht ha ha' _) _)

theorem central_medium {t : ℝ} (ht : 3 ≤ t) :
    skellam t 0 * Real.sqrt (1+t) ≤ 1 := by
  have hp : 0 < t := by linarith
  have hv : 3+Real.sqrt (1+t) ≤ Real.sqrt (4*Real.pi*t) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d20.le hp.le,ht,
      Real.sq_sqrt (by positivity : 0 ≤ 1+t),sq_nonneg (Real.sqrt (1+t)-2)]
  linarith only [central_upper hp,mul_le_mul_of_nonneg_right hv (skellam_nn hp.le 0)]

theorem tilt_floor {x y : ℝ} (hx : -250 ≤ x) (hy : y ≤ x) :
    Real.exp y + Real.exp (-600) ≤ 101/100 * Real.exp x := by
  have he := Real.add_one_le_exp (x+600)
  have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (-600)).le
  rw [← Real.exp_add,add_neg_cancel_right] at hh
  linarith only [hh,Real.exp_le_exp.mpr hy,mul_le_mul_of_nonneg_right hx
    (Real.exp_pos (-600)).le,Real.exp_pos (-600)]

theorem periodic_cap {h t a r : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (ht : 0 < t)
    (ht' : t ≤ 4*h^2) (ha : 0 ≤ a) (ha' : a ≤ 1/100) (hr : r*a ≤ 250) (x : Coord L) :
    periodic L t x ≤ 101/100 * skellam t 0 *
      Real.exp (1001/1000*t*a^2 + 2*a - min r (radius x)*a) := by
  have h₀ := mul_le_mul_of_nonneg_right (min_le_left r (radius x:ℝ)) ha
  have h₁ := mul_le_mul_of_nonneg_right (min_le_right r (radius x:ℝ)) ha
  apply (periodic_tilt hh hl ht ht' ha ha' x).trans
  rw [mul_comm (101/100:ℝ),mul_assoc (skellam t 0)]
  apply mul_le_mul_of_nonneg_left _ (skellam_nn ht.le _)
  exact tilt_floor (by linarith only [h₀,hr,ha,mul_nonneg ht.le (sq_nonneg a)])
    (by linarith only [h₁])

theorem center_ratio {s t : ℝ} (hs : 250000 ≤ s) (hst : s ≤ t) (ht : t ≤ 2*s) :
    skellam s 0 ≤ 3/2 * skellam t 0 := by
  have hs' : 0 < s := by linarith
  have ht' : 0 < t := hs'.trans_le hst
  have he : Real.sqrt t ≤ 10/7 * Real.sqrt s := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hs'.le]
    exact ⟨by positivity,by linarith⟩
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr ht')
  linarith only [(central_band hs).2,(central_band (hs.trans hst)).1,
    mul_le_mul_of_nonneg_left he (skellam_nn hs'.le 0)]

end BH

end

/-!
## Reflected endpoint comparison on periodic intervals
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def Zone (y : Site L) (r : ℕ) (x : Site L) : Prop :=
  ∀ j, radius ((y-x) j) < r

theorem period_skip {t : ℝ} (ht : 0 < t) {z : Coord L} {r : ℕ} (hz : r ≤ radius z) :
    periodic L t z ≤ periodic L t (z+↑(2*r)) + periodic L t (z-↑(2*r)) := by
  have he := periodic_series (L := L) ht.le z.valMinAbs
  have hh := (periodic_series (L := L) ht.le (z.valMinAbs + ↑(2*r))).add
    (periodic_series (L := L) ht.le (z.valMinAbs - ↑(2*r)))
  rw [radius_cast] at he
  rw [Int.cast_add,Int.cast_sub,radius_cast,Int.cast_natCast] at hh
  refine hasSum_le (fun k => ?_) he hh
  let u : ℤ := z.valMinAbs + ((L+3:ℕ):ℤ) * k
  have hu : r ≤ u.natAbs := by
    have h := radius_min L u
    rw [show (u : Coord L) = z by
      simp only [u,Int.cast_add,radius_cast,Int.cast_mul,Int.cast_natCast,
        ZMod.natCast_self,zero_mul,add_zero]] at h
    exact hz.trans h
  change skellam t u.natAbs ≤ _ + _
  by_cases hs : 0 ≤ u
  · apply le_add_of_nonneg_of_le (skellam_nn ht.le _)
    apply skellam_decr ht
    unfold u at *
    omega
  · apply le_add_of_le_of_nonneg _ (skellam_nn ht.le _)
    apply skellam_decr ht
    unfold u at *
    omega

def mirror (r : ℕ) (j : Axis) (b : Bool) : Site L :=
  Pi.single j (if b then (↑(2*r:ℕ) : Coord L) else -↑(2*r:ℕ))

def lost (t : ℝ) (r : ℕ) (x y : Site L) :=
  ∑ j, ∑ b, walk L t x (y+mirror r j b)

def otherAxes (t : ℝ) (x y : Site L) (j : Axis) :=
  ∏ k ∈ univ.erase j, periodic L t ((y-x) k)

theorem otherAxes_nn {t : ℝ} (ht : 0 < t) (x y : Site L) (j : Axis) :
    0 ≤ otherAxes t x y j := prod_nonneg fun _ _ => (periodic_pos ht _).le

theorem focus_axis {t : ℝ} (ht : 0 ≤ t) (x y : Site L) (j : Axis) :
    walk L t x y = periodic L t ((y-x) j) * otherAxes t x y j := by
  rw [walk_product ht, otherAxes, mul_prod_erase _ (fun k => periodic L t ((y-x) k)) (mem_univ j)]

theorem focus_mirror {t : ℝ} (ht : 0 ≤ t) (r : ℕ) (x y : Site L) (j : Axis) (b : Bool) :
    walk L t x (y+mirror r j b) =
      periodic L t ((y-x) j + (if b then ↑(2*r:ℕ) else -↑(2*r:ℕ))) *
        otherAxes t x y j := by
  rw [focus_axis ht _ _ j]
  congr 1
  · simp only [Pi.sub_apply,Pi.add_apply,mirror,Pi.single_eq_same,add_sub_right_comm]
  apply prod_congr rfl
  intro k hk
  simp only [Pi.sub_apply,Pi.add_apply,mirror,Pi.single_eq_of_ne (mem_erase.mp hk).1,add_zero]

theorem lost_nn {t : ℝ} (ht : 0 ≤ t) (r : ℕ) (x y : Site L) :
    0 ≤ lost t r x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => walk_nonneg ht _ _

theorem outside_loss {t : ℝ} (ht : 0 < t) {r : ℕ} {x y : Site L} (hx : ¬ Zone y r x) :
    walk L t x y ≤ lost t r x y := by
  unfold Zone at hx
  push Not at hx
  obtain ⟨j,hj⟩ := hx
  refine le_trans ?_ (single_le_sum (f := fun k => ∑ b, walk L t x (y+mirror r k b))
    (fun _ _ => sum_nonneg fun _ _ => walk_nonneg ht.le _ _) (mem_univ j))
  rw [Fintype.sum_bool,focus_mirror ht.le,focus_mirror ht.le,focus_axis ht.le _ y j,
    ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (otherAxes_nn ht _ _ _)
  simpa only [Bool.false_eq_true,ite_false,ite_true,sub_eq_add_neg] using period_skip ht hj

theorem far_periodic {h t a : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    (ht : 0 < t) (ht' : t ≤ 4*h^2) (z u : Coord L)
    (ha : 0 ≤ a) (ha' : a ≤ t/50) (ha'' : a^2 ≤ 500*t)
    (hr : (radius z:ℝ)^2+60*t ≤ a^2) (hu : a ≤ radius u) :
    10000 * periodic L t u ≤ periodic L t z := by
  let q := a/(2*t)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1/100 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hb : a*q ≤ 250 := by
    unfold q
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hx := periodic_cap hh hl ht ht' hq hq' hb u
  rw [min_eq_left hu] at hx
  have hz : (radius z:ℝ) ≤ a := le_of_sq_le_sq (by linarith only [hr,ht]) ha
  have he : 1001/1000*t*q^2+2*q-a*q ≤ -14 + (-(radius z:ℝ)*(radius z+1)/(4*t)) := by
    unfold q
    field_simp
    linarith only [ha',ha'',hr,hz,ht]
  have hr' : Real.exp (-14) ≤ 1/11000 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h := exp_nat_lower 14
    norm_num at h
    linarith
  have ht₀ := skellam_nn ht.le 0
  apply le_trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  apply le_trans _ ((skellam_min ht _).trans (periodic_lower ht.le z))
  have hd := Real.exp_le_exp.mpr he
  rw [Real.exp_add] at hd
  linarith only [mul_le_mul_of_nonneg_left hd ht₀,
    mul_le_mul_of_nonneg_right hr' (mul_nonneg ht₀
      (Real.exp_pos (-(radius z:ℝ)*(radius z+1)/(4*t))).le),
    mul_nonneg ht₀ (Real.exp_pos (-(radius z:ℝ)*(radius z+1)/(4*t))).le]

theorem radius_nat {r : ℕ} (hr : 2*r ≤ L+3) : radius (r : Coord L) = r := by
  unfold radius
  rw [(ZMod.valMinAbs_spec (r : Coord L) (r:ℤ)).mpr ⟨by simp,by
    rw [Set.mem_Ioc]; omega⟩,Int.natAbs_natCast]

theorem reflected_radius {r : ℕ} (hr : 4*r ≤ L+3) (z : Coord L) (b : Bool) :
    2*r ≤ radius z + radius (z + if b then (↑(2*r:ℕ) : Coord L) else -↑(2*r:ℕ)) := by
  let q : Coord L := if b then ↑(2*r:ℕ) else -↑(2*r:ℕ)
  have hh : radius q = 2*r := by
    unfold q
    split <;> simp only [radius_neg,radius_nat (r := 2*r) (L := L) (by omega)]
  have h := radius_add (-z) (z+q)
  rw [neg_add_cancel_left,hh,radius_neg] at h
  exact h

structure Buffered (t : ℝ) (r : ℕ) (x y : Site L) : Prop where
  size : 4*r ≤ L+3
  inner : Zone y r x
  far : ∀ j, ∃ a : ℝ, 0 ≤ a ∧ a ≤ t/50 ∧ a^2 ≤ 500*t ∧
    (radius ((y-x) j):ℝ)^2+60*t ≤ a^2 ∧ a+(radius ((y-x) j):ℝ) ≤ 2*r

theorem loss_le {h t : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    (ht : 0 < t) (ht' : t ≤ 4*h^2) {r : ℕ} {x y : Site L} (hb : Buffered t r x y) :
    lost t r x y ≤ walk L t x y / 1000 := by
  have he (j : Axis) (b : Bool) :
      walk L t x (y+mirror r j b) ≤ walk L t x y / 10000 := by
    rw [le_div_iff₀ (by norm_num),mul_comm,focus_mirror ht.le,focus_axis ht.le _ y j,
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (otherAxes_nn ht _ _ _)
    obtain ⟨a,ha,hu,hv,hz,hd⟩ := hb.far j
    refine far_periodic hh hl ht ht' _ _ ha hu hv hz ?_
    have hs := reflected_radius hb.size ((y-x) j) b
    have hq := (Nat.cast_le (α := ℝ)).mpr hs
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hq
    linarith only [hd,hq]
  apply (sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun b _ => he j b).trans
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Axis,Fintype.card_fin,
    Nat.cast_ofNat]
  linarith only [walk_nonneg ht.le x y]

end BH

end

/-!
## Total variation, translated maxima and smoothing with only local mass control
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def rise (t : ℝ) (z : ℤ) :=
  max (skellam t (z+1).natAbs - skellam t z.natAbs) 0

variable {t : ℝ}

theorem rise_sum (ht : 0 < t) : HasSum (rise t) (skellam t 0) := by
  have hs := even_sum (skellam_total ht.le)
  have hp : HasSum (fun k => skellam t k - skellam t (k+1)) (skellam t 0) := by
    have hh := hs.sub ((hasSum_nat_add_iff' 1).mpr hs)
    rw [sum_range_one,sub_sub_cancel] at hh
    exact hh
  have hq : HasSum (fun n : ℕ => (0:ℝ)) 0 := hasSum_zero
  rw [← zero_add (skellam t 0)]
  apply (hq.int_rec hp).congr_fun
  intro n
  cases n with
  | ofNat k =>
    change max (skellam t (k+1) - skellam t k) 0 = 0
    exact max_eq_right (sub_nonpos.mpr (skellam_decr ht (Nat.le_succ _)))
  | negSucc k =>
    rw [rise,show (Int.negSucc k+1).natAbs = k by omega,Int.natAbs_negSucc]
    exact max_eq_left (sub_nonneg.mpr (skellam_decr ht (Nat.le_succ _)))

theorem period_rise (ht : 0 < t) (z : Coord L) :
    max (periodic L t (z+1)-periodic L t z) 0 ≤
      ∑' k : ((fun n : ℤ => (n : Coord L)) ⁻¹' {z}), rise t k := by
  let S := (fun n : ℤ => (n : Coord L)) ⁻¹' {z}
  let T := (fun n : ℤ => (n : Coord L)) ⁻¹' {z+1}
  let e : S ≃ T := (Equiv.addRight (1:ℤ)).subtypeEquiv fun n => by
    simp [Equiv.addRight,S,T]
  have hs (u : Coord L) : HasSum (fun k : ((fun n : ℤ => (n : Coord L)) ⁻¹' {u}) =>
      skellam t k.val.natAbs) (periodic L t u) := by
    have hh := (skellam_total ht.le).summable.subtype
      (fun n : ℤ => n ∈ ((fun n : ℤ => (n : Coord L)) ⁻¹' {u}))
    apply hh.hasSum_iff.mpr
    change (∑' k : ((fun n : ℤ => (n : Coord L)) ⁻¹' {u}), skellam t k.val.natAbs) = _
    rw [_root_.tsum_subtype _ (fun n : ℤ => skellam t n.natAbs)]
    simp only [Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,periodic]
  have hh := (e.hasSum_iff.mpr (hs (z+1))).sub (hs z)
  apply max_le
  · exact hasSum_le (fun n => le_max_left _ _) hh
      ((rise_sum ht).summable.subtype (fun n => n ∈ S)).hasSum
  · exact tsum_nonneg fun _ => le_max_right _ _

theorem period_variation (L : ℕ) (ht : 0 < t) :
    ∑ z : Coord L, max (periodic L t (z+1)-periodic L t z) 0 ≤ skellam t 0 := by
  have h := ((rise_sum ht).tsum_fiberwise (fun n : ℤ => (n : Coord L))).tsum_eq
  rw [tsum_fintype] at h
  exact (sum_le_sum (s := univ) fun z _ => period_rise ht z).trans_eq h

def railMax (n : ℕ) (t : ℝ) (z : Coord L) :=
  periodic L t z + ∑ i ∈ range n, max (periodic L t (z+i+1) - periodic L t (z+i)) 0

theorem railMax_ge {m n : ℕ} (hm : m ≤ n) (t : ℝ) (z : Coord L) :
    periodic L t (z+m) ≤ railMax n t z := by
  have h : periodic L t (z+m) ≤ railMax m t z := by
    clear hm
    induction m with
    | zero => simp [railMax]
    | succ m ih =>
      rw [Nat.cast_add_one,← add_assoc,railMax,sum_range_succ,← add_assoc]
      rw [railMax] at ih
      linarith only [ih,le_max_left (periodic L t (z+m+1) - periodic L t (z+m)) 0]
  exact h.trans (add_le_add_right (sum_le_sum_of_subset_of_nonneg (range_mono hm)
    (fun _ _ _ => le_max_right _ _)) _)

theorem railMax_sum (L n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ z : Coord L, railMax n t z ≤ 1+n*skellam t 0 := by
  simp only [railMax,sum_add_distrib,periodic_sum L ht.le]
  rw [sum_comm]
  apply add_le_add_right
  rw [← nsmul_eq_mul,← card_range n,← sum_const,card_range]
  apply sum_le_sum
  intro i _
  exact (Equiv.sum_comp (Equiv.addRight (i : Coord L))
    (fun z => max (periodic L t (z+1)-periodic L t z) 0)).le.trans (period_variation L ht)

def screen (n : ℕ) (t : ℝ) (x : Site L) := ∏ j, railMax n t (x j)

theorem railMax_nn (n : ℕ) {t : ℝ} (ht : 0 < t) (z : Coord L) : 0 ≤ railMax n t z :=
  add_nonneg (periodic_pos ht _).le (sum_nonneg fun _ _ => le_max_right _ _)

theorem screen_nn (n : ℕ) {t : ℝ} (ht : 0 < t) (x : Site L) : 0 ≤ screen n t x :=
  prod_nonneg fun _ _ => railMax_nn _ ht _

theorem screen_max {n : ℕ} {t : ℝ} (ht : 0 < t) {x : Site L} (hx : x ∈ cube L n)
    (z y : Site L) :
    walk L t z (y+x) ≤ screen n t (y-z) := by
  rw [walk_product ht.le,screen,add_sub_right_comm]
  apply Finset.prod_le_prod₀ (fun j _ => (periodic_pos ht _).le)
  intro j _
  rw [Pi.add_apply]
  have h := railMax_ge ((cube_mem _ _).mp hx j).le t ((y-z) j)
  rwa [ZMod.natCast_zmod_val] at h

theorem screen_sum (L n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ x : Site L, screen n t x ≤ (1+n*skellam t 0)^3 := by
  unfold screen
  rw [← Fintype.prod_sum (κ := fun _ : Axis => Coord L) (fun _ x => railMax n t x)]
  simp only [prod_const,card_univ,Axis,Fintype.card_fin]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => railMax_nn _ ht _) (railMax_sum L _ ht) _

def Sparse (n : ℕ) (f : Landscape L) (A : ℝ) : Prop :=
  ∀ y, ∑ x ∈ cube L n, f (y+x) ≤ A

theorem screen_translate (x u : Site L) (t : ℝ) (f : Landscape L) :
    ∑ y, walk L t x (y+u)*f (y+u) = diffuse t f x :=
  Equiv.sum_comp (Equiv.addRight u) (fun y => walk L t x y * f y)

theorem Sparse.smooth {n : ℕ} (hn : n ≤ L+3) {A t : ℝ} (ha : 0 ≤ A) (ht : 0 < t)
    {f : Landscape L} (hf : ∀ x, 0 ≤ f x) (hs : Sparse n f A) (x : Site L) :
    (n:ℝ)^3*diffuse t f x ≤ (1+n*skellam t 0)^3 * A := by
  have hu (y : Site L) :
      (∑ u ∈ cube L n, walk L t x (y+u)*f (y+u)) ≤ screen n t (y-x)*A := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hs y) (screen_nn _ ht (y-x)))
    rw [Finset.mul_sum]
    exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (screen_max ht hu x y) (hf _)
  have hh := sum_le_sum (s := univ) fun y _ => hu y
  rw [sum_comm,← Finset.sum_mul,translate_all] at hh
  simp only [screen_translate,sum_const,cube_card hn,nsmul_eq_mul,Nat.cast_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (screen_sum L n ht) ha)

theorem sparse_of_sum {n : ℕ} {A : ℝ} {f : Landscape L} (hf : ∀ x, 0 ≤ f x)
    (hs : ∑ x, f x ≤ A) : Sparse n f A := by
  intro y
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hf _))
  rw [show ∑ x, f (y+x) = _ from Equiv.sum_comp (Equiv.addLeft y) f]
  exact hs

theorem diffuse_sum (t : ℝ) (f : Landscape L) : ∑ x, diffuse t f x = ∑ x, f x := by
  simp only [diffuse,Matrix.mulVec,dotProduct]
  rw [sum_comm]
  simp only [← sum_mul,walk_col,one_mul]

theorem diffuse_strict {t : ℝ} (ht : 0 < t) {f : Landscape L} (hf : ∀ x, 0 ≤ f x)
    {y} (hy : 0 < f y) (x : Site L) : 0 < diffuse t f x :=
  sum_pos' (fun z _ => mul_nonneg (walk_nonneg ht.le _ _) (hf z))
    ⟨y,mem_univ y,mul_pos (walk_strict ht _ _) hy⟩

end BH

end
