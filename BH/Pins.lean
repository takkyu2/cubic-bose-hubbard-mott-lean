module

public import BH.Exposure

/-!
# Separated pins, conditional bridge laws and common tags
-/

@[expose] public section
noncomputable section

/-!
## Radial integration of a truncated three-dimensional Gaussian
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

open MeasureTheory

abbrev Space3 := EuclideanSpace ℝ (Fin 3)

theorem gau_primitive {b : ℝ} (hb : 0 < b) (a : ℝ) :
    (∫ x in Set.Ioi a, x*Real.exp (-b*x^2)) = Real.exp (-b*a^2)/(2*b) := by
  let f := fun x => -Real.exp (-b*x^2)/(2*b)
  have hd (x : ℝ) : HasDerivAt f (x*Real.exp (-b*x^2)) x := by
    have he := ((((hasDerivAt_id' x).pow 2).const_mul (-b)).exp.neg).div_const (2*b)
    convert he using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have ht : Tendsto f atTop (𝓝 0) := by
    have he : Tendsto (fun x : ℝ => -b*x^2) atTop atBot :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop_of_neg (by linarith)
    simpa [f] using (Real.tendsto_exp_atBot.comp he).neg.div_const (2*b)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd a).continuousAt.continuousWithinAt
    (fun x _ => hd x) (integrable_mul_exp_neg_mul_sq hb).integrableOn ht]
  unfold f
  ring

def radial (a b x : ℝ) := if a < x then Real.exp (-b*x^2)/x else 0

theorem radial_identity {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => x^2 * radial a b x) =
      (Set.Ioi a).indicator (fun x => x * Real.exp (-b*x^2)) := by
  funext x
  simp only [radial,Set.indicator,Set.mem_Ioi]
  split
  · have : 0 < x := by linarith
    field_simp
  · rw [mul_zero]

theorem radial_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : Space3 => radial a b ‖x‖) := by
  rw [integrable_fun_norm_addHaar _ (f := radial a b)]
  simp only [Space3,finrank_euclideanSpace, Fintype.card_fin,show (3:ℕ)-1=2 by rfl,
    smul_eq_mul,radial_identity ha]
  exact ((integrable_mul_exp_neg_mul_sq hb).indicator measurableSet_Ioi).integrableOn

theorem radial_total {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x : Space3, radial a b ‖x‖) = 2*Real.pi*Real.exp (-b*a^2)/b := by
  rw [integral_fun_norm_addHaar _ (radial a b)]
  simp only [Space3,finrank_euclideanSpace,Fintype.card_fin,show (3:ℕ)-1=2 by rfl,
    smul_eq_mul,radial_identity ha,Measure.real,EuclideanSpace.volume_ball_fin_three]
  rw [setIntegral_indicator measurableSet_Ioi,Set.Ioi_inter_Ioi,max_eq_right ha.le,
    gau_primitive hb a, ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity)]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  ring

def shave (k q u : ℝ) := 1 - Real.exp (-max (k*u-q) 0)

theorem shave_range (k q u : ℝ) : 0 ≤ shave k q u ∧ shave k q u ≤ 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))),
    sub_le_self _ (Real.exp_pos _).le⟩

theorem shave_le {k q u k' q' u' : ℝ} (h : k*u-q ≤ k'*u'-q') :
    shave k q u ≤ shave k' q' u' :=
  sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (max_le_max h le_rfl))) _

def shellWeight (a b d k : ℝ) (x : Space3) :=
  a*Real.exp (-(b-d)*a^2) *
    (radial a d ‖x‖ - Real.exp (k*a^2)*radial a (d+k) ‖x‖)

theorem shell_int {a b d k : ℝ} (ha : 0 < a) (hd : 0 < d) (hk : 0 < k) :
    Integrable (shellWeight a b d k) :=
  ((radial_int ha hd).sub ((radial_int ha (add_pos hd hk)).const_mul _)).const_mul _

theorem shell_total {a b d k : ℝ} (ha : 0 < a) (hd : 0 < d) (hk : 0 < k) :
    (∫ x, shellWeight a b d k x) = 2*Real.pi*a*Real.exp (-b*a^2)* (1/d-1/(d+k)) := by
  unfold shellWeight
  rw [integral_const_mul,integral_sub (radial_int ha hd)
    ((radial_int ha (add_pos hd hk)).const_mul _),integral_const_mul,
    radial_total ha hd,radial_total ha (add_pos hd hk)]
  have h₁ : Real.exp (k*a^2)*Real.exp (-(d+k)*a^2) = Real.exp (-d*a^2) := by
    rw [← Real.exp_add];congr 1;ring
  have h₂ : Real.exp (-(b-d)*a^2)*Real.exp (-d*a^2) = Real.exp (-b*a^2) := by
    rw [← Real.exp_add];congr 1;ring
  rw [mul_div_assoc',mul_left_comm (Real.exp _),h₁,← h₂]
  ring

theorem radial_prefactor {a b d x : ℝ} (ha : 0 < a) (hd : 1 ≤ 2*(b-d)*a^2) (hx : a ≤ x) :
    x * Real.exp (-b*x^2) ≤ a*Real.exp (-(b-d)*a^2)*Real.exp (-d*x^2) := by
  have h₁ : x ≤ a * Real.exp ((b-d)*(x^2-a^2)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ha.le)
    have hp : 0 ≤ b-d := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (b-d)*a^2)
      (pow_pos ha 2)
    linarith only [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hx),
      mul_nonneg (mul_nonneg ha.le hp) (sq_nonneg (x-a))]
  apply (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-b*x^2)).le).trans
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  exact le_of_eq (by congr 2;ring)

theorem shell_dominates {a b d k : ℝ} (ha : 0 < a)
    (hd : 1 ≤ 2*(b-d)*a^2) (hk : 0 < k) (x : Space3) :
    Real.exp (-b*‖x‖^2) * shave k (k*a^2) (‖x‖^2) ≤ shellWeight a b d k x := by
  unfold shellWeight radial shave
  split_ifs with h
  · have hx := ha.trans h
    have hx' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h.le 2) hk.le
    rw [max_eq_left (sub_nonneg.mpr hx')]
    have hf : Real.exp (k*a^2)*(Real.exp (-(d+k)*‖x‖^2)/‖x‖) =
        Real.exp (-d*‖x‖^2)/‖x‖ * Real.exp (-(k*‖x‖^2-k*a^2)) := by
      rw [← mul_div_assoc,div_mul_eq_mul_div,← Real.exp_add,← Real.exp_add]
      congr 2
      ring
    rw [hf,← mul_one_sub,← mul_assoc]
    apply mul_le_mul_of_nonneg_right
    · rw [← mul_div_assoc,le_div_iff₀ hx,mul_comm]
      exact radial_prefactor ha hd h.le
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hx')))
  · have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) (le_of_not_gt h) 2) hk.le
    rw [max_eq_right (sub_nonpos.mpr h'), neg_zero,Real.exp_zero,sub_self]
    simp

theorem shell_nonneg {a b d k : ℝ} (ha : 0 < a) (hd : 1 ≤ 2*(b-d)*a^2)
    (hk : 0 < k) (x : Space3) : 0 ≤ shellWeight a b d k x :=
  le_trans (mul_nonneg (Real.exp_pos _).le (shave_range _ _ _).1) (shell_dominates ha hd hk x)

end BH

end

/-!
## A sharp spherical tail estimate for lattice midpoints
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

open MeasureTheory

variable {L N : ℕ}

def lowExp (n : ℕ) (x : ℝ) := (271828/100000:ℝ)^n *
    (1+x+x^2/2+x^3/6+x^4/24+x^5/120)

def highExp (n : ℕ) (x : ℝ) := lowExp 0 x * (271829/100000:ℝ)^n +
  (271829/100000:ℝ)^n * (x^6*7/(720*6))

theorem lowExp_le (n : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : n+x ≤ z) :
    lowExp n x ≤ Real.exp z := by
  have he := Real.sum_le_exp_of_nonneg hx 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  apply le_trans _ (Real.exp_le_exp.mpr hz)
  rw [show (n:ℝ)=n*1 by ring,Real.exp_add,Real.exp_nat_mul]
  unfold lowExp
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _)
    he (by positivity) (by positivity)

theorem le_highExp (n : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hz : z ≤ n+x) :
    Real.exp z ≤ highExp n x := by
  have he := Real.exp_bound' hx hx' (by decide : 0 < 6)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  apply (Real.exp_le_exp.mpr hz).trans
  rw [show (n:ℝ)=n*1 by ring,Real.exp_add,Real.exp_nat_mul]
  apply (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le
    (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 271829/100000) n)
    he (Real.exp_pos x).le (by positivity)).trans
  unfold highExp lowExp
  exact le_of_eq (by ring)

def cart (h : ℝ) (z : Site L) : Axis → ℝ :=
  fun j => (z j).valMinAbs/(2*h)

def voxel (h : ℝ) (z : Site L) : Set Space3 :=
  WithLp.ofLp ⁻¹' Metric.ball (cart h z) (1/(4*h))

theorem voxel_measurable (h : ℝ) (z : Site L) : MeasurableSet (voxel h z) :=
  (PiLp.volume_preserving_ofLp Axis).measurable measurableSet_ball

theorem voxel_mass {h : ℝ} (hh : 0 < h) (z : Site L) :
    MeasureTheory.volume (voxel h z) = ENNReal.ofReal (1/(2*h))^3 := by
  rw [voxel,(PiLp.volume_preserving_ofLp Axis).measure_preimage measurableSet_ball.nullMeasurableSet,
    volume_pi_ball (cart h z) (by positivity)]
  simp only [Real.volume_ball,prod_const,card_univ,Axis,Fintype.card_fin]
  rw [show 2*(1/(4*h)) = 1/(2*h) by ring]

theorem voxel_unique {h : ℝ} (hh : 0 < h) {z v : Site L} {x : Space3}
    (hz : x ∈ voxel h z) (hv : x ∈ voxel h v) : z = v := by
  have hx := dist_triangle (cart h z) (WithLp.ofLp x) (cart h v)
  rw [dist_comm (cart h z) (WithLp.ofLp x)] at hx
  change WithLp.ofLp x ∈ Metric.ball (cart h z) (1/(4*h)) at hz
  change WithLp.ofLp x ∈ Metric.ball (cart h v) (1/(4*h)) at hv
  have hu := hx.trans_lt (add_lt_add (Metric.mem_ball.mp hz) (Metric.mem_ball.mp hv))
  funext j
  have he := (dist_le_pi_dist (cart h z) (cart h v) j).trans_lt hu
  rw [Real.dist_eq,cart,cart,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*h),
    show 1/(4*h)+1/(4*h)=1/(2*h) by ring,div_lt_div_iff_of_pos_right (by positivity)] at he
  have he' : |(z j).valMinAbs-(v j).valMinAbs| < 1 := by exact_mod_cast he
  exact lifted_inj L (sub_eq_zero.mp (Int.abs_lt_one_iff.mp he'))

theorem voxel_bound {h : ℝ} (hh : 0 < h) (p : Landscape L)
    {f : Space3 → ℝ} (hf : Integrable f) (h₀ : ∀ x, 0 ≤ f x)
    (hp : ∀ z x, x ∈ voxel h z → p z ≤ f x) :
    ∑ z, p z ≤ (2*h)^3 * ∫ x, f x := by
  let q := fun z => (voxel h z).indicator (fun _ => p z)
  have hi (z) (_ : z ∈ univ) : Integrable (q z) := by
    rw [integrable_indicator_iff (voxel_measurable h z)]
    refine integrableOn_const ?_
    rw [voxel_mass hh]
    finiteness
  have hc (z) : (∫ x, q z x) = (1/(2*h))^3 * p z := by
    unfold q
    rw [integral_indicator_const _ (voxel_measurable h z),Measure.real,
      voxel_mass hh,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  have hb (x) : ∑ z, q z x ≤ f x := by
    by_cases he : ∃ z : Site L, x ∈ voxel h z
    · obtain ⟨z,hz⟩ := he
      rw [sum_eq_single_of_mem z (mem_univ z)]
      · unfold q
        rw [Set.indicator_of_mem hz]
        exact hp z x hz
      intro y _ hy
      exact Set.indicator_of_notMem (fun h => hy (voxel_unique hh h hz)) _
    rw [sum_eq_zero (fun z _ => Set.indicator_of_notMem (fun hz => he ⟨z,hz⟩) _)]
    exact h₀ x
  have he := integral_mono (integrable_finsetSum _ hi) hf hb
  rw [integral_finsetSum _ hi] at he
  simp only [hc,← Finset.mul_sum,one_div,inv_pow,inv_mul_le_iff₀ (by positivity : 0 < (2*h)^3)] at he
  exact he

def sizeSq (x : Axis → ℝ) := ∑ j, (x j)^2

theorem voxel_error {h : ℝ} (hh : 5000 ≤ h) (z : Site L)
    {x : Space3} (hx : x ∈ voxel h z) :
    ‖x‖^2 ≤ 1001/1000*sizeSq (cart h z) + 1/10000 ∧
    sizeSq (cart h z) ≤ 1001/1000*‖x‖^2 + 1/10000 := by
  have he (a b : ℝ) (h : |a-b| ≤ 1/20000) :
      a^2 ≤ 1001/1000*b^2 + 1/30000 := by
    linarith only [sq_nonneg (1001*b-1000*a),pow_le_pow_left₀ (abs_nonneg _) h 2,
      sq_abs (a-b)]
  have hu (j : Axis) : |WithLp.ofLp x j-cart h z j| ≤ 1/20000 := by
    rw [← Real.dist_eq]
    have hs : dist (WithLp.ofLp x) (cart h z) < 1/(4*h) := hx
    exact (dist_le_pi_dist _ _ j).trans (hs.le.trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith only [hh])))
  have h₁ := sum_le_sum (s := univ) fun j _ => he _ _ (hu j)
  have h₂ := sum_le_sum (s := univ) fun j _ =>
    he (cart h z j) (WithLp.ofLp x j) (by rw [abs_sub_comm];exact hu j)
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Real.norm_eq_abs,sq_abs,sizeSq,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,Nat.cast_ofNat,← mul_sum] at *
  constructor <;> linarith only [h₁,h₂]

def shearLoss (u : ℝ) := shave (15/100) (508/100) u

theorem rib {h : ℝ} (hh : 5000 ≤ h) (z : Site L)
    {x : Space3} (hx : x ∈ voxel h z) :
    Real.exp (-(1995/10000)*sizeSq (cart h z)) * shearLoss (sizeSq (cart h z)) ≤
      1001/1000*shellWeight (58/10) (199/1000) (184/1000) (1505/10000) x := by
  have he := voxel_error hh z hx
  have hv := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : 0 ≤ (1:ℝ)/10000) (by norm_num)
  have hr : Real.exp (-(1995/10000)*sizeSq (cart h z)) ≤
      1001/1000 * Real.exp (-(199/1000)*‖x‖^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_trans hv
      (by norm_num : (1:ℝ)/(1-1/10000) ≤ 1001/1000)) (Real.exp_pos _).le)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ht : 0 ≤ sizeSq (cart h z) := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [he.1,ht]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (shell_dominates (by norm_num : (0:ℝ)<58/10) (by norm_num) (by norm_num) x)
    (by norm_num : (0:ℝ) ≤ 1001/1000))
  rw [← mul_assoc]
  apply mul_le_mul hr _ (shave_range _ _ _).1 (by positivity)
  apply shave_le
  linarith only [he.2,sq_nonneg ‖x‖]

theorem shear_sum (L : ℕ) {h : ℝ} (hh : 5000 ≤ h) :
    ∑ z : Site L, Real.exp (-(1995/10000)*sizeSq (cart h z)) * shearLoss (sizeSq (cart h z)) ≤
      89/100*h^3 := by
  have h₁ := shell_int (b := 199/1000) (by norm_num : (0:ℝ)<58/10)
    (by norm_num : (0:ℝ)<184/1000) (by norm_num : (0:ℝ)<1505/10000)
  apply (voxel_bound (by linarith only [hh] : 0 < h) _ (h₁.const_mul (1001/1000))
    (fun x => mul_nonneg (by norm_num) (shell_nonneg (by norm_num) (by norm_num) (by norm_num) x))
    (fun z _ hx => rib hh z hx)).trans
  rw [integral_const_mul,shell_total (by norm_num) (by norm_num) (by norm_num)]
  have he : Real.exp (-(199/1000)*(58/10)^2) ≤ 1/806 := by
    rw [neg_mul,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num [lowExp])
      (lowExp_le 6 (x := 694/1000) (by norm_num) (by norm_num)))
  have hb := mul_le_mul Real.pi_lt_d20.le he (Real.exp_pos _).le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hb (pow_nonneg (by linarith only [hh] : 0 ≤ h) 3),
    pow_nonneg (by linarith only [hh] : 0 ≤ h) 3]

end BH

end

/-!
## Translated and truncated Gaussian sums on the torus
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def component (h : ℝ) (z : Coord L) := (z.valMinAbs:ℝ)/h

def point (h : ℝ) (z : Site L) := fun j => component h (z j)

def lineG (h b a : ℝ) (z : Coord L) :=
  Real.exp (-b*(component h z - a)^2)

def sumIndex (h a : ℝ) (z : Coord L) := z.valMinAbs - round (h*a)

theorem sumIndex_injective (L : ℕ) (h a : ℝ) :
    Function.Injective (sumIndex (L := L) h a) :=
  fun _ _ h => lifted_inj L (sub_left_inj.mp h)

theorem round_shift {h : ℝ} (hh : 5000 ≤ h) (a : ℝ) (z : Coord L) :
    |component h z - a - (sumIndex h a z:ℝ)/h| ≤ 1/10000 := by
  have hp : 0 < h := by linarith only [hh]
  rw [sumIndex,Int.cast_sub,component,show (z.valMinAbs:ℝ)/h-a-
    (z.valMinAbs-(round (h*a):ℝ))/h = -(h*a-round (h*a))/h by field_simp;ring,
    abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [abs_sub_round (h*a),hh]

theorem shift_squeeze {x y : ℝ} (he : |x-y| ≤ 1/10000) :
    (9995/10000)*y^2-1/40000 ≤ x^2 ∧ x^2 ≤ 10005/10000*y^2+1/40000 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h
  constructor
  · linarith only [h,sq_nonneg (2000*x-1999*y)]
  · linarith only [h,sq_nonneg (2001*y-2000*x)]

theorem offset_curve {h : ℝ} {b : ℝ} (hh : 5000 ≤ h) (hb : 0 < b)
    (hb' : b ≤ 10) (a : ℝ) (z : Coord L) :
    Real.exp (-(10005/10000*b)*((sumIndex h a z:ℝ)/h)^2) ≤ 10003/10000 * lineG h b a z ∧
    lineG h b a z ≤ 10003/10000 * Real.exp (-(9995/10000*b)*((sumIndex h a z:ℝ)/h)^2) := by
  have he := shift_squeeze (round_shift hh a z)
  have hu : Real.exp (1/4000) ≤ 10003/10000 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  unfold lineG
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left he.2 hb.le,hb']
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left he.1 hb.le,hb']

def lineBand (h b : ℝ) (n : ℤ) := Real.exp (-b*((n:ℝ)/h)^2)

theorem line_system {h b : ℝ} (hh : 0 < h) (hb : 0 < b) :
    HasSum (lineBand h b) (gauSum (b/h^2)) := by
  have he (n : ℤ) : lineBand h b n = curve (b/h^2) n.natAbs := by
    rw [lineBand,curve,Nat.cast_natAbs,Int.cast_abs,sq_abs]
    exact congrArg Real.exp (by ring)
  rw [funext he]
  exact gau_Z (by positivity)

theorem measured_upper {h b u : ℝ} (hh : 0 < h) (hb : 0 < b) (hu : 0 ≤ u)
    (hu' : Real.pi ≤ u^2*b) : gauSum (b/h^2) ≤ u*h+1 := by
  apply (gau_size (by positivity)).2.trans
  apply add_le_add_left
  rw [Real.sqrt_le_iff,div_le_iff₀ (by positivity)]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hh.ne')]
  exact hu'

theorem measured_lower {h b u : ℝ} (hh : 0 < h) (hb : 0 < b) (hu : 0 ≤ u)
    (hu' : u^2*b ≤ Real.pi) : u*h-1 ≤ gauSum (b/h^2) := by
  apply le_trans _ (gau_size (by positivity)).1
  apply sub_le_sub_right
  rw [Real.le_sqrt (by positivity) (by positivity),le_div_iff₀ (by positivity)]
  rw [mul_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hh.ne')]
  exact hu'

theorem line_ceiling (L : ℕ) {h b u : ℝ} (hh : 5000 ≤ h) (hb : 0 < b)
    (hb' : b ≤ 10) (hu : 0 ≤ u) (hu' : Real.pi ≤ u^2*(9995/10000*b)) (a : ℝ) :
    ∑ z : Coord L, lineG h b a z ≤ 10003/10000 * (u*h+1) := by
  have hp : 0 < h := by linarith only [hh]
  have hs := line_system hp (by positivity : 0 < 9995/10000*b)
  apply (sum_le_sum (s := univ) fun z _ => (offset_curve hh hb hb' a z).2).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (measured_upper hp (by positivity) hu hu')
  change (∑ z : Coord L, lineBand h (9995/10000*b) (sumIndex h a z)) ≤ _
  rw [← hs.tsum_eq,← (hasSum_fintype (fun z : Coord L => lineBand h (9995/10000*b)
    (sumIndex h a z))).tsum_eq]
  exact Summable.tsum_le_tsum_of_inj _ (sumIndex_injective L h a)
    (fun _ _ => (Real.exp_pos _).le) (fun _ => le_rfl) (hasSum_fintype _).summable hs.summable

def trimG (h b a r : ℝ) (z : Coord L) :=
  if |component h z| ≤ r then lineG h b a z else 0

theorem trim_eq {h a b r : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    (hr : r ≤ 50) :
    HasSum (fun n : ℤ =>
      if |(n:ℝ)/h + (round (h*a):ℝ)/h| ≤ r then
        Real.exp (-b*((n:ℝ)/h + (round (h*a):ℝ)/h - a)^2) else 0)
      (∑ z : Coord L, trimG h b a r z) := by
  let f (n : ℤ) :=
    if |(n:ℝ)/h + (round (h*a):ℝ)/h| ≤ r then
      Real.exp (-b*((n:ℝ)/h + (round (h*a):ℝ)/h - a)^2) else 0
  have hz (n : ℤ) (hn : n ∉ Set.range (sumIndex (L := L) h a)) : f n = 0 := by
    unfold f
    split_ifs with he
    · exfalso
      apply hn
      let m := n+round (h*a)
      have hp : 0 < h := by linarith only [hh]
      have hm : |(m:ℝ)| ≤ 50*h := by
        rw [show (m:ℝ) = n+(round (h*a):ℝ) by simp [m]]
        rw [← add_div,abs_div,abs_of_pos hp,div_le_iff₀ hp] at he
        exact he.trans (mul_le_mul_of_nonneg_right hr hp.le)
      have ht : |m| * 2 < (↑(L+3:ℕ):ℤ) := by
        have hu : |(m:ℝ)| * 2 < L+3 := by linarith only [hm,hl,hh]
        exact_mod_cast hu
      refine ⟨(m : Coord L),?_⟩
      rw [sumIndex,(ZMod.valMinAbs_spec _ m).mpr ⟨rfl,by rw [Set.mem_Ioc]; have := abs_le.mp (le_refl |m|);omega⟩]
      exact add_sub_cancel_right _ _
    rfl
  apply ((sumIndex_injective L h a).hasSum_iff hz).mp
  simpa only [Function.comp_def,f,sumIndex,Int.cast_sub,sub_div,sub_add_cancel,trimG,lineG,
    component] using! (hasSum_fintype (f ∘ sumIndex (L := L) h a))

theorem line_floor {h b d a r w u v M : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    (hb : 0 < b) (hb' : b ≤ 10) (hd : 0 < d) (hd' : d ≤ b)
    (hr : r ≤ 50) (hw : 0 ≤ w) (ha : |a| + w + 1/10000 ≤ r)
    (hu : 0 ≤ u) (hu' : u^2*(10005/10000*b) ≤ Real.pi)
    (hv : 0 ≤ v) (hv' : Real.pi ≤ v^2*d)
    (hM : Real.exp (-(b-d)*w^2) ≤ M) :
    u*h-1 ≤ 10003/10000 * (∑ z : Coord L, trimG h b a r z) + M*(v*h+1) := by
  have hp : 0 < h := by linarith only [hh]
  have he : |(round (h*a):ℝ)/h-a| ≤ 1/10000 := by
    rw [div_sub' hp.ne',abs_div,abs_sub_comm,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [hh,abs_sub_round (h*a)]
  have ht := trim_eq (b := b) (a := a) hh hl hr
  have hM' := (Real.exp_pos _).le.trans hM
  apply (measured_lower hp (by positivity) hu hu').trans
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left
    (measured_upper hp hd hv hv') hM') _)
  apply hasSum_le _ (line_system hp (by positivity))
    ((ht.mul_left (10003/10000)).add ((line_system hp hd).mul_left M))
  intro n
  simp only [lineBand]
  split_ifs with hx
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hs : |(n/h+(round (h*a):ℝ)/h-a)-n/h| ≤ 1/10000 := by
      rwa [show (n/h+(round (h*a):ℝ)/h-a)-n/h = (round (h*a):ℝ)/h-a by ring]
    have hu₀ : Real.exp (1/4000) ≤ 10003/10000 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    apply le_trans _ (mul_le_mul_of_nonneg_right hu₀ (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (shift_squeeze hs).2 hb.le,hb']
  rw [mul_zero,zero_add]
  have hw' : w ≤ |(n:ℝ)/h| := by
    have hh' := abs_add_le ((n:ℝ)/h) ((round (h*a):ℝ)/h)
    have ha' := abs_sub_abs_le_abs_sub ((round (h*a):ℝ)/h) a
    linarith only [hh',ha',ha,hx,he]
  apply le_trans _ (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  have hx' := pow_le_pow_left₀ hw hw' 2
  rw [sq_abs] at hx'
  linarith only [mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hd'),mul_nonneg hb.le
    (sq_nonneg ((n:ℝ)/h))]

abbrev Vec3 := Axis → ℝ

def bell (b : ℝ) (v : Vec3) := Real.exp (-b*sizeSq v)

theorem sizeSq_nonneg (v : Vec3) : 0 ≤ sizeSq v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem bell_prod (b : ℝ) (v : Vec3) :
    bell b v = ∏ j, Real.exp (-b * (v j)^2) := by
  rw [bell,sizeSq,Finset.mul_sum,Real.exp_sum]

theorem bell_pos (b : ℝ) (v : Vec3) : 0 < bell b v := Real.exp_pos _

theorem bell_line (h b : ℝ) (a : Vec3) (z : Site L) :
    bell b (point h z - a) = ∏ j, lineG h b (a j) (z j) := bell_prod _ _

theorem bell_sum (L : ℕ) {h b u : ℝ}
    (hu : ∀ a, ∑ z : Coord L, lineG h b a z ≤ u*h) (a : Vec3) :
    ∑ z : Site L, bell b (point h z-a) ≤ (u*h)^3 := by
  simp only [bell_line]
  rw [← Fintype.prod_sum (κ := fun _ : Axis => Coord L) (fun j z => lineG h b (a j) z)]
  apply le_trans (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (fun j _ => hu (a j)))
  simp [Axis]

def Inside (r : ℝ) (v : Vec3) := ∀ j, |v j| ≤ r

theorem trim_prod (h b r : ℝ) (a : Vec3) (z : Site L) :
    (if Inside r (point h z) then bell b (point h z-a) else 0) =
      ∏ j, trimG h b (a j) r (z j) := by
  simp only [trimG,prod_ite_zero,mem_univ,forall_const,bell_line]
  split
  · next ha => rw [ite_eq_left (show ∀ j, |component h (z j)| ≤ r from ha)]
  · next ha => rw [ite_eq_right (show ¬ ∀ j, |component h (z j)| ≤ r from ha)]

theorem bell_floor (L : ℕ) {h b u r : ℝ} (hu : 0 ≤ u*h)
    (a : Vec3) (hv : ∀ j, u*h ≤ ∑ z : Coord L, trimG h b (a j) r z) :
    (u*h)^3 ≤ ∑ z : Site L, if Inside r (point h z) then bell b (point h z-a) else 0 := by
  simp only [trim_prod]
  rw [← Fintype.prod_sum (κ := fun _ : Axis => Coord L) (fun j z => trimG h b (a j) r z)]
  apply le_trans _ (prod_le_prod₀ (fun _ _ => hu) (fun j _ => hv j))
  simp [Axis]

theorem abs_component {h : ℝ} (hh : 0 < h) (x : Coord L) :
    |component h x| = radius x/h := by
  rw [component,abs_div,abs_of_pos hh,radius,Nat.cast_natAbs,Int.cast_abs]

theorem cart_eq (h : ℝ) (z : Site L) :
    cart h z = fun j => point h z j / 2 := by
  funext j
  rw [cart,point,component,div_div,mul_comm h]

theorem cloud_upper (h : ℝ) (z : Site L) :
    powerWeight (cloud L h) z ≤ bell (1/2) (point h z) := by
  rw [powerWeight,cloud,cubical,← prod_pow,bell_prod]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => ?_)
  apply (pow_le_pow_left₀ (clip_range h (z j)).1 (clip_range h (z j)).2 2).trans
  rw [curveOn,sq,← Real.exp_add,radiusLift_sq,point,component]
  exact le_of_eq (congrArg Real.exp (by ring))

end BH

end

/-!
## Tail bounds for outer positions from a Gaussian-weighted observation
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem poisson_mgf (t a : ℝ) :
    HasSum (fun n : ℕ => poisson t n * Real.exp (a*n)) (Real.exp (t*(Real.exp a - 1))) := by
  have hs := (poisson_sum (t*Real.exp a)).mul_left (Real.exp (t*(Real.exp a - 1)))
  rw [mul_one] at hs
  apply hs.congr_fun
  intro n
  rw [poisson,poisson,mul_comm a,Real.exp_nat_mul,mul_pow,← mul_assoc,← Real.exp_add,
    show t*(Real.exp a-1) + -(t*Real.exp a) = -t by ring]
  ring

theorem jump_mgf {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    HasSum (fun n : ℤ => skellam t n.natAbs * Real.exp (a*n))
      (Real.exp (2*t*(Real.cosh a - 1))) := by
  have he := positive_series_pair (poisson_mgf t a) (poisson_mgf t (-a))
    (fun _ => mul_nonneg (poisson_nn ht _) (Real.exp_pos _).le)
    (fun _ => mul_nonneg (poisson_nn ht _) (Real.exp_pos _).le)
  rw [← Real.exp_add,show t*(Real.exp a-1)+t*(Real.exp (-a)-1) =
    2*t*(Real.cosh a-1) by rw [Real.cosh_eq];ring] at he
  apply (he.tsum_fiberwise gap).congr_fun
  intro n
  rw [← gap_mass,← tsum_mul_right]
  apply tsum_congr
  rintro ⟨p,hp⟩
  change gap p = n at hp
  subst n
  simp only [gap,incrementLaw,Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast,mul_sub,Real.exp_sub,neg_mul,Real.exp_neg,div_eq_mul_inv]
  ring

theorem periodic_mgf (L : ℕ) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    ∑ x : Coord L, periodic L t x * Real.exp (a*radius x) ≤
      2*Real.exp (2*t*(Real.cosh a - 1)) := by
  let f := fun z : ℤ => skellam t z.natAbs * Real.exp (a*radius (z : Coord L))
  have hs : HasSum f (∑ x, periodic L t x * Real.exp (a*radius x)) := by
    have ht' : Summable f := by
      apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (skellam_nn ht _) (Real.exp_pos _).le)
        _ ((skellam_total ht).summable.mul_right (Real.exp (a*(L+3))))
      intro z
      apply mul_le_mul_of_nonneg_left _ (skellam_nn ht _)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ ha
      have hh := radius_bound (z : Coord L)
      exact_mod_cast (show radius (z : Coord L) ≤ L+3 by omega)
    rw [ht'.hasSum_iff,← (ht'.hasSum.tsum_fiberwise (fun z : ℤ => (z : Coord L))).tsum_eq,
      tsum_fintype]
    apply sum_congr rfl
    intro x _
    rw [periodic,← tsum_mul_right]
    rw [_root_.tsum_subtype _ f]
    apply tsum_congr
    intro z
    simp only [Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,f,ite_mul,zero_mul]
    split
    · next hz => rw [hz]
    · rfl
  have hh := (jump_mgf ht a).add (jump_mgf ht (-a))
  rw [Real.cosh_neg,← two_mul] at hh
  apply hasSum_le _ hs hh
  intro z
  have h : (radius (z : Coord L):ℝ) ≤ |(z:ℝ)| := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using
      (Nat.cast_le (α := ℝ)).mpr (radius_min L z)
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left h ha)) (skellam_nn ht _)).trans
  have hz := skellam_nn ht z.natAbs
  rcases le_total (0:ℝ) z with he|he
  · rw [abs_of_nonneg he];exact le_add_of_nonneg_right (by positivity)
  rw [abs_of_nonpos he,mul_neg,← neg_mul]
  exact le_add_of_nonneg_left (by positivity)

theorem walk_mgf {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (x : Site L) (j : Axis) :
    ∑ y, walk L t x y * Real.exp (a*radius ((y-x) j)) ≤
      2*Real.exp (2*t*(Real.cosh a - 1)) := by
  rw [← Equiv.sum_comp (Equiv.addRight x) (fun y =>
    walk L t x y * Real.exp (a*radius ((y-x) j)))]
  simp only [walk_product ht,Equiv.coe_addRight,add_sub_cancel_right]
  let q := fun i (v : Coord L) => periodic L t v * if i=j then Real.exp (a*radius v) else 1
  have he (y : Site L) : ∏ i, q i (y i) =
      (∏ i, periodic L t (y i))*Real.exp (a*radius (y j)) := by
    simp only [q,prod_mul_distrib]
    simp
  simp_rw [← he,← Fintype.prod_sum (κ := fun _ : Axis => Coord L) q]
  rw [prod_eq_single j]
  · simpa [q] using periodic_mgf L ht ha
  · intro i _ hi
    simp [q,hi,periodic_sum L ht]
  simp

def largeTick (h : ℝ) := 3/2*h^2

theorem broad_mgf {h : ℝ} (hh : 5000 ≤ h) (x : Site L) (j : Axis) :
    ∑ y, walk L (largeTick h) x y * Real.exp (3/h*radius ((y-x) j)) ≤
      2*Real.exp (1351/100) := by
  have hp : 0 < h := by linarith only [hh]
  have ht : 0 ≤ largeTick h := by unfold largeTick;positivity
  apply (walk_mgf ht (by positivity) x j).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hx : (3/h)^2/2 ≤ 1/10^6 := by
    field_simp
    linarith only [pow_le_pow_left₀ (by norm_num) hh 2]
  have hw : Real.cosh (3/h)-1 ≤ 10001/10000*((3/h)^2/2) := by
    have hz := (Real.cosh_le_exp_half_sq (3/h)).trans
      (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith))
    apply sub_le_iff_le_add.mpr
    apply hz.trans
    rw [div_le_iff₀ (by linarith only [hx])]
    nlinarith only [hx,sq_nonneg (3/h)]
  apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*largeTick h)).trans
  rw [largeTick]
  field_simp
  norm_num

theorem bell_shift (v : Vec3) (s : ℝ) (j : Axis) :
    bell (1/2) v * Real.exp (s*v j) =
      Real.exp (s^2/2) * bell (1/2) (v-Pi.single j s) := by
  simp only [bell,← Real.exp_add]
  have h : sizeSq (v-Pi.single j s) = sizeSq v - 2*s*v j + s^2 := by
    have he (k) : ((v-Pi.single j s : Vec3) k)^2 = (v k)^2 +
        if k=j then -(2*s*v j)+s^2 else 0 := by
      by_cases h : k=j
      · subst k;simp; ring
      simp [h]
    simp only [sizeSq,he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    ring
  rw [h]
  exact congrArg Real.exp (by ring)

theorem bell_full (L : ℕ) {h : ℝ} (hh : 5000 ≤ h) (a : Vec3) :
    ∑ z : Site L, bell (1/2) (point h z-a) ≤ 16*h^3 := by
  apply (bell_sum L (u := 251/100) _ a).trans
  · linarith only [pow_nonneg (by linarith only [hh] : 0 ≤ h) 3]
  intro x
  apply (line_ceiling L hh (by norm_num) (by norm_num) (u := 2508/1000)
    (by norm_num) (by linarith only [Real.pi_lt_d20]) x).trans
  linarith only [hh]

theorem cloud_mgf (L : ℕ) {h : ℝ} (hh : 5000 ≤ h) (j : Axis) :
    ∑ y : Site L, powerWeight (cloud L h) y * Real.exp (3/h*radius (y j)) ≤
      32*h^3 * Real.exp (9/2) := by
  have hp : 0 < h := by linarith only [hh]
  have he (y : Site L) :
      powerWeight (cloud L h) y * Real.exp (3/h*radius (y j)) ≤
      Real.exp (9/2) * bell (1/2) (point h y - Pi.single j 3) +
      Real.exp (9/2) * bell (1/2) (point h y - Pi.single j (-3)) := by
    apply (mul_le_mul_of_nonneg_right (cloud_upper h y) (Real.exp_pos _).le).trans
    have h₁ : 3/h*radius (y j) = 3*|point h y j| := by
      rw [point,abs_component hp]
      ring
    rw [h₁,show (9:ℝ)/2 = 3^2/2 by norm_num,← bell_shift,
      show (3:ℝ)^2/2 = (-3)^2/2 by norm_num,← bell_shift]
    rcases le_total 0 (point h y j) with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (mul_nonneg (bell_pos _ _).le (Real.exp_pos _).le)
    rw [abs_of_nonpos h,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (mul_nonneg (bell_pos _ _).le (Real.exp_pos _).le)
  apply (sum_le_sum (s := univ) fun y _ => he y).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (bell_full L hh (Pi.single j 3)) (Real.exp_pos (9/2)).le,
    mul_le_mul_of_nonneg_left (bell_full L hh (Pi.single j (-3))) (Real.exp_pos (9/2)).le]

def farPin (h : ℝ) (x : Site L) := if Inside 12 (point h x) then (0:ℝ) else 1

theorem farPin_nn (h : ℝ) (x : Site L) : 0 ≤ farPin h x := by
  unfold farPin
  split <;> norm_num

theorem far_bound {h : ℝ} (hh : 0 < h) (x y : Site L) :
    farPin h x ≤ ∑ j, Real.exp (-36) * Real.exp (3/h*radius (y j)) *
      Real.exp (3/h*radius ((x-y) j)) := by
  rw [farPin]
  split
  · exact sum_nonneg fun _ _ => by positivity
  next he =>
    unfold Inside at he
    push Not at he
    obtain ⟨j,hj⟩ := he
    rw [point,abs_component hh,lt_div_iff₀ hh] at hj
    apply le_trans _ (single_le_sum (f := fun j => Real.exp (-36)*Real.exp (3/h*radius (y j))*
      Real.exp (3/h*radius ((x-y) j))) (fun _ _ => by positivity) (mem_univ j))
    rw [← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff]
    have hb := radius_add (y j) ((x-y) j)
    rw [Pi.sub_apply,add_sub_cancel] at hb
    have hu : (radius (x j) : ℝ) ≤ radius (y j)+radius ((x-y) j) := by
      rw [Pi.sub_apply]; exact_mod_cast hb
    field_simp
    linarith only [hu,hj]

theorem far_inner {h : ℝ} (hh : 5000 ≤ h) (y : Site L) :
    ∑ x, walk L (largeTick h) y x * farPin h x ≤
      ∑ j, Real.exp (-36) * Real.exp (3/h*radius (y j)) * (2*Real.exp (1351/100)) := by
  have hp : 0 < h := by linarith
  have hz : 0 ≤ largeTick h := by unfold largeTick; positivity
  apply (sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (far_bound hp x y) (walk_nonneg hz y x)).trans
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (broad_mgf hh y j) (by positivity))
  rw [Finset.mul_sum]
  exact (sum_congr rfl fun x _ => mul_left_comm _ _ _).le

theorem far_total (L : ℕ) {h : ℝ} (hh : 5000 ≤ h) :
    ∑ y : Site L, powerWeight (cloud L h) y *
      ∑ x, walk L (largeTick h) y x * farPin h x ≤ 1/200000*h^3 := by
  have hp : 0 < h := by linarith
  apply (sum_le_sum (s := univ) fun y _ =>
    mul_le_mul_of_nonneg_left (far_inner hh y) (sq_nonneg (cloud L h y))).trans
  simp only [Finset.mul_sum]
  rw [sum_comm]
  have ht (j : Axis) :
      ∑ y : Site L, (cloud L h y)^2 * (Real.exp (-36) * Real.exp (3/h*radius (y j)) *
        (2*Real.exp (1351/100))) ≤ (64*h^3)*Real.exp (-1799/100) := by
    have hb := mul_le_mul_of_nonneg_left (cloud_mgf L hh j)
      (by positivity : 0 ≤ 2*Real.exp (-36)*Real.exp (1351/100))
    rw [Finset.mul_sum] at hb
    apply le_trans _ (hb.trans_eq ?_)
    · exact le_of_eq (sum_congr rfl fun y _ => by rw [powerWeight];ring)
    rw [show (-1799:ℝ)/100 = -36+1351/100+9/2 by norm_num,Real.exp_add,Real.exp_add]
    ring
  apply (sum_le_sum (s := univ) fun j _ => ht j).trans
  have hb : Real.exp (-1799/100) ≤ 1/50000000 := by
    rw [neg_div,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num [lowExp])
      (lowExp_le 17 (x := 99/100) (by norm_num) (by norm_num)))
  rw [sum_const,card_univ,nsmul_eq_mul]
  norm_num [Axis]
  linarith only [mul_le_mul_of_nonneg_left hb (pow_pos hp 3).le,pow_pos hp 3]

end BH

end

/-!
## Simultaneous conditioning of the outer positions of a tagged particle
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem component_cast {h : ℝ} (hh : 0 < h) (hl : 512*h ≤ L+3)
    {a : ℤ} (ha : |(a:ℝ)/h| ≤ 250) :
    component h (a:Coord L) = (a:ℝ)/h := by
  rw [abs_div,abs_of_pos hh,div_le_iff₀ hh] at ha
  have he : |a| * 2 < (↑(L+3:ℕ):ℤ) := by
    have hu : |(a:ℝ)| * 2 < L+3 := by linarith only [hl,ha,hh]
    exact_mod_cast hu
  rw [component,(ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by
    rw [Set.mem_Ioc]
    have := abs_le.mp (le_refl |a|)
    omega⟩]

theorem component_sum {h : ℝ} (hh : 0 < h) (hl : 512*h ≤ L+3)
    {x y : Coord L} (he : |component h x| + |component h y| ≤ 250) :
    component h (x+y) = component h x + component h y := by
  have he' := component_cast hh hl (a := x.valMinAbs+y.valMinAbs) (by
    rw [Int.cast_add,add_div]; exact (abs_add_le _ _).trans he)
  rwa [Int.cast_add,Int.cast_add,add_div,radius_cast,radius_cast] at he'

theorem component_diff {h : ℝ} (hh : 0 < h) (hl : 512*h ≤ L+3)
    {x y : Coord L} (he : |component h x| + |component h y| ≤ 250) :
    component h (x-y) = component h x - component h y := by
  have he' := component_cast hh hl (a := x.valMinAbs-y.valMinAbs) (by
    rw [Int.cast_sub,sub_div]; exact (abs_sub _ _).trans he)
  rwa [Int.cast_sub,Int.cast_sub,sub_div,radius_cast,radius_cast] at he'

theorem point_sum {h r s : ℝ} (hh : 0 < h) (hl : 512*h ≤ L+3)
    {x y : Site L} (hx : Inside r (point h x)) (hy : Inside s (point h y))
    (he : r+s ≤ 250) : point h (x+y) = point h x + point h y := by
  funext j
  exact component_sum hh hl ((add_le_add (hx j) (hy j)).trans he)

theorem point_diff {h r s : ℝ} (hh : 0 < h) (hl : 512*h ≤ L+3)
    {x y : Site L} (hx : Inside r (point h x)) (hy : Inside s (point h y))
    (he : r+s ≤ 250) : point h (x-y) = point h x - point h y := by
  funext j
  exact component_diff hh hl ((add_le_add (hx j) (hy j)).trans he)

theorem broad_line {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    (x : Coord L) (hx : |component h x| ≤ 20) :
    periodic L (largeTick h) x ≤
      (2315/10000)/h * Real.exp (-(16665/100000)*(component h x)^2) := by
  have hp : 0 < h := by linarith only [hh]
  have ht : 250000 ≤ largeTick h := by
    unfold largeTick;linarith only [pow_le_pow_left₀ (by norm_num) hh 2]
  have h' : 0 < largeTick h := by linarith
  have hh' := pow_le_pow_left₀ (by norm_num) hh 2
  have hs := sq_abs (component h x)
  rw [abs_component hp] at hx hs
  rw [div_le_iff₀ hp] at hx
  let n : ℝ := radius x
  have hm : n/(2*largeTick h) ≤ 1/700 := by
    rw [div_le_iff₀ (by positivity)]
    unfold n largeTick
    linarith only [hx,mul_le_mul_of_nonneg_right hh hp.le]
  have hv : (99999/100000:ℝ)^2*(1+(n/(2*largeTick h))^2) ≤ 1 := by
    have hn : 0 ≤ n := Nat.cast_nonneg _
    linarith only [pow_le_pow_left₀ (by positivity) hm 2]
  let e := -(16665/100000)*(component h x)^2
  have he : -100 ≤ e := by
    unfold e
    rw [← hs,div_pow]
    field_simp
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hx 2,sq_nonneg h]
  have he' : -(99999/100000:ℝ)*n*(n-1)/(4*largeTick h) ≤ 1/10000+e := by
    unfold e n largeTick
    rw [← hs,div_pow]
    field_simp
    linarith only [hh',sq_nonneg (9*(radius x:ℝ)-50000)]
  have he'' := Real.exp_le_exp.mpr he'
  rw [Real.exp_add] at he''
  have hq : Real.exp (1/10000) ≤ 10002/10000 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hm' : Real.exp (-600) ≤ 1/10000*Real.exp e := by
    have hu : Real.exp (-20) ≤ 1/10000 := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (exp_nat_lower 20))
    exact (Real.exp_le_exp.mpr (show -600 ≤ -20+e by linarith)).trans
      (by rw [Real.exp_add];exact mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
  have h₀ : skellam (largeTick h) 0 * (1224/1000*h) ≤ 283/1000 := by
    apply le_trans _ (central_band ht).2
    apply mul_le_mul_of_nonneg_left _ (skellam_nn h'.le _)
    rw [Real.le_sqrt (by positivity) h'.le,largeTick]
    linarith only [sq_nonneg h]
  apply (periodic_upper hh hl h' (by unfold largeTick;linarith only [sq_nonneg h]) x).trans
  apply le_trans (add_le_add_left (skellam_max h' hv) _)
  have hk : skellam (largeTick h) 0 * (10003/10000) ≤ 2315/10000 / h := by
    rw [le_div_iff₀ hp]
    linarith only [h₀]
  apply le_trans _ (mul_le_mul_of_nonneg_right hk (Real.exp_pos e).le)
  rw [← mul_add,mul_assoc (skellam _ _)]
  apply mul_le_mul_of_nonneg_left _ (skellam_nn h'.le 0)
  unfold n at he''
  linarith only [he'',hm',mul_le_mul_of_nonneg_right hq (Real.exp_pos e).le]

theorem cloud_inside {h : ℝ} (hh : 0 < h) {y : Site L}
    (hy : powerWeight (cloud L h) y ≠ 0) : Inside 8 (point h y) := by
  intro j
  rw [point,abs_component hh,div_le_iff₀ hh]
  by_contra! h
  exact hy (by
    rw [powerWeight,cloud,cubical,prod_eq_zero (f := fun k => clipped _ (y k)) (mem_univ j)
      (show clipped _ (y j) = 0 from far_zero hh h.le)]
    norm_num)

theorem broad_walk {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    {x y : Site L} (hx : Inside 12 (point h x)) (hy : Inside 8 (point h y)) :
    walk L (largeTick h) y x ≤
      ((2315/10000)/h)^3 * bell (16665/100000) (point h x-point h y) := by
  have hp : 0 < h := by linarith
  rw [walk_product (by unfold largeTick;positivity),← point_diff hp hl hx hy (by norm_num),bell_prod]
  have he : ((2315/10000:ℝ)/h)^3 = ∏ _ : Axis, ((2315/10000:ℝ)/h) := by simp only [prod_const,card_univ,Axis,Fintype.card_fin]
  rw [he,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => (periodic_pos (by unfold largeTick; positivity) _).le)
    (fun j _ => broad_line hh hl _ ?_)
  change |point h (x-y) j| ≤ 20
  rw [point_diff hp hl hx hy (by norm_num),Pi.sub_apply]
  exact (abs_sub _ _).trans (by linarith only [hx j, hy j])

def jointCenter (x z : Vec3) : Vec3 := fun j => (x j + z j)/2

def weightedBody (h : ℝ) (x z y : Site L) :=
  walk L (largeTick h) y x * walk L (largeTick h) y z * powerWeight (cloud L h) y

def broadBody (h : ℝ) (x z : Site L) := ∑ y, weightedBody h x z y

theorem weightedBody_nn (h : ℝ) (x z y : Site L) : 0 ≤ weightedBody h x z y := by
  have ht : 0 ≤ largeTick h := by unfold largeTick;positivity
  exact mul_nonneg (mul_nonneg (walk_nonneg ht _ _) (walk_nonneg ht _ _)) (sq_nonneg _)

theorem old_complete (x y z : Vec3) :
    bell (16665/100000) (x-y) * bell (16665/100000) (z-y) * bell (1/2) y ≤
      bell (3333/10000) (x-jointCenter x z) * bell (19998/100000) (jointCenter x z) *
      bell (8333/10000) (y - (3333/8333:ℝ) • jointCenter x z) := by
  simp only [bell,← Real.exp_add,Real.exp_le_exp,sizeSq,Finset.mul_sum,← sum_add_distrib,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,jointCenter]
  exact sum_le_sum fun j _ => by linarith only [sq_nonneg (x j + z j)]

theorem old_profile {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    {x z : Site L} (hx : Inside 12 (point h x)) (hz : Inside 12 (point h z))
    (y : Site L) :
    weightedBody h x z y ≤ ((2315/10000)/h)^6 *
      (bell (3333/10000) (point h x-jointCenter (point h x) (point h z)) *
      bell (19998/100000) (jointCenter (point h x) (point h z)) *
      bell (8333/10000) (point h y - (3333/8333:ℝ) • jointCenter (point h x) (point h z))) := by
  have hp : 0 < h := by linarith only [hh]
  unfold weightedBody
  have ht : 0 ≤ largeTick h := by unfold largeTick;positivity
  rcases (sq_nonneg (cloud L h y)).eq_or_lt with he|he
  · rw [powerWeight,← he,mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (bell_pos _ _).le
      (bell_pos _ _).le) (bell_pos _ _).le)
  have hy := cloud_inside (y := y) hp he.ne'
  apply le_trans _ (mul_le_mul_of_nonneg_left (old_complete _ (point h y) _) (by positivity))
  have hu := mul_le_mul (broad_walk hh hl hx hy) (broad_walk hh hl hz hy)
    (walk_nonneg ht _ _) ((walk_nonneg ht _ _).trans (broad_walk hh hl hx hy))
  apply (mul_le_mul hu (cloud_upper h y) (sq_nonneg _)
    ((mul_nonneg (walk_nonneg ht _ _) (walk_nonneg ht _ _)).trans hu)).trans
  exact le_of_eq (by ring)

theorem old_body {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    {x z : Site L} (hx : Inside 12 (point h x)) (hz : Inside 12 (point h z)) :
    broadBody h x z ≤ (1133/10^6)/h^3 *
      (bell (3333/10000) (point h x-jointCenter (point h x) (point h z)) *
      bell (19998/100000) (jointCenter (point h x) (point h z))) := by
  have hp : 0 < h := by linarith only [hh]
  let M := jointCenter (point h x) (point h z)
  let D := point h x-M
  have hu (a : ℝ) : ∑ j : Coord L, lineG h (8333/10000) a j ≤ 1945/1000*h := by
    apply (line_ceiling _ hh (by norm_num) (by norm_num) (u := 1943/1000)
      (by norm_num) (by linarith only [Real.pi_lt_d20]) a).trans
    linarith only [hh]
  have he := bell_sum L hu ((3333/8333:ℝ) • M)
  have hr := mul_nonneg (bell_pos (3333/10000) D).le (bell_pos (19998/100000) M).le
  apply (sum_le_sum (s := univ) fun y _ => old_profile hh hl hx hz y).trans
  rw [← mul_sum,← mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hr)
    (by positivity : 0 ≤ ((2315/10000:ℝ)/h)^6)).trans
  rw [← mul_assoc,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hr
  field_simp
  norm_num

theorem cart_mid {h : ℝ} (hh : 0 < h) (hl : 512*h ≤ L+3)
    {x z : Site L} (hx : Inside 12 (point h x)) (hz : Inside 12 (point h z)) :
    cart h (x+z) = jointCenter (point h x) (point h z) := by
  rw [cart_eq,point_sum hh hl hx hz (by norm_num)]
  rfl

def bothLoss (h : ℝ) (x z : Site L) :=
  if Inside 12 (point h x) ∧ Inside 12 (point h z)
  then shearLoss (sizeSq (cart h (x+z))) else 0

theorem loss_cost {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (x z : Site L) :
    broadBody h x z * bothLoss h x z ≤
      (1133/10^6)/h^3 * bell (3333/10000) (point h x-cart h (x+z)) *
       (Real.exp (-(1995/10000)*sizeSq (cart h (x+z))) * shearLoss (sizeSq (cart h (x+z)))) := by
  have hp : 0 < h := by linarith only [hh]
  have hu := (shave_range (15/100) (508/100) (sizeSq (cart h (x+z)))).1
  unfold bothLoss
  split
  · next he =>
      rw [cart_mid hp hl he.1 he.2,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (shave_range _ _ _).1
      apply (old_body hh hl he.1 he.2).trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (bell_pos _ _).le
      rw [bell,Real.exp_le_exp]
      linarith only [sizeSq_nonneg (jointCenter (point h x) (point h z))]
  rw [mul_zero]
  exact mul_nonneg (mul_nonneg (by positivity) (bell_pos _ _).le)
    (mul_nonneg (Real.exp_pos _).le hu)

theorem shear_cost {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) :
    ∑ x : Site L, ∑ z, broadBody h x z * bothLoss h x z ≤ (294/10000)*h^3 := by
  have hp : 0 < h := by linarith only [hh]
  have hu (a : ℝ) : ∑ j : Coord L, lineG h (3333/10000) a j ≤ 3075/1000*h := by
    apply (line_ceiling _ hh (by norm_num) (by norm_num) (u := 3072/1000)
      (by norm_num) (by linarith only [Real.pi_lt_d20]) a).trans
    linarith only [hh]
  let F := fun x w : Site L => (1133/10^6)/h^3 * bell (3333/10000) (point h x-cart h w) *
    (Real.exp (-(1995/10000)*sizeSq (cart h w)) * shearLoss (sizeSq (cart h w)))
  have he (x : Site L) : ∑ z, broadBody h x z * bothLoss h x z ≤ ∑ w, F x w :=
    (sum_le_sum (s := univ) fun z _ => loss_cost hh hl x z).trans_eq
      (Equiv.sum_comp (Equiv.addLeft x) (F x))
  apply (sum_le_sum (s := univ) fun x _ => he x).trans
  rw [sum_comm]
  let C := (1133/10^6)/h^3 * (3075/1000*h)^3
  have ht (w) : ∑ x, F x w ≤ C *
      (Real.exp (-(1995/10000)*sizeSq (cart h w)) * shearLoss (sizeSq (cart h w))) := by
    unfold F
    rw [← sum_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (bell_sum L hu (cart h w)) (by positivity))
      (mul_nonneg (Real.exp_pos _).le (shave_range _ _ _).1)
  apply (sum_le_sum (s := univ) fun w _ => ht w).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (shear_sum L hh) (by unfold C; positivity : 0 ≤ C)).trans
  unfold C
  field_simp
  norm_num

theorem broad_sum (h : ℝ) (x : Site L) :
    ∑ z, broadBody h x z =
      ∑ y, powerWeight (cloud L h) y * walk L (largeTick h) y x := by
  simp only [broadBody,weightedBody]
  rw [sum_comm]
  simp only [← mul_sum,walk_row,mul_one,mul_comm]

theorem broad_symm (h : ℝ) (x z : Site L) : broadBody h z x = broadBody h x z := by
  simp only [broadBody,weightedBody,mul_comm]

theorem broad_total (L : ℕ) {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) :
    ∑ x : Site L, ∑ z, broadBody h x z ≤ 16*h^3 := by
  simp only [broad_sum]
  rw [sum_comm]
  simp only [← mul_sum,walk_row,mul_one]
  exact (cloud_size hh hl).2.1

theorem broad_far (L : ℕ) {h : ℝ} (hh : 5000 ≤ h) :
    ∑ x : Site L, ∑ z, broadBody h x z * farPin h x ≤ 1/200000*h^3 := by
  simp only [← sum_mul,broad_sum]
  apply le_trans _ (far_total L hh)
  simp only [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def failure (h : ℝ) (x z : Site L) :=
  if Inside 12 (point h x) ∧ Inside 12 (point h z)
  then shearLoss (sizeSq (cart h (x+z))) else 1

theorem failure_range (h : ℝ) (x z : Site L) : 0 ≤ failure h x z ∧ failure h x z ≤ 1 := by
  rw [failure]
  split
  · exact shave_range _ _ _
  · norm_num

theorem failure_le (h : ℝ) (x z : Site L) :
    failure h x z ≤ bothLoss h x z + farPin h x + farPin h z := by
  unfold failure bothLoss farPin
  split_ifs with hx hz <;> simp_all

theorem failure_cost {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) :
    ∑ x : Site L, ∑ z, broadBody h x z * failure h x z ≤ 295/10000*h^3 := by
  have ht (x z : Site L) : 0 ≤ broadBody h x z :=
    sum_nonneg fun _ _ => weightedBody_nn _ _ _ _
  apply (sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (failure_le _ _ _) (ht x z)).trans
  have hz : ∑ x : Site L, ∑ z, broadBody h x z * farPin h z ≤ 1/200000*h^3 := by
    rw [sum_comm]
    apply le_trans _ (broad_far L hh)
    exact le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun z _ => by rw [broad_symm])
  simp only [mul_add,sum_add_distrib]
  linarith only [shear_cost hh hl,broad_far L hh,hz,pow_nonneg (by linarith only [hh] : 0 ≤ h) 3]

end BH

end

/-!
## Confined heat kernels at the two time scales used for insertion
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem short_line {h b c w : ℝ}
    (hh : 5000 ≤ h) (ht : 250000 ≤ b*h^2)
    (hc : 0 ≤ c) (hc' : (c*1003/1000)^2*b ≤ (281/1000)^2)
    (_hw : 0 ≤ w) (hw' : w ≤ 40*b)
    {z : Coord L} (hz : |component h z| ≤ w) :
    c/h * Real.exp (-(1/(4*b))*(component h z)^2) ≤ periodic L (b*h^2) z := by
  have hp : 0 < h := by linarith only [hh]
  have hq : 0 < b*h^2 := by linarith only [ht]
  have hb := pos_of_mul_pos_left hq (sq_nonneg _)
  have hu := (periodic_lift (L := L) hq.le z.valMinAbs)
  rw [radius_cast] at hu
  apply le_trans _ ((skellam_min hq (radius z)).trans hu)
  have he : Real.exp (1/500) ≤ 1003/1000 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have he' : -(1/(4*b))*(component h z)^2 ≤ 1/500 +
      -(radius z:ℝ)*(radius z+1)/(4*(b*h^2)) := by
    rw [abs_component hp,div_le_iff₀ hp] at hz
    rw [component,div_pow,← radiusLift_sq]
    field_simp
    linarith only [hz,mul_le_mul_of_nonneg_right hw' hp.le,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ b*h by positivity)]
  have hu' : c/h*(1003/1000) ≤ skellam (b*h^2) 0 := by
    rw [← mul_le_mul_iff_left₀ (Real.sqrt_pos_of_pos hq)]
    apply le_trans _ (central_band ht).1
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt hq.le]
    field_simp
    linarith only [hc']
  apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he') (by positivity))
  rw [Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left he (by positivity)).trans hu')
    (Real.exp_pos _).le

theorem short_walk {h b c w : ℝ}
    (hh : 5000 ≤ h) (ht : 250000 ≤ b*h^2)
    (hc : 0 ≤ c) (hc' : (c*1003/1000)^2*b ≤ (281/1000)^2)
    (hw : 0 ≤ w) (hw' : w ≤ 40*b)
    {x y : Site L} (hz : Inside w (point h (y-x))) :
    (c/h)^3 * bell (1/(4*b)) (point h (y-x)) ≤ walk L (b*h^2) x y := by
  have hp : 0 < h := by linarith only [hh]
  have he : (c/h)^3 = ∏ _ : Axis, c/h := by simp [Axis,div_pow]
  rw [walk_product (by linarith only [ht]),bell_prod,he,← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => by positivity)
    (fun j _ => short_line hh ht hc hc' hw hw' (z := (y-x) j) (hz j))

theorem Inside.diff {x y : Vec3} {r s : ℝ}
    (hx : Inside r x) (hy : Inside s y) : Inside (r+s) (x-y) :=
  fun j => (abs_sub (x j) (y j)).trans (add_le_add (hx j) (hy j))

theorem Inside.smaller {x : Vec3} {r s : ℝ}
    (hx : Inside r x) (he : r ≤ s) : Inside s x := fun j => (hx j).trans he

theorem Inside.size {x : Vec3} {r : ℝ} (hx : Inside r x) : sizeSq x ≤ 3*r^2 := by
  apply le_trans (sum_le_sum (s := univ) fun j _ =>
    show (x j)^2 ≤ r^2 by simpa using pow_le_pow_left₀ (abs_nonneg _) (hx j) 2)
  simp [Axis]

def innerTick (h : ℝ) := 1/8*h^2
def wingTick (h : ℝ) := 11/8*h^2
def innerRadius (h : ℝ) := ⌈41/10*h⌉₊
def wingRadius (h : ℝ) := ⌈18*h⌉₊

theorem extended_range {h b w v r : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    (hb : 0 < b) (hw : 0 ≤ w) (hr : w < r) (hr' : r ≤ 20)
    (hv : 0 ≤ v) (hv' : v ≤ 100*b) (hv'' : v^2 ≤ 500*b)
    (he : w^2 + 60*b ≤ v^2) (he' : v+w ≤ 2*r)
    {x y : Site L} (hz : Inside w (point h (y-x))) :
    Buffered (b*h^2) ⌈r*h⌉₊ x y ∧ CloseFor (b*h^2) x y := by
  have hp : 0 < h := by linarith only [hh]
  have hr₀ : 0 < r := hw.trans_lt hr
  have hr₁ := Nat.le_ceil (r*h)
  have hb₁ : v*h ≤ b*h^2/50 := by
    linarith only [mul_le_mul_of_nonneg_right hv' hp.le,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ b*h by positivity)]
  have hb₂ : (v*h)^2 ≤ 500*(b*h^2) := by
    rw [mul_pow];linarith only [mul_le_mul_of_nonneg_right hv'' (sq_nonneg h)]
  have ht (j : Axis) : (radius ((y-x) j):ℝ) ≤ w*h := by
    have h₁ := hz j
    rwa [point,abs_component hp,div_le_iff₀ hp] at h₁
  have ht' (j : Axis) : (radius ((y-x) j):ℝ)^2 + 60*(b*h^2) ≤ (v*h)^2 := by
    apply le_trans (add_le_add_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (ht j) 2) _)
    rw [mul_pow,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg h)]
  constructor
  · constructor
    · have h' : 4*(⌈r*h⌉₊:ℝ) ≤ L+3 := by
        linarith only [Nat.ceil_lt_add_one (show 0 ≤ r*h by positivity),
          mul_le_mul_of_nonneg_right hr' hp.le,hl,hh]
      exact_mod_cast h'
    · intro j
      have hy := (ht j).trans_lt ((mul_lt_mul_of_pos_right hr hp).trans_le hr₁)
      exact_mod_cast hy
    intro j
    exact ⟨v*h,by positivity,hb₁,hb₂,ht' j,by
      linarith only [hr₁,mul_le_mul_of_nonneg_right he' hp.le,ht j]⟩
  intro j
  have h₂ := le_trans (le_add_of_nonneg_right (by positivity)) (ht' j)
  exact ⟨h₂.trans hb₂,(le_of_sq_le_sq h₂ (by positivity)).trans hb₁⟩

abbrev PinIn (h : ℝ) (u : Site L) := Inside (13/4) (point h u)
abbrev CoreIn (h : ℝ) (y : Site L) := Inside (13/50) (point h y)

theorem inner_range {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    {u y : Site L} (hu : PinIn h u) (hy : CoreIn h y) :
    Buffered (innerTick h) (innerRadius h) u y ∧ CloseFor (innerTick h) u y := by
  apply extended_range (v := 46/10) (w := 13/50+13/4) hh hl <;> try (solve | norm_num)
  rw [point_diff (by linarith only [hh]) hl hy hu (by norm_num)]
  exact hy.diff hu

theorem wing_range {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    {u x : Site L} (hx : Inside 12 (point h x)) (hu : PinIn h u) :
    Buffered (wingTick h) (wingRadius h) x u ∧ CloseFor (wingTick h) x u := by
  apply extended_range (v := 18) (w := 13/4+12) hh hl <;> try (solve | norm_num)
  rw [point_diff (by linarith only [hh]) hl hu hx (by norm_num)]
  exact hu.diff hx

theorem tick_sizes {h : ℝ} (hh : 5000 ≤ h) :
    500000 ≤ innerTick h ∧ innerTick h ≤ wingTick h ∧ wingTick h ≤ 4*h^2 := by
  unfold innerTick wingTick
  have he := pow_le_pow_left₀ (by norm_num) hh 2
  constructor
  · linarith only [he]
  constructor <;> linarith only [he]

theorem bell_neg (b : ℝ) (x : Vec3) : bell b (-x) = bell b x := by
  simp [bell,sizeSq]

theorem inner_lower {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    {u y : Site L} (hu : PinIn h u) (hy : CoreIn h y) :
    ((791/1000)/h)^3 * bell 2 (point h u-point h y) ≤
      999/1000 * walk L (innerTick h) u y := by
  have hp : 0 < h := by linarith only [hh]
  have he := short_walk (c := 792/1000) (b := 1/8) (w := 13/4 + 13/50)
    hh (by linarith only [(tick_sizes hh).1,show innerTick h = 1/8*h^2 from rfl])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (x := y) (y := u)
    (by rw [point_diff hp hl hu hy (by norm_num)];exact hu.diff hy)
  rw [show (1/(4*(1/8)):ℝ) = 2 by norm_num,walk_symm,point_diff hp hl hu hy (by norm_num)] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (bell_pos _ _).le
  field_simp
  norm_num

theorem wing_lower {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    {u x : Site L} (hx : Inside 12 (point h x)) (hu : PinIn h u) :
    ((237/1000)/h)^3 * bell (2/11) (point h x-point h u) ≤
      999/1000 * walk L (wingTick h) x u := by
  have hp : 0 < h := by linarith only [hh]
  have he := short_walk (c := 238/1000) (b := 11/8) (w := 12 + 13/4)
    hh (by linarith only [pow_le_pow_left₀ (by norm_num) hh 2])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (x := u) (y := x)
    (by rw [point_diff hp hl hx hu (by norm_num)];exact hx.diff hu)
  rw [show (1/(4*(11/8)):ℝ) = 2/11 by norm_num,walk_symm,point_diff hp hl hx hu (by norm_num)] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (bell_pos _ _).le
  field_simp
  norm_num

end BH

end

/-!
## Gaussian pin law uniform in the central cell
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def jointScore (u v : Vec3) :=
  bell (5/2) (u + (1/5:ℝ) • v) * bell (12/5) v

theorem jointScore_pos (u v : Vec3) : 0 < jointScore u v :=
  mul_pos (bell_pos _ _) (bell_pos _ _)

theorem jointScore_le (u v y : Vec3) :
    jointScore u v ≤ bell 2 (u-y) * bell 2 (v-y) * Real.exp (12*sizeSq y) := by
  rw [jointScore,bell,bell,bell,bell,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  simp only [sizeSq,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [sq_nonneg (u j+v j+4*y j)]

theorem trim_floor {h b u : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    (hb : 12/5 ≤ b) (hb' : b ≤ 3) (hu : 0 ≤ u) (hu' : u ≤ 6/5)
    (hf : (u+5/1000)^2*(10005/10000*b) ≤ 3.1415)
    {a : Vec3} (ha : Inside (36/25) a) :
    (u*h)^3 ≤ ∑ z : Site L, if PinIn h z then bell b (point h z-a) else 0 := by
  have hp : 0 < h := by linarith only [hh]
  apply bell_floor L (by positivity)
  intro j
  have he : Real.exp (-(b-16/100)*(18/10)^2) ≤ 74/10^5 := by
    rw [neg_mul,Real.exp_neg,← one_div]
    apply le_trans (one_div_le_one_div_of_le (show 0 < lowExp 7 (1/4) by norm_num [lowExp])
      (lowExp_le 7 (by norm_num : (0:ℝ) ≤ 1/4) (by linarith only [hb])))
    norm_num [lowExp]
  have he' := line_floor (L := L) (b := b) (d := 16/100) (r := 13/4) (w := 18/10)
    (a := a j) (v := 45/10) hh hl (by linarith only [hb]) (by linarith only [hb'])
    (by norm_num) (by linarith only [hb]) (by norm_num) (by norm_num)
    (by linarith only [ha j]) (by positivity) (hf.trans Real.pi_gt_d4.le)
    (by norm_num) (by linarith only [Real.pi_lt_d2]) he
  linarith only [he',hh,mul_le_mul_of_nonneg_right hu' hp.le]

theorem score_mass {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) :
    204/100*h^6 ≤ ∑ u : Site L, ∑ v : Site L,
      if PinIn h u ∧ PinIn h v then jointScore (point h u) (point h v) else 0 := by
  have hp : 0 < h := by linarith only [hh]
  have he := trim_floor (b := 12/5) (u := 1138/1000) hh hl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (a := 0) (fun _ => by simp;norm_num)
  simp only [sub_zero] at he
  rw [sum_comm]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he
    (by positivity : (0:ℝ) ≤ ((1115/1000)*h)^3)).trans ?_)
  · ring_nf
    linarith only [show 0 ≤ h^6 by positivity]
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro v _
  by_cases hv : PinIn h v
  · simp only [hv,and_true,ite_true,jointScore]
    rw [← show (∑ x : Site L, if PinIn h x then bell (5/2) (point h x + (1/5:ℝ) • point h v) else 0)*bell (12/5) (point h v) = (∑ x : Site L, if PinIn h x then bell (5/2) (point h x + (1/5:ℝ) • point h v)*bell (12/5) (point h v) else 0) by
      simp only [sum_mul,ite_mul,zero_mul]]
    apply mul_le_mul_of_nonneg_right _ (bell_pos _ _).le
    simp_rw [← sub_neg_eq_add]
    exact trim_floor hh hl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun j => by
        simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,abs_neg,abs_mul,abs_of_pos
          (by norm_num : (0:ℝ)<1/5)]
        linarith only [hv j])
  simp [hv]

def pinLaw (h : ℝ) (u v : Site L) :=
  (if PinIn h u ∧ PinIn h v then jointScore (point h u) (point h v) else 0)/h^6

theorem pinLaw_nn {h : ℝ} (u v : Site L) : 0 ≤ pinLaw h u v :=
  div_nonneg (by split;exact (jointScore_pos _ _).le;exact le_rfl) (by positivity)

theorem pinLaw_total {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) :
    204/100 ≤ ∑ u : Site L, ∑ v : Site L, pinLaw h u v := by
  have hp : 0 < h := by linarith only [hh]
  simp only [pinLaw,← Finset.sum_div]
  exact (le_div_iff₀ (by positivity)).2 (score_mass hh hl)

theorem pinLaw_upper {h w p : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    {y : Site L} (hy : CoreIn h y) (hw : 0 ≤ w) (hp : 0 ≤ p)
    (he : p * Real.exp (12 * sizeSq (point h y)) ≤ w * (791/1000)^6)
    (u v : Site L) :
    p*pinLaw h u v ≤ w *
      ((999/1000 * walk L (innerTick h) u y) * (999/1000 * walk L (innerTick h) v y)) := by
  have ht : 0 < innerTick h := by linarith only [(tick_sizes hh).1]
  have ht' : 0 < h := by linarith only [hh]
  rw [pinLaw]
  split
  · next h' =>
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul (inner_lower hh hl h'.1 hy)
      (inner_lower hh hl h'.2 hy) (mul_nonneg (by positivity) (bell_pos _ _).le)
      (by have := walk_strict ht u y;positivity)) hw)
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (jointScore_le _ _ (point h y)) (by positivity)) hp)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    apply le_trans _ (le_of_eq (show w*(791/1000)^6 *
      (bell 2 (point h u-point h y) * bell 2 (point h v-point h y)) =
      w * (((791/1000)/h)^3 * bell 2 (point h u-point h y) *
        (((791/1000)/h)^3 * bell 2 (point h v-point h y))) * h^6 by field_simp))
    rw [mul_comm (_ * _) (Real.exp _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (mul_nonneg (bell_pos _ _).le (bell_pos _ _).le)
  have := walk_strict ht u y
  have := walk_strict ht v y
  rw [zero_div,mul_zero];positivity

theorem cell_allowance {y : Vec3} (hy : sizeSq y ≤ 48/1000) :
    63/1000*Real.exp (12*sizeSq y) ≤ 46/100*(791/1000)^6 := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (le_highExp 0 (by norm_num : 0 ≤ (576/1000:ℝ)) (by norm_num)
      (by linarith only [hy])) (by norm_num))
  norm_num [highExp,lowExp]

theorem edge_allowance {y : Vec3} (hy : sizeSq y ≤ 96/1000) :
    69/10000*Real.exp (12*sizeSq y) ≤ 9/100*(791/1000)^6 := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (le_highExp 1 (by norm_num : 0 ≤ (152/1000:ℝ)) (by norm_num)
      (by linarith only [hy])) (by norm_num))
  norm_num [highExp,lowExp]

end BH

end

/-!
## The anchored insertion mass compared to the donor mass
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def offsetU (x v : Vec3) : Vec3 := fun j => (4*x j-11*v j)/59
def offsetV (x z : Vec3) : Vec3 := fun j =>
  -(x j-jointCenter x z j)/12 + 2/35 * jointCenter x z j

def pinFactor (x z : Vec3) :=
  bell (1/3) (x-jointCenter x z) * bell (12/35) (jointCenter x z)

theorem score_complete (x z u v : Vec3) :
    bell (2/11) (x-u) * bell (2/11) (z-v) * jointScore u v =
    pinFactor x z * bell (1680/649) (v-offsetV x z) * bell (59/22) (u-offsetU x v) := by
  simp only [pinFactor,jointScore,bell,← Real.exp_add,sizeSq,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [offsetU,offsetV,jointCenter,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem offsetU_range {x v : Vec3} (hx : Inside 12 x) (hv : Inside (13/4) v) :
    Inside (36/25) (offsetU x v) := by
  intro j
  rw [offsetU,abs_le]
  constructor <;> linarith only [(abs_le.mp (hx j)).1,(abs_le.mp (hx j)).2,
    (abs_le.mp (hv j)).1,(abs_le.mp (hv j)).2]

theorem offsetV_range {x z : Vec3} (hx : Inside 12 x) (hz : Inside 12 z) :
    Inside (36/25) (offsetV x z) := by
  intro j
  rw [offsetV,jointCenter,abs_le]
  constructor <;> linarith only [(abs_le.mp (hx j)).1,(abs_le.mp (hx j)).2,
    (abs_le.mp (hz j)).1,(abs_le.mp (hz j)).2]

theorem pinFactor_pos (x z : Vec3) : 0 < pinFactor x z :=
  mul_pos (bell_pos _ _) (bell_pos _ _)

theorem pinLaw_fold {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    {x z : Vec3} (hx : Inside 12 x) (hz : Inside 12 z) :
    (1076/1000 * (1095/1000))^3 * pinFactor x z ≤
      ∑ u : Site L, ∑ v : Site L,
        bell (2/11) (x-point h u) * bell (2/11) (z-point h v) * pinLaw h u v := by
  have hp : 0 < h := by linarith only [hh]
  have he := trim_floor (b := 1680/649) (u := 1095/1000) hh hl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (offsetV_range hx hz)
  rw [sum_comm]
  have hf := mul_le_mul_of_nonneg_left he (show 0 ≤ pinFactor x z * ((1076/1000)*h)^3/h^6 by
    have := pinFactor_pos x z;positivity)
  refine le_trans (le_of_eq ?_) (hf.trans ?_)
  · field_simp
  rw [Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : PinIn h v
  · simp only [hv,ite_true,pinLaw,and_true]
    have hh' := trim_floor (b := 59/22) (u := 1076/1000) hh hl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (offsetU_range hx hv)
    have hu := mul_le_mul_of_nonneg_left hh' (show 0 ≤
        pinFactor x z * bell (1680/649) (point h v-offsetV x z)/h^6 from
      div_nonneg (mul_nonneg (pinFactor_pos _ _).le (bell_pos _ _).le) (by positivity))
    refine le_trans (le_of_eq (by ring)) (hu.trans ?_)
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro u _
    split
    · rw [← mul_div_assoc,score_complete]
      exact le_of_eq (by ring)
    simp
  simp [pinLaw,hv]

theorem centered_diff {x z : Vec3} (hx : Inside 12 x) (hz : Inside 12 z) :
    sizeSq (x-jointCenter x z) ≤ 432 := by
  have he : Inside 12 (x-jointCenter x z) := by
    intro j
    rw [Pi.sub_apply,jointCenter,abs_le]
    constructor <;> linarith only [(abs_le.mp (hx j)).1,(abs_le.mp (hx j)).2,
      (abs_le.mp (hz j)).1,(abs_le.mp (hz j)).2]
  exact he.size.trans (by norm_num)

theorem old_factor {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    {x z : Site L} (hx : Inside 12 (point h x)) (hz : Inside 12 (point h z)) :
    broadBody h x z * (1-failure h x z) ≤ 147/1000/h^3 * pinFactor (point h x) (point h z) := by
  have hp : 0 < h := by linarith only [hh]
  apply le_trans (mul_le_mul_of_nonneg_right (old_body hh hl hx hz)
    (sub_nonneg.mpr (failure_range h x z).2))
  have h₀ : cart h (x+z) = jointCenter (point h x) (point h z) := by
    rw [cart_eq,point_sum hp hl hx hz (by norm_num)]
    rfl
  rw [failure,ite_eq_left ⟨hx,hz⟩,h₀,shearLoss,shave,sub_sub_cancel, mul_assoc]
  set m := jointCenter (point h x) (point h z)
  set d := point h x-m
  have hm := sizeSq_nonneg m
  have hd : sizeSq d ≤ 432 := centered_diff hx hz
  have he : 1133/10^6/h^3*Real.exp (486/100) ≤ 147/1000/h^3 := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left
      (le_highExp 4 (by norm_num : 0 ≤ (86/100:ℝ)) (by norm_num) (by norm_num)) (by norm_num))
    norm_num [highExp,lowExp]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (pinFactor_pos _ _).le)
  rw [mul_assoc (1133/10^6/h^3)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [pinFactor,bell,← Real.exp_add,Real.exp_le_exp]
  change -(3333/10000)*sizeSq d + -(19998/100000)*sizeSq m +
    -max (15/100*sizeSq m-508/100) 0 ≤ 486/100+(-(1/3)*sizeSq d+ -(12/35)*sizeSq m)
  linarith only [hd,hm,le_max_left (15/100*sizeSq m-508/100) 0,
    le_max_right (15/100*sizeSq m-508/100) 0]

def insertWeight (h : ℝ) (x z u v : Site L) :=
  (999/1000 * walk L (wingTick h) x u) * (999/1000 * walk L (wingTick h) z v) * pinLaw h u v

theorem insert_nn {h : ℝ} (hh : 5000 ≤ h) (x z u v : Site L) :
    0 ≤ insertWeight h x z u v := by
  have ht : 0 < wingTick h := by linarith only [(tick_sizes hh).1,(tick_sizes hh).2.1]
  have := walk_strict ht x u
  have := walk_strict ht z v
  have := pinLaw_nn (h := h) u v
  unfold insertWeight
  positivity

theorem insert_fold {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    {x z : Site L} (hx : Inside 12 (point h x)) (hz : Inside 12 (point h z)) :
    ((237/1000)/h)^6 * ((1076/1000 * (1095/1000))^3 * pinFactor (point h x) (point h z)) ≤
      ∑ u, ∑ v, insertWeight h x z u v := by
  have hp : 0 < h := by linarith only [hh]
  have ht : 0 < wingTick h := by linarith only [(tick_sizes hh).1,(tick_sizes hh).2.1]
  apply le_trans (mul_le_mul_of_nonneg_left (pinLaw_fold hh hl hx hz) (by positivity))
  simp only [Finset.mul_sum]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  by_cases h₁ : PinIn h u ∧ PinIn h v
  · apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul (wing_lower hh hl hx h₁.1)
      (wing_lower hh hl hz h₁.2) (mul_nonneg (by positivity) (bell_pos _ _).le)
      (by have := walk_strict ht x u;positivity)) (pinLaw_nn u v))
    exact le_of_eq (by ring)
  simp only [insertWeight,pinLaw,ite_eq_right h₁,zero_div,mul_zero,le_refl]

theorem insert_floor {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (x z : Site L) :
    15/10000/h^3 * (broadBody h x z * (1-failure h x z)) ≤
      ∑ u, ∑ v, insertWeight h x z u v := by
  by_cases he : Inside 12 (point h x) ∧ Inside 12 (point h z)
  · have hp : 0 < h := by linarith only [hh]
    apply le_trans _ (insert_fold hh hl he.1 he.2)
    apply le_trans (mul_le_mul_of_nonneg_left (old_factor hh hl he.1 he.2) (by positivity))
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pinFactor_pos _ _).le
    field_simp
    norm_num
  rw [failure,ite_eq_right he,sub_self,mul_zero,mul_zero]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => insert_nn hh _ _ _ _

end BH

end

/-!
## Normalized free bridges, support and contact costs
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

structure Arc (L n : ℕ) (h g : ℝ) where
  t : ℝ
  r : ℕ
  hsize : 5000 ≤ h
  room : 512*h ≤ L+3
  coupl : 0 ≤ g
  steps : 0 < n
  duration : 500000 ≤ t
  extent : t ≤ 4*h^2
  fine : t/n ≤ 1/4

namespace Arc

variable (R : Arc L n h g)

theorem pos : 0 < R.t := lt_of_lt_of_le (by norm_num) R.duration

def δ := R.t / n

theorem step_pos : 0 < R.δ := div_pos R.pos (by exact_mod_cast R.steps)

theorem total : n * R.δ = R.t := mul_div_cancel₀ _ (by exact_mod_cast R.steps.ne')

def seg := slice L R.coupl R.step_pos.le n

theorem single : R.seg.single (fun _ => 1) = walk L R.t :=
  runFilm_single L R.coupl R.pos.le R.steps

theorem cost_symm (a b : Film L n) : R.seg.cost a b = R.seg.cost b a := by
  simp only [seg,fee_sum]
  exact sum_congr rfl fun _ _ => by unfold sameSite; split_ifs <;> first | rfl | grind

def openPath (x y : Site L) (a : Film L n) :=
  R.seg.trialPath (fenced (Zone y R.r)) x y a

theorem path_le (x y : Site L) (a : Film L n) :
    R.openPath x y a ≤ R.seg.w a := by
  rw [openPath,Segment.trialPath]
  have hp := R.seg.nonneg a
  rcases fenced_iff (Zone y R.r) a with h₀|h₀ <;> split_ifs <;> simp [h₀,hp]

theorem path_eq (x y : Site L) (a : Film L n) :
    R.openPath x y a = track R.coupl R.step_pos.le R.r x y a * walk L R.t x y := by
  unfold track
  rw [R.total,div_mul_cancel₀ _ (walk_strict R.pos x y).ne']
  rfl

theorem path_nn (x y : Site L) (a : Film L n) :
    0 ≤ R.openPath x y a := by
  rw [path_eq]
  exact mul_nonneg (track_nn _ _ _ _ _ _) (walk_strict R.pos _ _).le

def base (x y : Site L) := ∑ a, R.openPath x y a

theorem base_nn (x y : Site L) : 0 ≤ R.base x y := sum_nonneg fun _ _ => R.path_nn _ _ _

theorem base_lower {x y : Site L} (he : Buffered R.t R.r x y) :
    999/1000 * walk L R.t x y ≤ R.base x y := by
  have ht : n*R.δ ≤ 4*h^2 := R.total.trans_le R.extent
  have hq := track_range R.coupl R.step_pos R.hsize R.room R.steps ht
    (x := x) (y := y) (r := R.r) (by rwa [R.total])
  simp only [base,R.path_eq,← sum_mul]
  exact mul_le_mul_of_nonneg_right hq.1 (walk_strict R.pos _ _).le

theorem base_pos {x y : Site L} (he : Buffered R.t R.r x y) :
    0 < R.base x y := lt_of_lt_of_le (mul_pos (by norm_num) (walk_strict R.pos _ _))
      (R.base_lower he)

def fly (x y : Site L) (a : Film L n) := R.openPath x y a / R.base x y

theorem fly_nn (x y : Site L) (a : Film L n) : 0 ≤ R.fly x y a :=
  div_nonneg (R.path_nn _ _ _) (R.base_nn _ _)

theorem fly_total {x y : Site L} (he : Buffered R.t R.r x y) :
    ∑ a, R.fly x y a = 1 := by
  unfold fly
  rw [← sum_div]
  exact div_self (R.base_pos he).ne'

theorem fly_stays {x y : Site L} {a : Film L n} (ha : 0 < R.fly x y a) :
    R.seg.src a = x ∧ R.seg.dst a = y ∧ ∀ i : MomentPair n, Zone y R.r (readAt L i a) := by
  unfold fly openPath Segment.trialPath at ha
  split at ha
  · next he =>
    refine ⟨he.1.symm,he.2.symm,fenced_reads _ a ?_⟩
    by_contra h₀
    have hf := (fenced_iff (Zone y R.r) a).resolve_right (fun h₁ => h₀ (by rw [h₁];norm_num))
    rw [hf,zero_mul,zero_div] at ha
    exact lt_irrefl _ ha
  simp at ha

end Arc

end

section

variable {n : ℕ} {h g : ℝ}

namespace Arc

variable (R : Arc L n h g)

def Fit (x y : Site L) := Buffered R.t R.r x y ∧ CloseFor R.t x y

theorem fly_le {x y : Site L} (hf : R.Fit x y) (a : Film L n) :
    R.fly x y a ≤ 1000/999 * track R.coupl R.step_pos.le R.r x y a := by
  rw [fly,path_eq,div_le_iff₀ (R.base_pos hf.1)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (R.base_lower hf.1)
    (mul_nonneg (by norm_num) (track_nn _ _ _ _ _ _)))
  exact le_of_eq (by ring)

theorem fly_cap {x y : Site L} (hf : R.Fit x y) (i : MomentPair n) (z : Site L) :
    exposure (R.fly x y) i z ≤ returnCap R.δ i := by
  have hi : 500000 ≤ n*R.δ := R.duration.trans_eq R.total.symm
  have hs : n*R.δ ≤ 4*h^2 := R.total.trans_le R.extent
  have h₁ := track_cap R.coupl R.step_pos.le R.r R.hsize R.room hi hs (x := x) (y := y)
    (by rw [R.total];exact hf.2) i z
  have h₂ := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left
    (R.fly_le hf a) (show 0 ≤ sameSite (readAt L i a) z by unfold sameSite;split <;> simp)
  simp only [mul_left_comm _ (1000/999:ℝ),← Finset.mul_sum] at h₂
  apply h₂.trans
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  rw [returnCap]
  linarith only [transient_pos (markTime_nn R.step_pos.le i)]

theorem fly_fixed {x y : Site L} (hf : R.Fit x y) (b : Film L n) :
    ∑ a, R.fly x y a * R.seg.cost a b ≤ 49*g := by
  have hi : 500000 ≤ n*R.δ := R.duration.trans_eq R.total.symm
  have hs : n*R.δ ≤ 4*h^2 := R.total.trans_le R.extent
  have h₁ := track_fixed R.coupl R.step_pos.le R.r R.hsize R.room hi hs R.fine (x := x)
    (y := y) (by rw [R.total];exact hf.2) b
  have h₂ := sum_le_sum (s := univ) fun a _ =>
    mul_le_mul_of_nonneg_right (R.fly_le hf a) (R.seg.repels a b)
  simp only [mul_assoc,← Finset.mul_sum] at h₂
  apply h₂.trans
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  linarith only [R.coupl]

def against (x y : Site L) (b : Film L n) :=
  ∑ a, R.fly x y a * R.seg.cost a b

theorem against_nn (x y : Site L) (b : Film L n) :
    0 ≤ R.against x y b :=
  sum_nonneg fun _ _ => mul_nonneg (R.fly_nn _ _ _) (R.seg.repels _ _)

theorem against_total (x y : Site L) (B : Family (Film L n) N) :
    ∑ j, R.against x y (B j) =
      g*integralObs (fun _ => R.δ/2) (exposure (R.fly x y)) (observe B) := by
  rw [← exposure_total R.coupl R.step_pos.le]
  simp only [against,mul_sum]
  rw [sum_comm]
  rfl

end Arc

end

end BH

end

/-!
## One grid for four arcs and their common target
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L : ℕ}

section

variable {n : ℕ} {h g : ℝ}

structure Frame (L n : ℕ) (h g : ℝ) : Prop where
  size : 5000 ≤ h
  room : 512*h ≤ L+3
  coupl : 0 ≤ g
  steps : 0 < n
  fine : wingTick h / n ≤ 1/4

namespace Frame

variable (F : Frame L n h g)

include F

theorem pos : 0 < h := by linarith only [F.size]

def inner : Arc L n h g where
  t := innerTick h
  r := innerRadius h
  hsize := F.size
  room := F.room
  coupl := F.coupl
  steps := F.steps
  duration := (tick_sizes F.size).1
  extent := (tick_sizes F.size).2.1.trans (tick_sizes F.size).2.2
  fine := (div_le_div_of_nonneg_right (tick_sizes F.size).2.1 (Nat.cast_nonneg n)).trans F.fine

def wing : Arc L n h g where
  t := wingTick h
  r := wingRadius h
  hsize := F.size
  room := F.room
  coupl := F.coupl
  steps := F.steps
  duration := (tick_sizes F.size).1.trans (tick_sizes F.size).2.1
  extent := (tick_sizes F.size).2.2
  fine := F.fine

theorem inner_fit {u y c : Site L} (hu : PinIn h (u-c)) (hy : CoreIn h (y-c)) :
    F.inner.Fit u y := by
  have hi := inner_range F.size F.room hu hy
  rcases hi with ⟨⟨hr,hz,hf⟩,hc⟩
  unfold Zone at hz
  unfold CloseFor at hc
  rw [sub_sub_sub_cancel_right] at hz hf hc
  exact ⟨⟨hr,hz,hf⟩,hc⟩

theorem wing_fit {u x c : Site L} (hx : Inside 12 (point h (x-c))) (hu : PinIn h (u-c)) :
    F.wing.Fit x u := by
  rcases wing_range F.size F.room hx hu with ⟨⟨hr,hz,hf⟩,hc⟩
  unfold Zone at hz
  unfold CloseFor at hc
  rw [sub_sub_sub_cancel_right] at hz hf hc
  exact ⟨⟨hr,hz,hf⟩,hc⟩

end Frame

theorem Frame.eventually (hg : 0 ≤ g) (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) :
    ∀ᶠ n in atTop, Frame L n h g := by
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4 * wingTick h))] with n hn hf
  refine ⟨hh,hl,hg,hn,(div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr ?_⟩
  linarith only [hf]

end

section

variable {n : ℕ} {h g : ℝ}

/-- A prescribed target for an auxiliary mark. -/
structure Plot (L : ℕ) (h : ℝ) where
  center : Site L
  area : Finset (Site L)
  rate : ℝ
  rate_nn : 0 ≤ rate
  size : 15/1000*h^3 ≤ area.card
  enough : 3/10000*h^3 ≤ rate * area.card
  inside : ∀ y ∈ area, CoreIn h (y-center)
  price : ∀ y ∈ area, rate*Real.exp (12*sizeSq (point h (y-center))) ≤ 1/7*(791/1000)^6

theorem self_rate {y : Vec3} (hy : sizeSq y ≤ 48/1000) :
    195/10000*Real.exp (12*sizeSq y) ≤ 1/7*(791/1000)^6 := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (le_highExp 0 (by norm_num : 0 ≤ (576/1000:ℝ)) (by norm_num)
      (by linarith only [hy])) (by norm_num))
  norm_num [highExp,lowExp]

theorem pair_rate {y : Vec3} (hy : sizeSq y ≤ 96/1000) :
    11/1000*Real.exp (12*sizeSq y) ≤ 1/7*(791/1000)^6 := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (le_highExp 1 (by norm_num : 0 ≤ (152/1000:ℝ)) (by norm_num)
      (by linarith only [hy])) (by norm_num))
  norm_num [highExp,lowExp]

namespace Plot

variable (T : Plot L h) (F : Frame L n h g)

def eligible (u v : Site L) := PinIn h (u-T.center) ∧ PinIn h (v-T.center)

def seed (u v : Site L) := T.rate * pinLaw h (u-T.center) (v-T.center)

theorem seed_nn (u v : Site L) : 0 ≤ T.seed u v :=
  mul_nonneg T.rate_nn (pinLaw_nn _ _)

theorem seed_eligible {u v : Site L} (h₀ : 0 < T.seed u v) : T.eligible u v := by
  by_contra h'
  unfold eligible at h'
  simp [seed,pinLaw,h'] at h₀

theorem seed_le {y : Site L} (hy : y ∈ T.area) (u v : Site L) :
    T.seed u v ≤ 1/7 * (F.inner.base u y * F.inner.base v y) := by
  by_cases ht : T.eligible u v
  · have hu := (F.inner_fit ht.1 (T.inside y hy)).1
    have hv := (F.inner_fit ht.2 (T.inside y hy)).1
    have he := pinLaw_upper F.size F.room (T.inside y hy) (by norm_num) T.rate_nn (T.price y hy)
      (u-T.center) (v-T.center)
    have hp : 0 < innerTick h := F.inner.pos
    rw [walk_relocate hp.le,walk_relocate hp.le] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (F.inner.base_lower hu) (F.inner.base_lower hv)
        (mul_nonneg (by norm_num) (walk_strict hp v y).le)
        (F.inner.base_nn _ _)) (by norm_num))
  exact (le_of_not_gt (mt (T.seed_eligible) ht)).trans (mul_nonneg
    (by norm_num) (mul_nonneg (F.inner.base_nn _ _) (F.inner.base_nn _ _)))

end Plot

end

end BH

end
