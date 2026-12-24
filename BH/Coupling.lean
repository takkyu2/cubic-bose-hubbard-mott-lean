module

public import BH.PairedPaths

/-!
# Common assignments on connected sets and comparison of costs
-/

@[expose] public section
noncomputable section

/-!
## Mean interaction of a free marked proposal with a fixed admissible proposal
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

theorem walk_tiny {t : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    (ht : 250000 ≤ t) (ht' : t ≤ 4*h^2) (x y : Site L) :
    walk L t x y ≤ 23/1000/(t*Real.sqrt t) := by
  have hp : 0 < t := by linarith
  have hu (z : Coord L) : periodic L t z ≤ 284/1000 / Real.sqrt t := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (periodic_all hh hl hp ht' z)
      (Real.sqrt_nonneg t),(central_band ht).2]
  rw [walk_product hp.le]
  apply (prod_le_prod₀ (s := univ) (fun j _ => (periodic_pos hp ((y-x) j)).le) (fun j _ => hu ((y-x) j))).trans
  rw [prod_const,card_univ,Fintype.card_fin,div_pow,
    show Real.sqrt t ^ 3 = t*Real.sqrt t by rw [pow_succ,Real.sq_sqrt hp.le]]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

def sectorCap (h t : ℝ) :=
  let s := 4/25*h
  12/h^3 * early (2/5*s^2) t + (9/100)/s^3 * peakCap (t/s^2)

theorem sectorCap_nn (hh : 0 < h) (t : ℝ) : 0 ≤ sectorCap h t := by
  apply add_nonneg
  · exact mul_nonneg (by positivity) (by unfold early;split <;> simp)
  exact mul_nonneg (by positivity) (peakCap_pos _).le

theorem sectorCap_le {t : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (ht : 0 ≤ t)
    (ht' : t ≤ 4*h^2) (A : Finset (Site L)) (ha : 3/100*h^3 ≤ A.card)
    (z : Site L) :
    ∑ y ∈ A, walk L t z y ≤ sectorCap h t * A.card := by
  let s := 4/25*h
  have hp : 0 < h := by linarith only [hh]
  have hs : 0 < s := by unfold s;positivity
  by_cases he : t ≤ 2/5*s^2
  · apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => walk_nonneg ht z _))
    rw [walk_row]
    apply le_trans _ (mul_le_mul_of_nonneg_left ha (sectorCap_nn hp _))
    have hu : t/s^2 ≤ 2/5 := (div_le_iff₀ (by positivity)).mpr he
    have hm : Real.sqrt (2/5) ≤ 633/1000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    change 1 ≤ (12/h^3 * early (2/5*s^2) t + (9/100)/s^3 * peakCap (t/s^2)) * _
    rw [early,ite_eq_left he,peakCap,max_eq_left hu]
    unfold s
    field_simp
    linarith only [hm]
  have ht₀ : 250000 ≤ t := by
    unfold s at he
    nlinarith only [he,hh]
  have hu : 2/5 ≤ t/s^2 := (le_div_iff₀ (by positivity)).mpr (le_of_not_ge he)
  apply le_trans (sum_le_sum (s := A) fun y _ => walk_tiny hh hl ht₀ ht' z y)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  change _ ≤ 12/h^3 * early (2/5*s^2) t + (9/100)/s^3 * peakCap (t/s^2)
  rw [early,ite_eq_right he,mul_zero,zero_add,peakCap,max_eq_right hu,Real.sqrt_div ht,
    Real.sqrt_sq hs.le]
  have hp' : 0 < t := by linarith
  field_simp
  norm_num

end

section

variable {n : ℕ} {h g : ℝ}

theorem back_quadrature {δ : ℝ} (hd : 0 ≤ δ) (f : ℝ → ℝ) (hf : Antitone f) (n : ℕ) :
    ∑ i : MomentPair n, δ/2 * f ((n-instant i:ℕ)*δ) ≤
      ∑ j : Fin n, δ * f (j.val*δ) := by
  let q := fun i : ℕ => δ * f (i*δ)
  have ha : Antitone q := fun _ _ h => mul_le_mul_of_nonneg_left
    (hf (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hd)) hd
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [show (∑ i : MomentPair n, δ * f ((n-instant i:ℕ)*δ)) = ∑ i : MomentPair n, q (instant i)
    from reflected_quadrature q,div_le_iff₀ (by norm_num),mul_comm _ 2]
  exact mesh_quadrature q ha

theorem Frame.cap_grid (F : Frame L n h g) :
    ∑ i : MomentPair n, F.inner.δ/2 * sectorCap h ((n-instant i:ℕ)*F.inner.δ) ≤
      88/100/h := by
  let s := 4/25*h
  let δ := F.inner.δ
  have hh := F.pos
  have hd : 0 < δ := F.inner.step_pos
  have hs : 0 < s := by unfold s;positivity
  have ha : Antitone (early (2/5*s^2)) := by
    intro x y hy
    unfold early; split_ifs <;> linarith
  have hb : Antitone (fun t => peakCap (t/s^2)) :=
    fun _ _ h => peakCap_anti (div_le_div_of_nonneg_right h (by positivity))
  have h₁ := (back_quadrature hd.le _ ha n).trans (early_grid (by positivity) hd.le n)
  have h₂ : ∑ i : MomentPair n, δ/2 * peakCap (((n-instant i:ℕ)*δ)/s^2) ≤
      134/100*s^2 := by
    apply (back_quadrature hd.le _ hb n).trans
    rw [← div_le_iff₀ (by positivity)]
    simp only [sum_div,mul_div_right_comm δ _ (s^2),mul_div_assoc (_:ℝ) δ (s^2)]
    have hu : δ/s^2 ≤ 1/40 := by
      rw [div_le_iff₀ (by positivity)]
      have ht : 1 ≤ s := by unfold s;linarith only [F.size]
      linarith only [pow_le_pow_left₀ (by norm_num) ht 2,
        show δ ≤ 1/40 from F.small_step]
    exact peak_grid (by positivity) hu n
  change ∑ i : MomentPair n, δ/2 * (12/h^3 * early (2/5*s^2) ((n-instant i:ℕ)*δ) +
    9/100/s^3 * peakCap (((n-instant i:ℕ)*δ)/s^2)) ≤ _
  simp only [mul_add,mul_left_comm (δ/2) (12/h^3),mul_left_comm (δ/2) (9/100/s^3),
    sum_add_distrib,← mul_sum (a := 12/h^3),← mul_sum (a := 9/100/s^3)]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  unfold s
  field_simp
  nlinarith only [F.size,show δ ≤ 1/40 from F.small_step]

end

section

variable {n : ℕ} {h g : ℝ}

namespace Plot

variable (T : Plot L h) (F : Frame L n h g)

def Large := 3/100*h^3 ≤ T.area.card ∧ T.rate = 11/1000

theorem seed_flip (u v : Site L) : T.seed u v = T.seed v u := by
  simp only [seed,pinLaw,and_comm,jointScore_swap]

theorem seed_point {y : Site L} (hy : y ∈ T.area)
    (u v : Site L) (i : MomentPair n) (w : Site L) :
    T.seed u v * exposure (F.inner.fly v y) i w ≤
    1/7 * (walk L F.inner.t u y * (walk L (instant i*F.inner.δ) v w *
      walk L ((n-instant i:ℕ)*F.inner.δ) w y)) := by
  have hd := F.inner.step_pos
  have hp : 0 < innerTick h := F.inner.pos
  rcases (T.seed_nn u v).eq_or_lt with hv|hv
  · rw [← hv,zero_mul]
    exact mul_nonneg (by norm_num) (mul_nonneg (walk_nonneg F.inner.pos.le _ _)
      (mul_nonneg (walk_nonneg (by positivity) _ _) (walk_nonneg (by positivity) _ _)))
  have he := pinLaw_upper F.size F.room (T.inside y hy) (by norm_num) T.rate_nn (T.price y hy)
    (u-T.center) (v-T.center)
  rw [walk_relocate hp.le,walk_relocate hp.le] at he
  have hx := F.inner.fly_arch (F.inner_fit (T.seed_eligible hv).2 (T.inside _ hy)) i w
  apply le_trans (mul_le_mul_of_nonneg_left hx hv.le)
  apply le_trans (mul_le_mul_of_nonneg_right he (mul_nonneg (by norm_num)
    (arch_pos (by positivity) (by positivity) _ _ _)))
  rw [arch,markTime_eq,F.inner.total]
  have hm := walk_strict F.inner.pos v y
  change (1:ℝ)/7 * (999/1000*walk L F.inner.t u y * (999/1000*walk L F.inner.t v y)) * _ ≤ _
  field_simp
  linarith only [mul_nonneg (walk_nonneg F.inner.pos.le u y)
    (mul_nonneg (walk_nonneg (by positivity : 0 ≤ instant i*F.inner.δ) v w)
      (walk_nonneg (by positivity : 0 ≤ F.inner.δ*(n-instant i:ℕ)) w y))]

end Plot

end

section

variable {n : ℕ} {h g : ℝ}

namespace Plot

variable (T : Plot L h) (F : Frame L n h g)

theorem seed_signal (ht : T.Large) (i : MomentPair n) (w : Site L) :
    ∑ u, ∑ v, T.seed u v * T.ray F v i w ≤
      1/7 * sectorCap h ((n-instant i:ℕ)*F.inner.δ) := by
  let r : ℝ := (n-instant i:ℕ)*F.inner.δ
  have hd := F.inner.step_pos
  have he (y : Site L) (hy : y ∈ T.area) :
      ∑ u, ∑ v, T.seed u v * exposure (F.inner.fly v y) i w ≤ 1/7 * walk L r w y := by
    apply (sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ =>
      T.seed_point F hy u v i w).trans
    simp only [← mul_sum,← sum_mul,walk_col,one_mul]
    exact le_rfl
  have hr : r ≤ 4*h^2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n (instant i))) hd.le).trans
      (F.inner.total.trans_le F.inner.extent)
  have hu := sectorCap_le F.size F.room (by unfold r;positivity) hr T.area ht.1 w
  simp only [ray,← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (T.area_pos F.pos)]
  simp only [mul_sum]
  simp_rw [sum_comm (s := (univ : Finset (Site L))) (t := T.area)]
  apply (sum_le_sum he).trans
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

theorem seed_meeting (ht : T.Large) {p : Site L} (hp : PinIn h (p-T.center))
    (i : MomentPair n) :
    (∑ u, ∑ v, T.seed u v * (∑ w, T.ray F v i w * T.ray F p i w)) ≤
      1/7 * sectorCap h ((n-instant i:ℕ)*F.inner.δ) := by
  have he := sum_le_sum (s := univ) fun w _ =>
    mul_le_mul_of_nonneg_right (T.seed_signal F ht i w) (T.ray_nn F p i w)
  rw [← Finset.mul_sum,T.ray_sum F hp,mul_one] at he
  simp only [Finset.sum_mul,mul_assoc] at he
  simp only [Finset.mul_sum]
  apply le_trans _ he
  rw [sum_cycle₃]

end Plot

end

section

variable {n : ℕ} {h g : ℝ}

namespace Plot

variable (T : Plot L h) (F : Frame L n h g)

theorem seed_overlap (ht : T.Large) {p : Site L} (hp : PinIn h (p-T.center)) :
    (∑ u, ∑ v, T.seed u v * T.overlap F v p) ≤ 13/100*(g/h) := by
  have he := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (T.seed_meeting F ht hp i) (half_pos F.inner.step_pos).le
  have hu := mul_le_mul_of_nonneg_left he F.coupl
  apply le_trans _ (hu.trans ?_)
  · simp only [overlap,Finset.mul_sum]
    rw [sum_cycle₃]
    refine le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_)
    ring
  simp only [mul_left_comm (F.inner.δ/2) (1/7:ℝ),← Finset.mul_sum (a := (1/7:ℝ))]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left F.cap_grid
    (by norm_num : (0:ℝ) ≤ 1/7)) F.coupl).trans
  have hh := F.pos
  field_simp
  linarith only [F.coupl]

def affinity (p q : Slot L) := 10^7 * T.likeness F p q

theorem seed_affinity (s : Scale L N g h) (ht : T.Large) {p : Slot L}
    (hp : T.eligible p.1 p.2) :
    (∑ u, ∑ v, T.seed u v * T.affinity F (u,v) p) ≤
      31/10^5 * seedMass L h T.rate := by
  have hu : (∑ u, ∑ v, T.seed u v * T.overlap F u p.1) ≤ 13/100*(g/h) := by
    rw [sum_comm]
    simpa only [T.seed_flip] using T.seed_overlap F ht hp.1
  have he : g/h ≤ 1/(38*10^10) := by
    rw [div_le_div_iff₀ s.pos (by norm_num)]
    have ht' := mul_le_mul_of_nonneg_left s.bulk_floor s.coupling.le
    unfold healingCount at ht'
    linarith only [s.higher,ht']
  have hy := (T.seed_range F).1
  rw [ht.2] at hy
  simp only [affinity,likeness,mul_left_comm (T.seed _ _) (10^7:ℝ),← mul_sum (a := (10^7:ℝ))]
  simp only [mul_add,sum_add_distrib]
  rw [ht.2]
  linarith only [hu,T.seed_overlap F ht hp.2,he,hy]

end Plot

end

end BH

end

/-!
## Simultaneous concentration of sums of vectors with mutually exclusive marks
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

def innerF (v w : T → ℝ) := ∑ i, v i * w i

def normF (v : T → ℝ) := Real.sqrt (innerF v v)

theorem innerF_nn (v : T → ℝ) : 0 ≤ innerF v v :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem innerF_le (v w : T → ℝ) : innerF v w ≤ normF v * normF w := by
  simpa only [innerF,normF,sq] using Real.sum_mul_le_sqrt_mul_sqrt univ v w

theorem innerF_add (v w : T → ℝ) :
    innerF (v+w) (v+w) = innerF v v + 2*innerF v w + innerF w w := by
  simp only [innerF,Pi.add_apply,add_mul,mul_add,sum_add_distrib,mul_comm (w _) (v _)]
  ring

omit [Fintype Ω] in
theorem innerF_sum (v : Ω → T → ℝ) (I : Finset Ω) (w : T → ℝ) :
    innerF (∑ i ∈ I, v i) w = ∑ i ∈ I, innerF (v i) w := by
  simp only [innerF,Finset.sum_apply,sum_mul]
  rw [sum_comm]

theorem innerF_flip (v w : T → ℝ) : innerF v w = innerF w v := by
  simp only [innerF,mul_comm]

omit [Fintype Ω] [Fintype κ] in
theorem innerF_total (v : Ω → T → ℝ) (w : κ → T → ℝ) (I : Finset Ω) (J : Finset κ) :
    innerF (∑ i ∈ I, v i) (∑ j ∈ J, w j) =
      ∑ i ∈ I, ∑ j ∈ J, innerF (v i) (w j) := by
  rw [innerF_sum]
  exact sum_congr rfl fun i _ => by
    rw [innerF_flip,innerF_sum]
    exact sum_congr rfl fun _ _ => innerF_flip _ _

def bary (q : Ω → ℝ) (x : Ω → T → ℝ) : T → ℝ := fun i => ∑ a, q a * x a i

theorem innerF_weight (q : Ω → ℝ) (x : Ω → T → ℝ) (v : T → ℝ) :
    innerF (bary q x) v = ∑ a, q a * innerF (x a) v := by
  simp only [innerF,bary,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

def lengthF (v : T → ℝ) := Real.sqrt (10^6 + innerF v v)

theorem lengthF_floor (v : T → ℝ) : 1000 ≤ lengthF v := by
  exact (Real.le_sqrt (by norm_num) (by have := innerF_nn v;positivity)).mpr
    (by linarith [innerF_nn v])

theorem lengthF_pos (v : T → ℝ) : 0 < lengthF v :=
  lt_of_lt_of_le (by norm_num) (lengthF_floor v)

theorem lengthF_sq (v : T → ℝ) : lengthF v ^ 2 = 10^6 + innerF v v :=
  Real.sq_sqrt (by have := innerF_nn v; positivity)

theorem normF_le (v : T → ℝ) : normF v ≤ lengthF v :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (by norm_num))

def boost (v w : T → ℝ) := (innerF w v + 1/2) / lengthF v

theorem boost_step (v w : T → ℝ) (hw : innerF w w ≤ 1) :
    lengthF (v+w) - lengthF v ≤ boost v w := by
  rw [boost,le_div_iff₀ (lengthF_pos v),innerF_flip w v]
  have he := lengthF_sq (v+w)
  rw [innerF_add] at he
  linarith only [he,lengthF_sq v,hw,sq_nonneg (lengthF (v+w) - lengthF v)]

theorem boost_max (v w : T → ℝ) (hw : innerF w w ≤ 1) :
    boost v w ≤ 1001/1000 := by
  have hn : normF w ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hw⟩
  have hs : innerF w v ≤ 1*lengthF v := (innerF_le _ _).trans
    (mul_le_mul hn (normF_le v) (Real.sqrt_nonneg _) zero_le_one)
  rw [boost,div_le_iff₀ (lengthF_pos v)]
  linarith only [lengthF_floor v,hs]

theorem boost_exp {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1001/1000) :
    Real.exp (d/5) ≤ 1+223/1000*d := by
  have ht : Real.exp (1001/5000) ≤ 1223/1000 :=
    (le_highExp 0 (by norm_num : (0:ℝ) ≤ 1001/5000) (by norm_num) (by norm_num)).trans
      (by norm_num [highExp,lowExp])
  have he := convexOn_exp.2 (Set.mem_univ ((1001:ℝ)/5000)) (Set.mem_univ 0)
    (show 0 ≤ d/(1001/1000) by positivity)
    (sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hu)) (add_sub_cancel _ _)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one,
    show d/(1001/1000)*(1001/5000) = d/5 by ring] at he
  linarith only [he,mul_le_mul_of_nonneg_left ht hd,hd]

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

theorem bary_le {q : Ω → ℝ} {x : Ω → T → ℝ} (hq : ∀ a, 0 ≤ q a)
    (h : ∀ a, 0 < q a → ∑ b, q b * innerF (x b) (x a) ≤ 31/10^5 * ∑ b, q b) :
    normF (bary q x) ≤ 177/10000 * ∑ a, q a := by
  have hs : 0 ≤ ∑ a, q a := sum_nonneg fun _ _ => hq _
  rw [normF,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [innerF_weight]
  have he (a : Ω) : q a * innerF (x a) (bary q x) ≤ q a * (31/10^5*∑ b, q b) := by
    rcases (hq a).eq_or_lt with hy|hy
    · rw [← hy,zero_mul,zero_mul]
    rw [innerF_flip,innerF_weight]
    exact mul_le_mul_of_nonneg_left (h a hy) hy.le
  apply le_trans (sum_le_sum (s := univ) fun a _ => he a)
  rw [← sum_mul]
  linarith only [sq_nonneg (∑ a, q a)]

def payout (v w : T → ℝ) :=
  Real.exp ((lengthF (v+w)-lengthF v-205/10000)/5)

theorem average_payout {q : Ω → ℝ} {x : Ω → T → ℝ} (hq : ∀ a, 0 ≤ q a)
    (h : ∀ a, 0 < q a → ∑ b, q b * innerF (x b) (x a) ≤ 31/10^5 * ∑ b, q b)
    (h' : ∀ a, 0 < q a → innerF (x a) (x a) ≤ 1) (v : T → ℝ)
    (hv : ∀ a, 0 ≤ innerF (x a) v) :
    ∑ a, payout v (x a)*q a ≤ ∑ a, q a := by
  have hs : 0 ≤ ∑ a, q a := sum_nonneg fun _ _ => hq _
  have hu : ∑ a, boost v (x a)*q a ≤ 182/10000*∑ a, q a := by
    simp only [boost,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib,
      mul_comm (innerF _ v) (q _),← mul_sum,← innerF_weight]
    rw [div_le_iff₀ (lengthF_pos _)]
    have hc := (innerF_le (bary q x) v).trans
      (mul_le_mul (bary_le hq h) (normF_le v) (Real.sqrt_nonneg _) (by positivity))
    linarith only [hc,mul_le_mul_of_nonneg_right (lengthF_floor v) hs]
  have he (a : Ω) : payout v (x a) * q a * Real.exp (205/50000) ≤
      (1+223/1000*boost v (x a))*q a := by
    rcases (hq a).eq_or_lt with hy|hy
    · simp [← hy]
    rw [mul_right_comm,payout,← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ hy.le
    apply le_trans _ (boost_exp (div_nonneg (add_nonneg (hv a) (by norm_num))
      (lengthF_pos v).le) (boost_max v _ (h' _ hy)))
    exact Real.exp_le_exp.mpr (by have hl := boost_step v _ (h' a hy);unfold boost at hl;linarith only [hl])
  apply le_of_mul_le_mul_right _ (Real.exp_pos (205/50000))
  rw [sum_mul (a := Real.exp _)]
  apply le_trans (sum_le_sum (s := univ) fun a _ => he a)
  simp only [add_mul,one_mul,sum_add_distrib,mul_assoc,← mul_sum]
  linarith only [hu,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (205/50000)) hs,hs]

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

variable {K : Type}

structure Campaign (K Ω T : Type) where
  hit : K → Ω → Prop
  solo : ∀ k j a, hit k a → hit j a → k = j
  vec : K → Ω → T → ℝ
  nn : ∀ k a t, 0 ≤ vec k a t

namespace Campaign

variable (P : Campaign K Ω T)

def assembly (I : Finset κ) (k : K) (A : κ → Ω) :=
  I.filter fun i => P.hit k (A i)

def chain (I : Finset κ) (k : K) (A : κ → Ω) :=
  ∑ i ∈ P.assembly I k A, P.vec k (A i)

def index (I : Finset κ) (k : K) (A : κ → Ω) :=
  (lengthF (P.chain I k A) - 1000 - 205/10000*(P.assembly I k A).card)/5

def Fair (p : Law Ω) (k : K) :=
  ∀ v : T → ℝ, (∀ a, 0 ≤ innerF (P.vec k a) v) →
    (∑ a, payout v (P.vec k a) * (if P.hit k a then p.pm a else 0)) ≤
      ∑ a, if P.hit k a then p.pm a else 0

omit [Fintype κ] [Fintype Ω] in
theorem chain_nn (I : Finset κ) (k : K) (A : κ → Ω) (a : Ω) :
    0 ≤ innerF (P.vec k a) (P.chain I k A) :=
  sum_nonneg fun t _ => mul_nonneg (P.nn _ _ _)
    (by unfold chain;rw [Finset.sum_apply];exact sum_nonneg fun _ _ => P.nn _ _ _)

omit [Fintype κ] [Fintype Ω] in
theorem step {I : Finset κ} (k : K) (A : κ → Ω) {i : κ} (hi : i ∉ I) (a : Ω) :
    Real.exp (P.index (insert i I) k (Function.update A i a)) =
    Real.exp (P.index I k A) *
      (if P.hit k a then payout (P.chain I k A) (P.vec k a) else 1) := by
  have he : P.assembly I k (Function.update A i a) = P.assembly I k A := by
    apply filter_congr
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
  have hq : ∑ j ∈ P.assembly I k A, P.vec k (Function.update A i a j) =
      ∑ j ∈ P.assembly I k A, P.vec k (A j) := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_of_not_mem (mem_filter.mp hj).1 hi)]
  have hn : i ∉ P.assembly I k A := fun h => hi (mem_filter.mp h).1
  have ht : P.assembly (insert i I) k (Function.update A i a) =
      if P.hit k a then insert i (P.assembly I k A) else P.assembly I k A := by
    rw [assembly,filter_insert,Function.update_self]
    unfold assembly at he ⊢
    rw [he]
  rw [index,chain,ht]
  split
  · rw [sum_insert hn,hq,Function.update_self,add_comm,card_insert_of_notMem hn,
      Nat.cast_add_one,payout,← Real.exp_add]
    unfold index chain
    congr 1;ring
  rw [hq,mul_one]
  rfl

end Campaign

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Campaign

variable {K : Type} (P : Campaign K Ω T)

omit [Fintype κ] in
theorem paid (p : Law Ω) (J : Finset K) (hf : ∀ k ∈ J, P.Fair p k)
    (I : Finset κ) (A : κ → Ω) :
    p.avg (fun a => ∏ k ∈ J, if P.hit k a then payout (P.chain I k A) (P.vec k a) else 1) ≤ 1 := by
  let r k a := payout (P.chain I k A) (P.vec k a)
  let t k a := if P.hit k a then r k a - 1 else 0
  have he (a) : (∏ k ∈ J, if P.hit k a then r k a else 1) =
      1 + ∑ k ∈ J, t k a := by
    by_cases hx : ∃ k ∈ J, P.hit k a
    · obtain ⟨k,hk,hu⟩ := hx
      have hh (j) (_ : j ∈ J) (hn : j ≠ k) : ¬ P.hit j a :=
        fun hj => hn (P.solo _ _ a hj hu)
      rw [prod_eq_single_of_mem _ hk (fun j hj hn => ite_eq_right (hh j hj hn)),
        sum_eq_single_of_mem _ hk (fun j hj hn => ite_eq_right (hh j hj hn))]
      simp [hu]
    push Not at hx
    rw [prod_eq_one (fun j hj => ite_eq_right (hx j hj)),
      sum_eq_zero (fun j hj => ite_eq_right (hx j hj)),add_zero]
  have ht (k) (hk : k ∈ J) : p.avg (t k) ≤ 0 := by
    have hv := hf k hk _ (P.chain_nn I k A)
    have hq (a) : t k a*p.pm a =
        r k a*(if P.hit k a then p.pm a else 0)-(if P.hit k a then p.pm a else 0) := by
      by_cases h : P.hit k a <;> simp [t,h,sub_mul]
    rw [Law.avg]
    simp only [hq,sum_sub_distrib]
    exact sub_nonpos.mpr hv
  change p.avg (fun a => ∏ k ∈ J, if P.hit k a then r k a else 1) ≤ 1
  simp only [he,Law.add,p.const,Law.sum]
  exact add_le_of_nonpos_right (sum_nonpos ht)

end Campaign

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Campaign

variable {K : Type} (P : Campaign K Ω T)

theorem master (p : κ → Law Ω) (J : Finset K)
    (hf : ∀ i, ∀ k ∈ J, P.Fair (p i) k) (I : Finset κ) :
    (Law.pi p).avg (fun A => ∏ k ∈ J, Real.exp (P.index I k A)) ≤ 1 := by
  induction I using Finset.induction_on with
  | empty =>
    have he (k : K) (A : κ → Ω) : P.index ∅ k A = 0 := by
      norm_num [index,chain,assembly,lengthF,innerF,show (10:ℝ)^6 = 1000^2 by norm_num]
    simp only [he,Real.exp_zero,prod_const_one,Law.const,le_refl]
  | @insert i I hi ih =>
    rw [Law.pi_update _ i]
    apply le_trans _ ih
    apply Law.mono
    intro A
    simp only [P.step _ _ hi,prod_mul_distrib,Law.smul]
    exact mul_le_of_le_one_right (prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (P.paid _ J (hf i) I A)

theorem control (p : κ → Law Ω) (J : Finset K)
    (hf : ∀ i, ∀ k ∈ J, P.Fair (p i) k) :
    Law.tally p (fun A => Real.exp (excesses J 8 (fun k => P.index univ k A) -
      J.card*Real.exp (-8))) ≤ 1 := by
  exact sum_exp_sign J 8 (P.index univ) (Law.pi p).pm (Law.pi p).nn
    (fun I hi => P.master p I (fun i k hk => hf i _ (hi hk)) univ)

end Campaign

end

end BH

end

/-!
## Empirical occupation profiles of the edge reservoirs
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

namespace Plot

variable (T : Plot L h) (F : Frame L n h g)

abbrev BeamSpace (L n : ℕ) := Bool × MomentPair n × Site L

def beam (p : Slot L) (z : BeamSpace L n) : ℝ :=
  Real.sqrt (10^7*g*(F.inner.δ/2)) *
    T.ray F (if z.1 then p.1 else p.2) z.2.1 z.2.2

theorem beam_nn (p : Slot L) (z : BeamSpace L n) : 0 ≤ T.beam F p z :=
  mul_nonneg (Real.sqrt_nonneg _) (T.ray_nn _ _ _ _)

theorem beam_dot (p q : Slot L) :
    innerF (T.beam F p) (T.beam F q) = T.affinity F p q := by
  have hp : 0 ≤ 10^7*g*(F.inner.δ/2) := by
    have := F.coupl;have := F.inner.step_pos;positivity
  have he (b : Bool) (i : MomentPair n) (w : Site L) :
      T.beam F p (b,i,w) * T.beam F q (b,i,w) =
      10^7*g*(F.inner.δ/2)*(T.ray F (if b then p.1 else p.2) i w *
        T.ray F (if b then q.1 else q.2) i w) := by
    rw [beam,beam,mul_mul_mul_comm,← sq,Real.sq_sqrt hp]
  simp only [innerF,Fintype.sum_prod_type,he,Fintype.sum_bool,ite_true,ite_false,
    Bool.false_eq_true,affinity,likeness,overlap,mul_add,mul_sum,mul_assoc]

theorem beam_max (s : Scale L N g h) {p : Slot L} (hp : T.eligible p.1 p.2) :
    innerF (T.beam F p) (T.beam F p) ≤ 1 := by
  rw [beam_dot,affinity]
  linarith only [s.small,T.like_max F hp hp]

end Plot

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def enrolled (k : ι) (y : Site L) (a : Report L n ι) :=
  if D.tag (D.stub F a) = some k then D.launch F y a else 0

theorem launch_tag {y : Site L} {a : Report L n ι} (hh : 0 < D.launch F y a) :
    D.tag (D.stub F a) = a.2 := by
  have hp : 0 < (D.core F).w a := by rw [D.launch_at] at hh; split at hh <;> linarith
  rw [D.stub_eq] at hp
  exact (D.source_active F (pos_of_mul_pos_right hp (D.stubMass_nn F _))).2

theorem enrolled_eq (k : ι) (y : Site L) (a : Report L n ι) :
    D.enrolled F k y a = if a.2 = some k then D.launch F y a else 0 := by
  rcases (D.launch_nn F y a).eq_or_lt with hq|hq
  · simp [enrolled,← hq]
  rw [enrolled,D.launch_tag F hq]

theorem enrolled_info {k : ι} {y : Site L} {a : Report L n ι}
    (ha : 0 < D.enrolled F k y a) :
    y ∈ (D.target k).area ∧ (D.target k).eligible (F.readout a).1 (F.readout a).2 := by
  have he := ha
  rw [enrolled] at he
  split at he
  next hx =>
    have ht := (D.launch_tag F he).symm.trans hx
    have hu : (D.target k).eligible (F.readout a).1 (F.readout a).2 := by
      by_contra hn
      simp [stub,ht,hn,tag] at hx
    refine ⟨?_,hu⟩
    rw [← D.launch_out F he]
    by_contra hm
    have hv := ((D.target k).tint_le F a.1.1 a.1.2).2
    unfold Frame.spot at hm
    rw [ite_eq_right hm] at hv
    rw [launch,ht] at he
    exact (not_lt_of_ge hv) (pos_of_mul_pos_right he (F.from_nn _ _))
  exact (lt_irrefl _ he).elim

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

theorem enrolled_mass {k : ι} {y : Site L} (hy : y ∈ (D.target k).area)
    (f : Slot L → ℝ) :
    ∑ a, D.enrolled F k y a * f (F.readout a) =
    ∑ u, ∑ v, (D.target k).seed u v * f (u,v) := by
  let T := D.target k
  have h₀ (a b : Film L n) :
      D.launch F y ((a,b),some k) = ∑ u, ∑ v,
        T.seed u v * F.inner.fly u y a * F.inner.fly v y b :=
    T.tint_spot F hy a b
  simp only [D.enrolled_eq,Fintype.sum_prod_type,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,
    h₀,Finset.sum_mul]
  simp_rw [sum_comm (s := (univ : Finset (Film L n))) (t := (univ : Finset (Site L)))]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rcases (T.seed_nn u v).eq_or_lt with hv|hv
  · change _ = T.seed u v * _
    simp [← hv]
  have h₁ := T.seed_eligible hv
  have h₂ := F.inner.fly_total (F.inner_fit h₁.1 (T.inside y hy)).1
  have h₃ := F.inner.fly_total (F.inner_fit h₁.2 (T.inside y hy)).1
  have he (a b : Film L n) :
      T.seed u v * F.inner.fly u y a * F.inner.fly v y b *
        f (F.readout ((a,b),some k)) =
      T.seed u v * F.inner.fly u y a * F.inner.fly v y b * f (u,v) := by
    rcases (F.inner.fly_nn u y a).eq_or_lt with ha|ha
    · simp [← ha]
    rcases (F.inner.fly_nn v y b).eq_or_lt with hb|hb
    · simp [← hb]
    rw [Frame.readout,(F.inner.fly_stays ha).1,(F.inner.fly_stays hb).1]
  simp only [he,← sum_mul,← mul_sum,h₂,h₃,mul_one]
  rfl

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def freeReport (y : Site L) : Law (Report L n ι) where
  pm := D.launch F y
  nn := D.launch_nn F y
  mass := D.launch_sum F y

def contest {K : Type} (w : K → ι) (hw : Function.Injective w) :
    Campaign K (Report L n ι) (Plot.BeamSpace L n) where
  hit k a := D.tag (D.stub F a) = some (w k)
  solo _ _ _ h₀ h₁ := hw (Option.some.inj (h₀.symm.trans h₁))
  vec k a := (D.target (w k)).beam F (F.readout a)
  nn _ _ _ := Plot.beam_nn _ _ _ _

theorem contest_fair (s : Scale L N g h) {K : Type} (w : K → ι)
    (hw : Function.Injective w) {k : K} (ht : (D.target (w k)).Large) (y : Site L) :
    (D.contest F w hw).Fair (D.freeReport F y) k := by
  intro v hv
  let T := D.target (w k)
  have hn (a) : 0 ≤ D.enrolled F (w k) y a := ite_nonneg (D.launch_nn F _ _) le_rfl
  have heq (a : Report L n ι) : (if (D.contest F w hw).hit k a then (D.freeReport F y).pm a else 0) = D.enrolled F (w k) y a := by
    unfold enrolled
    split <;> split <;> first | rfl | contradiction
  simp only [heq]
  refine average_payout (x := fun a => T.beam F (F.readout a)) hn ?_ ?_ v hv
  · intro a ha
    obtain ⟨hy,he⟩ := D.enrolled_info F ha
    have hz := D.enrolled_mass F hy (fun _ => 1)
    simp only [mul_one,Plot.seed_total] at hz
    rw [hz]
    simp only [Plot.beam_dot]
    rw [D.enrolled_mass F hy (fun p => T.affinity F p (F.readout a))]
    exact T.seed_affinity F s ht he
  exact fun _ ha => T.beam_max F s (D.enrolled_info F ha).2

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def crowd (K : D.ListAt n N) (k : ι) := univ.filter fun i => D.marked K i k

def totalBeam (K : D.ListAt n N) (k : ι) :=
  ∑ i ∈ D.crowd K k, (D.target k).beam F (D.entry F (K i))

def rating (K : D.ListAt n N) (k : ι) :=
  (lengthF (D.totalBeam F K k) - 1000 - 205/10000*(D.crowd K k).card)/5

theorem index_eq {X : Type} (w : X → ι) (hw : Function.Injective w) (k : X)
    (A : Family (Report L n ι) N) :
    (D.contest F w hw).index univ k A = D.rating F (D.stubs F A) (w k) := by
  have ht : (D.contest F w hw).assembly univ k A = D.crowd (D.stubs F A) (w k) := by
    ext;rw [Campaign.assembly,crowd,mem_filter,mem_filter];rfl
  simp only [Campaign.index,Campaign.chain,ht]
  simp only [rating,totalBeam,contest,stubs,
    Function.comp_apply,entry_stub]

theorem rating_bound (s : Scale L N g h) {X : Type} [Fintype X] (w : X → ι)
    (hw : Function.Injective w) (ht : ∀ k, (D.target (w k)).Large) (Y : Labels L N) :
    (∑ A, Real.exp (excesses univ 8 (fun k => D.rating F (D.stubs F A) (w k)) -
      Fintype.card X*Real.exp (-8))*D.reference F Y A) ≤ 1 := by
  have he := (D.contest F w hw).control (fun i => D.freeReport F (Y i)) univ
    (fun i k _ => D.contest_fair F s w hw (ht k) _)
  rw [← Law.tally_sum _ _ (inferInstance : Fintype (Family (Report L n ι) N))] at he
  simp only [D.index_eq F w hw,card_univ] at he
  exact he

end Board

end

end BH

end

/-!
## Adaptive choice of pools with a bound on the spatial mean of the surcharge
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def risk (m : ℝ) (K : D.ListAt n N) (k : ι) :=
  if ((D.crowd K k).card:ℝ) < m/150 then 1
  else min 1 (9000 * max (D.rating F K k - 8) 0 / m)

theorem risk_range {m : ℝ} (hm : 0 < m) (K : D.ListAt n N) (k : ι) :
    0 ≤ D.risk F m K k ∧ D.risk F m K k ≤ 1 := by
  unfold risk
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨le_min zero_le_one (div_nonneg
    (mul_nonneg (by norm_num) (le_max_right _ _)) hm.le),min_le_left _ _⟩

def selfBill (K : D.ListAt n N) (k : ι) (I : Finset (Fin N)) :=
  ∑ i ∈ I, ∑ j ∈ I, (D.target k).likeness F (D.entry F (K i)) (D.entry F (K j))

theorem total_eq (K : D.ListAt n N) (k : ι) :
    lengthF (D.totalBeam F K k) ^ 2 =
      10^6 + 10^7*D.selfBill F K k (D.crowd K k) := by
  simp only [lengthF_sq,totalBeam,innerF_total,Plot.beam_dot,Plot.affinity,selfBill,
    ← mul_sum]

def backup (k : ι) : Pool (D.Coupon n) where
  ready c := D.tag c = some k
  score a b := (D.target k).likeness F (D.entry F a) (D.entry F b)
  nonneg _ _ := (D.target k).like_nn F _ _
  bound := 283/10^8

def depleted (K : D.ListAt n N) (k : ι) :=
  ((D.backup F k).rank K:ℝ) ≤ floorRate (healingCount L N h)

def team (m : ℝ) (K : D.ListAt n N) (k : ι) :=
  if D.risk F m K k < 1 then D.crowd K k else (D.backup F k).pick K

end Board

end

section

variable {n : ℕ} {h g : ℝ}

def pairCap (r : ℝ) := min (142/10^11) (45/10^12 + 142/10^11*r)

def shareCap (r : ℝ) := min (1/2000) (1/(36*10^6) + r/2000)

theorem pairCap_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ pairCap r := by
  unfold pairCap; positivity

theorem shareCap_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ shareCap r := by
  unfold shareCap; positivity

theorem normal_team {m j x b r : ℝ} (hm : 54*10^8 ≤ m) (hj : m/150 ≤ j)
    (hx : 0 ≤ x) (he : x^2 = 10^6 + 10^7*b)
    (hr : r = 9000 * max ((x-1000-205/10000*j)/5 - 8) 0 / m)
    (hr' : r < 1) :
    b ≤ pairCap r * j * j ∧ 1 ≤ shareCap r * j := by
  have hp : 0 < m := by linarith only [hm]
  have ht : 36*10^6 ≤ j := by linarith only [hm,hj]
  have hj' : 0 < j := by linarith only [ht]
  have hn : 0 ≤ r := hr.symm ▸ div_nonneg
    (mul_nonneg (by norm_num) (le_max_right _ _)) hp.le
  have hu : x ≤ (206/10000 + r/12) * j := by
    rw [eq_div_iff hp.ne'] at hr
    linarith only [hr,ht,le_max_left ((x-1000-205/10000*j)/5 - 8) 0,
      mul_le_mul_of_nonneg_left hj hn]
  have hv : (206/10000 + r/12)^2 ≤ 10^7*pairCap r := by
    rw [pairCap,mul_min_of_nonneg _ _ (by norm_num)]
    have := mul_le_mul_of_nonneg_right hr'.le hn
    apply le_min <;> nlinarith only [this,hn,hr']
  constructor
  · linarith only [pow_le_pow_left₀ hx hu 2,
      mul_le_mul_of_nonneg_right hv (sq_nonneg j),he]
  rw [shareCap,min_mul_of_nonneg _ _ hj'.le]
  exact le_min (by linarith only [ht]) (by linarith only [ht,mul_nonneg hn hj'.le])

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

theorem team_sub (m : ℝ) (K : D.ListAt n N) (k : ι) :
    D.team F m K k ⊆ D.crowd K k := by
  unfold team
  split
  · exact Subset.refl _
  exact fun i hi => mem_filter.mpr ⟨mem_univ i,((D.backup F k).pick_valid K).1 i hi⟩

theorem backup_size (s : Scale L N g h) {K : D.ListAt n N} {k : ι}
    (he : ¬D.depleted F K k) : 2000 ≤ ((D.backup F k).pick K).card := by
  have hv : 2000 ≤ floorRate (healingCount L N h) := by
    unfold floorRate; linarith only [s.bulk_floor]
  exact_mod_cast hv.trans (le_of_not_ge he)

theorem team_rate (s : Scale L N g h) {m : ℝ} (hm : 54*10^8 ≤ m)
    {K : D.ListAt n N} {k : ι} (he : ¬D.depleted F K k) :
    let J := D.team F m K k
    let r := D.risk F m K k
    D.selfBill F K k J ≤ pairCap r * J.card * J.card ∧ 1 ≤ shareCap r * J.card := by
  dsimp only [team]
  split
  next hr =>
    have hy := hr
    unfold risk at hr
    split at hr
    · exact (lt_irrefl _ hr).elim
    next hj =>
      have hx := min_lt_iff.mp hr |>.resolve_left (lt_irrefl _)
      exact normal_team hm (le_of_not_gt hj) (lengthF_pos _).le (D.total_eq F K k)
        (by rw [risk,ite_eq_right hj,min_eq_right hx.le];rfl) hy
  next hr =>
    have hx := le_antisymm (D.risk_range F (by linarith only [hm]) K k).2 (le_of_not_gt hr)
    let J := (D.backup F k).pick K
    have hj : 2000 ≤ (J.card:ℝ) := by exact_mod_cast D.backup_size F s he
    have hu : D.selfBill F K k J ≤ 283/10^8 * J.card :=
      ((D.backup F k).pick_valid K).2 J (Subset.refl _)
    rw [hx,show pairCap 1 = 142/10^11 by norm_num [pairCap],
      show shareCap 1 = 1/2000 by norm_num [shareCap]]
    constructor
    · apply hu.trans
      have hq := Nat.cast_nonneg (α := ℝ) J.card
      change _ ≤ (142:ℝ)/10^11*J.card*J.card
      linarith only [hj,hq,mul_le_mul_of_nonneg_right hj hq]
    exact (show 1 ≤ 1/2000*(J.card:ℝ) by linarith only [hj])

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable {P : District L h K} {D : Board L h ι} {F : Frame L n h g} {β : ℝ} {w : K → ι}

def fromStub (D : Board L h ι) (F : Frame L n h g) (w : K → ι) (k : K) (a : Report L n ι) :=
  advertised (w k) (D.tag (D.stub F a))

theorem stub_tally (P : District L h K) (D : Board L h ι) (F : Frame L n h g)
    (w : K → ι) (k : K) (A : Family (Report L n ι) N) :
    P.tally F (fromStub D F w) k A ≤ (D.crowd (D.stubs F A) (w k)).card := by
  rw [Board.crowd,← sum_boole]
  refine sum_le_sum fun i _ => ?_
  rw [fromStub,advertised,Board.marked,Board.stubs,Function.comp_apply]
  split_ifs <;> norm_num

theorem stub_offer (P : District L h K) (F : Frame L n h g)
    (ht : ∀ k, (D.target (w k)).Large) (hw : P.extent w D) (y : Site L) :
    ∑ a, Real.exp (1/2*seedMass L h (11/1000)-1*fromStub D F w (P.which y) a) *
      D.launch F y a ≤ 1 := by
  have he := D.hit_pay F _ (hw y) price_1
  rw [(ht _).2] at he
  apply le_trans _ he
  apply sum_le_sum
  intro a _
  rcases (D.launch_nn F y a).eq_or_lt with ha|ha
  · simp [← ha]
  rw [fromStub,D.launch_tag F ha]

theorem high_risk {m p r j x : ℝ}
    (hm : 54*10^8 ≤ m) (hp : 22/1000 ≤ p) (hp' : p ≤ 25/1000) (hj : j ≤ x)
    (hx : x < m/150) : m ≤ 250*shortage (1/2) 1 m p r j := by
  have hu := shortage_lower (r := r) (b := 1) (z := j)
    (by linarith : 0 < m) (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : 0<p)
  have hv : 108/10000 ≤ 1/2*p - (1/2*p)^2/(996/1000) := by nlinarith
  linarith only [hu,hj,hm,hx,mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ m)]

end District

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable {P : District L h K} {D : Board L h ι} {F : Frame L n h g} {β : ℝ} {w : K → ι}

theorem risk_item (P : District L h K) (F : Frame L n h g) (s : Scale L N g h)
    (ht : ∀ k, (D.target (w k)).Large) (k : K) (A : Family (Report L n ι) N) :
    P.nominal N * D.risk F (P.nominal N) (D.stubs F A) (w k) ≤
      9000*max (D.rating F (D.stubs F A) (w k)-8) 0 +
      250 * shortage (1/2) 1 (P.nominal N) (seedMass L h (11/1000))
        (P.living k (F.inspect A)) (P.tally F (fromStub D F w) k A) := by
  have hp := (D.target (w k)).seed_range F
  rw [(ht _).2] at hp
  have hn := P.nominal_nn s
  unfold Board.risk
  split
  next hx =>
    rw [mul_one]
    exact (high_risk (P.nominal_floor s) (by linarith only [hp])
      (by linarith only [hp]) (P.stub_tally D F w k A) hx).trans
        (le_add_of_nonneg_left (mul_nonneg (by norm_num) (le_max_right _ _)))
  apply le_add_of_le_of_nonneg
  · rw [mul_comm,← le_div_iff₀ hn]
    exact min_le_right _ _
  unfold shortage deficit
  exact mul_nonneg (by norm_num) (add_nonneg (le_max_right _ _)
    (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hn.le)))

theorem InRange.risk_budget (a : P.InRange D F N β) (hw : P.extent w D)
    (hi : Function.Injective w) (ht : ∀ k, (D.target (w k)).Large) :
    ∑ A : Family (Report L n ι) N, (∑ k, P.nominal N * D.risk F (P.nominal N)
      (D.stubs F A) (w k)) * D.archive F β A ≤ 35/10^6*N*sectorZ L N g β := by
  have h₁ := a.pool_budget (fun k A => D.rating F (D.stubs F A) (w k))
    (D.rating_bound F a.scale w hi ht)
  have h₂ := a.pool_budget _ (P.tally_pay F D (fun k x => 1/2*seedMass L h (11/1000)-1*fromStub D F w k x) (P.stub_offer F ht hw))
  simp only [P.tally_pair,spill,excesses,miss] at h₁ h₂
  have hn (A : Family (Report L n ι) N) :
      0 ≤ 249/1000*(∑ k, underSquare (P.nominal N) (P.living k (F.inspect A)) / P.nominal N) :=
    mul_nonneg (by norm_num) (sum_nonneg (fun _ _ =>
      div_nonneg (sq_nonneg _) (P.nominal_nn a.scale).le))
  have hv := sum_nonneg (s := univ) (fun A _ => mul_nonneg (hn A) (a.nn A))
  apply (sum_le_sum (s := univ) (fun A _ => mul_le_mul_of_nonneg_right (sum_le_sum
    (s := univ) (fun k _ => P.risk_item F a.scale ht k A)) (a.nn A))).trans
  simp only [shortage,deficit,← mul_sum (a := (249/1000:ℝ)),sum_add_distrib,add_mul,
    mul_assoc,← mul_sum] at h₁ h₂ hv ⊢
  linarith only [h₁,h₂,hv,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sector_pos L N g β).le]

end District

end

end BH

end

/-!
## Transfer of simultaneous shortage and exposure estimates to the inner law
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

abbrev Band (L n : ℕ) (ι : Type) := (Film L n × Report L n ι) × Film L n

def strip (a : Ticket L n ι) : Report L n ι := ((a.1.1.2,a.1.2.2),a.2)

def tuck : Ticket L n ι ≃ Band L n ι where
  toFun a := ((a.1.1.1,strip a),a.1.2.1)
  invFun z := (((z.1.1,z.1.2.1.1),(z.2,z.1.2.1.2)),z.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def band := (F.wing.seg.link (D.core F)).link F.wing.seg.reverse

theorem band_weight (a : Ticket L n ι) :
    (D.band F).w (tuck a) = (D.layer F).w a := by
  let W := F.wing.seg
  let R := F.inner.seg
  let x := a.1.1.1
  let z := a.1.2.1
  let u := a.1.1.2
  let v := a.1.2.2
  let r := (D.color F).law a.1 a.2
  change (if R.src v = W.dst z then
    (if W.dst x = R.src u then W.w x *
      ((if R.dst u = R.dst v then R.w u * R.w v else 0) * r) else 0)*W.w z
    else 0) = (if R.dst u = R.dst v then
      (if W.dst x = R.src u then W.w x * R.w u else 0) *
      (if W.dst z = R.src v then W.w z * R.w v else 0) else 0)*r
  simp only [eq_comm (a := R.src v) (b := W.dst z)]
  split_ifs <;> ring

theorem band_cost (a b : Ticket L n ι) :
    (D.band F).cost (tuck a) (tuck b) = (D.layer F).cost a b := by
  simp only [band,core,layer,Frame.scene,Frame.side,Segment.dye,Segment.fork,
    Segment.reverse,Segment.link,tuck,Equiv.coe_fn_mk,strip]
  ring

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

theorem band_mass (M : Op L N) (A : Family (Ticket L n ι) N) :
    (D.band F).massAt M (tuck ∘ A) = (D.layer F).massAt M A := by
  simp only [Segment.massAt,Segment.value,Function.comp_apply,D.band_weight,pairSum,
    D.band_cost]
  rfl

theorem strip_trace (β : ℝ) (f : Family (Report L n ι) N → ℝ) :
    (∑ A, f (strip ∘ A) * D.law F N β A) =
      (F.wing.seg.reverse.matrix N * closure (cutaway L N g h β) *
        F.wing.seg.matrix N * (D.core F).measure N f).trace := by
  let M := cutaway L N g h β
  let v := fun A : Family (Film L n × Report L n ι) N => f (Prod.snd ∘ A)
  have he : ∑ A, f (strip ∘ A) * D.law F N β A =
      (D.band F).closed M (fun A => v (Prod.fst ∘ A)) := by
    rw [Segment.closed,← Equiv.sum_comp ((Equiv.refl (Fin N)).arrowCongr tuck)]
    refine sum_congr rfl fun A _ => ?_
    change f (strip ∘ A) * (D.layer F).massAt M A =
      f (strip ∘ A) * (D.band F).massAt M (tuck ∘ A)
    rw [D.band_mass]
  rw [he,Segment.closed_trace,← closure_trace,band,Segment.measure_first]
  unfold v
  rw [Segment.measure_second,← Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rfl

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def Transfer (N : ℕ) (β : ℝ) :=
  ∀ f : Family (Report L n ι) N → ℝ, (∀ A, 0 ≤ f A) →
    (∑ A, f A * D.archive F β A) ≤ 2 * ∑ A, f (strip ∘ A) * D.law F N β A

theorem transfer_at {β : ℝ} (ht : ∀ i j,
    closure (bare L N g (β-(innerTick h+innerTick h))) i j ≤
      2*(F.wing.seg.reverse.matrix N * closure (cutaway L N g h β) *
        F.wing.seg.matrix N) i j) : D.Transfer F N β := by
  intro f hf
  rw [D.strip_trace]
  change (D.core F).closed (bare L N g (β-(innerTick h+innerTick h))) f ≤ _
  rw [Segment.closed_trace,← closure_trace]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right (ht i j)
  rw [Segment.measure_apply]
  exact sum_nonneg fun A _ => mul_nonneg (hf A) ((D.core F).fixed_nn _ _ _)

theorem transfer_limit (s : Scale L N g h) {β : ℝ} (hb : 2^18*h^2 ≤ β) :
    ∀ᶠ n in atTop, ∀ F : Frame L n h g, D.Transfer F N β := by
  have hp : 0 < wingTick h := by
    unfold wingTick; have := s.pos;positivity
  have hw := film_limit L s.coupling.le hp
  have hl := ((hw.reverse N).mul
    (MatLimit.const (closure (bare L N g (slabGap β h))))).mul (hw N)
  rw [paths_closure,closure_paths,show wingTick h+slabGap β h+wingTick h =
    β-(innerTick h+innerTick h) by unfold slabGap;linarith only [side_length h]] at hl
  have ht : 0 < β-(innerTick h+innerTick h) := by
    unfold innerTick;linarith only [hb,pow_pos s.pos 2]
  have hu := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    ((hl i j).const_mul 2).eventually (eventually_ge_nhds
      (show closure (bare L N g (β-(innerTick h+innerTick h))) i j < 2*_
        by linarith only [closure_pos (L := L) (N := N) g ht i j]))
  filter_upwards [hu] with n hn F'
  exact D.transfer_at F' hn

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

theorem strip_scarce {A : Family (Ticket L n ι) N} {k : ι}
    (ht : D.depleted F (D.stubs F (strip ∘ A)) k) :
    D.scarce F (D.balanced F) k A := by
  apply le_trans _ ht
  apply Nat.cast_le.mpr
  apply Pool.rank_le
  have he := (D.pool F (D.balanced F) k).pick_valid A
  constructor
  · intro i hi
    obtain ⟨ht,hu⟩ := he.1 _ hi
    change D.tag (D.stub F (strip (A i))) = some k
    change (strip (A i)).2 = some k at ht
    change (D.target k).eligible (F.readout (strip (A i))).1 (F.readout (strip (A i))).2 at hu
    rw [stub,ht]
    simp only [hu,dite_true,tag]
  intro J hj
  simp only [Pool.charge,backup,stubs,Function.comp_apply,D.entry_stub]
  exact he.2 _ hj

structure Margins (N : ℕ) (β : ℝ) : Prop where
  scale : Scale L N g h
  cold : 2^18*h^2 ≤ β
  round : D.Round
  samples : D.Samples F N β
  trace : D.Transfer F N β

theorem margin_limit (s : Scale L N g h) (hr : D.Round) {β : ℝ}
    (hb : 2^18*h^2 ≤ β) (hl : 512*h ≤ L+3) :
    ∀ᶠ n in atTop, ∀ R : Frame L n h g, D.Margins R N β := by
  filter_upwards [D.transfer_limit s hb,D.samples_limit s hl hb] with n ht hs F'
  exact ⟨s,hb,hr,hs F',ht F'⟩

theorem Transfer.chance {β : ℝ} (h : D.Transfer F N β)
    (e : Family (Report L n ι) N → Prop) :
    BH.chance (D.archive F β) e ≤ 2*BH.chance (D.law F N β) (fun A => e (strip ∘ A)) := by
  have he := h (fun A => if e A then 1 else 0) (fun _ => by split <;> simp)
  simpa only [BH.chance,ite_mul,one_mul,zero_mul] using he

theorem Margins.depleted_all {β : ℝ} {I : Finset ι} (a : D.Margins F N β)
    (hs : Separated I D.addr (safetySize h)) (hi : I.Nonempty) :
    chance (D.archive F β) (fun A : Family (Report L n ι) N =>
      ∀ k ∈ I, D.depleted F (D.stubs F A) k) ≤
      8*sectorZ L N g β * Real.exp (-294*I.card) := by
  let E := fun A : Family (Report L n ι) N => ∀ k ∈ I, D.depleted F (D.stubs F A) k
  apply (Transfer.chance D F a.trace E).trans
  have ht := chance_mono (D.law_nn F (N := N) a.cold)
    (E := fun A => E (strip ∘ A)) (F := fun A => ∀ k ∈ I, D.scarce F (D.balanced F) k A)
    (fun _ h k hk => D.strip_scarce F (h k hk))
  apply le_trans (mul_le_mul_of_nonneg_left
    (ht.trans (Samples.balanced_shortage D F a.samples a.scale a.cold a.round hs hi)) (by norm_num))
  exact le_of_eq (by ring)

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def halfFilms (b : Bool) (A : Family (Report L n ι) N) :=
  fun j => chooseLeg b (A j).1

theorem Margins.tax_all {β : ℝ} {I : Finset ι} (a : D.Margins F N β)
    (hs : Separated I D.addr (safetySize h)) (hi : I.Nonempty) (b : Bool) :
    (∑ A : Family (Report L n ι) N, (∏ k ∈ I,
      F.inner.tax (D.addr k) (halfFilms b A)) * D.archive F β A) ≤
      8*sectorZ L N g β * Real.exp (-3800*I.card) := by
  have he := a.trace (fun A => ∏ k ∈ I, F.inner.tax (D.addr k) (halfFilms b A))
    (fun A => prod_nonneg fun _ _ => F.inner.tax_nn _ _)
  have hv := D.law_read F a.samples.1 b true
  have ht : (∑ A : Family (Ticket L n ι) N, (∏ k ∈ I,
      F.inner.tax (D.addr k) (halfFilms b (strip ∘ A))) * D.law F N β A) ≤
        4*sectorZ L N g β*Real.exp (-3800*I.card) := by
    cases b
    · exact F.tax_bound a.scale _ _ a.cold hs hi (D.law_nn F a.cold)
        (mul_nonneg (by norm_num) (sector_pos _ _ _ _).le) hv
    exact F.tax_bound a.scale _ _ a.cold hs hi (D.law_nn F a.cold)
        (mul_nonneg (by norm_num) (sector_pos _ _ _ _).le) hv
  exact he.trans ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring))

end Board

end

end BH

end

/-!
## Sampling one marked particle from each traversed edge
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

theorem claim_cost (s : Scale L N g h) {K : D.ListAt n N}
    {U I J C : Finset (Fin N)} {k : Fin N → ι} {b i j : Fin N}
    {r v : Fin N → Site L → ℝ}
    (ht : Trio U I J C) (hk : ∀ i ∈ U, D.marked K i (k i))
    (hu : ∀ i ∈ U, (D.degree U k i).card ≤ 1240)
    {B : Fin N → Prop} (hc : ∀ i ∈ C, B i)
    (hn : ∀ i ∈ I, ∀ j ∈ J, D.Touch (k i) (k j) → B i ∧ B j)
    (ha : Permit (D.exhibit F K).law (I ∪ C) b i r)
    (ha' : Permit (D.exhibit F K).law (J ∪ C) b j v)
    (hb : b ∈ C) (f : Site L → ℝ) (hf : ∀ x, 0 ≤ f x) :
    D.ledger F K (fun A => f (F.inspect A b) * D.claim F K (I ∪ C) r b i A * D.claim F K (J ∪ C) v b j A) ≤
    D.ledger F K (fun A => (D.exhibit F K).adjustment (D.chamber F K) b A f *
      Port.invoiceCost (∑ l ∈ U, if B l then D.outlay F (k l) A else 0)
        ((D.chamber F K).bill I J (D.exhibit F K).prior) (C.erase b).card) := by
  have hh : instDecidableEqFin N = (fun a b => propDecidable (a = b)) := Subsingleton.elim _ _
  rw [hh] at ha ha' ⊢
  have hv := Port.receipt_two ha ha' f hf hb (D.chamber_ceiling F s hk hu)
    (fun A => ∑ l ∈ U, if B l then D.outlay F (k l) A else 0)
    (fun A => ⟨B,D.chamber_charged F s ht hk hc hn A⟩)
  unfold ledger Law.tally claim
  have hx : (D.exhibit F K).scan = F.inspect := rfl
  simp only [hx] at hv
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hv

end Board

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

def Law.meanVec (p : Law Ω) (v : Ω → T → ℝ) : T → ℝ := bary p.pm v

theorem Law.dot_mean (p q : Law Ω) (v w : Ω → T → ℝ) :
    p.avg (fun i => q.avg (fun j => innerF (v i) (w j))) =
      innerF (p.meanVec v) (q.meanVec w) := by
  unfold meanVec
  rw [innerF_weight]
  unfold avg
  apply sum_congr rfl
  intro i _
  rw [innerF_flip,innerF_weight,mul_comm _ (p.pm i)]
  exact congrArg _ (sum_congr rfl fun j _ => by rw [innerF_flip,mul_comm])

theorem Law.twice_mean (p q : Law Ω) (v w : Ω → T → ℝ) :
    2*p.avg (fun i => q.avg (fun j => innerF (v i) (w j))) ≤
    p.avg (fun i => p.avg (fun j => innerF (v i) (v j))) +
    q.avg (fun i => q.avg (fun j => innerF (w i) (w j))) := by
  rw [dot_mean,dot_mean,dot_mean]
  simp only [innerF,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun z _ => by linarith only [sq_nonneg (p.meanVec v z - q.meanVec w z)]

end

section

variable {n : ℕ} {h g : ℝ}

namespace Plot

variable (T U : Plot L h) (F : Frame L n h g)

theorem cross_dot (p q : Slot L) :
    innerF (T.beam F p) (U.beam F q) = 10^7*T.cross U F p q := by
  have hp : 0 ≤ 10^7*g*(F.inner.δ/2) := by
    have := F.coupl;have := F.inner.step_pos;positivity
  have he (b : Bool) (i : MomentPair n) (w : Site L) :
      T.beam F p (b,i,w) * U.beam F q (b,i,w) =
      10^7*g*(F.inner.δ/2)*(T.ray F (if b then p.1 else p.2) i w *
        U.ray F (if b then q.1 else q.2) i w) := by
    rw [beam,beam,mul_mul_mul_comm,← sq,Real.sq_sqrt hp]
  simp only [innerF,Fintype.sum_prod_type,he,Fintype.sum_bool,ite_true,ite_false,
    Bool.false_eq_true,cross,collision,mul_add,mul_sum,mul_assoc]

end Plot

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def draw (m : ℝ) (K : D.ListAt n N) (b : Fin N) (k : ι) :=
  if he : (D.team F m K k).Nonempty then Law.flat _ he else Law.unit b

def pairPrice (K : D.ListAt n N) (i j : Fin N) :=
  ((D.exhibit F K).prior i).avg fun a =>
    ((D.exhibit F K).prior j).avg ((D.chamber F K).v i j a)

theorem pairPrice_nn (K : D.ListAt n N) (i j : Fin N) :
    0 ≤ D.pairPrice F K i j := Law.nonneg _ fun _ =>
  Law.nonneg _ fun _ => (D.chamber F K).nn _ _ _ _

theorem pairPrice_symm (K : D.ListAt n N) (i j : Fin N) :
    D.pairPrice F K i j = D.pairPrice F K j i := by
  unfold pairPrice
  rw [Law.swap]
  exact congrArg _ (funext fun a => congrArg _ (funext fun y =>
    (D.chamber F K).flip i j y a))

variable {K : D.ListAt n N} {m : ℝ} {k l : ι} {i j : Fin N}

theorem pairPrice_far (hi : D.marked K i k) (hj : D.marked K j l) (ht : ¬D.Touch k l) :
    D.pairPrice F K i j = 0 := by
  have hh (a) : (D.chamber F K).v i j a = fun _ => 0 := funext (D.chamber_far F hi hj ht a)
  simp only [pairPrice,hh,Law.const]

theorem pairPrice_max (hi : D.marked K i k) (j : Fin N) : D.pairPrice F K i j ≤ 54/10*g := by
  have hc (a) : (D.chamber F K).flow (D.exhibit F K).prior i j a ≤ 54/10*g := by
    rw [Gas.flow,Port.prior,Law.mix_avg]
    apply le_trans _ (Law.const ((D.exhibit F K).law i) _).le
    exact Law.mono _ (fun x => D.flow_cap F K hi (fun _ => x) j a)
  unfold pairPrice
  rw [Law.swap]
  exact (Law.mono _ hc).trans_eq (Law.const _ _)

theorem draw_eq (s : Scale L N g h) (hm : 54*10^8 ≤ m)
    (he : ¬D.depleted F K k) (b : Fin N) :
    ∃ hJ, D.draw F m K b k = Law.flat (D.team F m K k) hJ := by
  have ha := (D.team_rate F s hm he).2
  have hz : (D.team F m K k).Nonempty := by
    by_contra hh
    simp only [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero,mul_zero] at ha
    norm_num at ha
  exact ⟨hz,dite_eq_left hz⟩

theorem draw_mark (s : Scale L N g h) (hm : 54*10^8 ≤ m)
    (he : ¬D.depleted F K k) {b : Fin N} (hi : 0 < (D.draw F m K b k).pm i) :
    D.marked K i k := by
  obtain ⟨hJ,hj⟩ := D.draw_eq F s hm he b
  rw [hj,Law.flat_active] at hi
  exact (mem_filter.mp (D.team_sub F m K k hi)).2

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

variable {K : D.ListAt n N} {m : ℝ} {k l : ι}

theorem draw_single (s : Scale L N g h) (hm : 54*10^8 ≤ m) (he : ¬D.depleted F K k)
    (b i : Fin N) :
    (D.draw F m K b k).pm i ≤ shareCap (D.risk F m K k) := by
  obtain ⟨hJ,hj⟩ := D.draw_eq F s hm he b
  rw [hj,Law.flat]
  dsimp only
  split
  · exact (inv_le_iff_one_le_mul₀ (by exact_mod_cast hJ.card_pos)).mpr
      (D.team_rate F s hm he).2
  exact shareCap_nn (D.risk_range F (by linarith) K k).1

def vector (K : D.ListAt n N) (k : ι) (i : Fin N) :=
  (D.target k).beam F (D.entry F (K i))

theorem draw_vector (s : Scale L N g h) (hm : 54*10^8 ≤ m) (he : ¬D.depleted F K k)
    (b : Fin N) :
    let p := D.draw F m K b k
    let v := D.vector F K k
    p.avg (fun i => p.avg (fun j => innerF (v i) (v j))) ≤
      10^7 * pairCap (D.risk F m K k) := by
  obtain ⟨hJ,hj⟩ := D.draw_eq F s hm he b
  have h₀ : 0 < ((D.team F m K k).card:ℝ) := by exact_mod_cast hJ.card_pos
  simp only [hj,Law.flat_avg,vector,Plot.beam_dot,Plot.affinity,← sum_div,← mul_sum]
  rw [div_le_iff₀ h₀,div_le_iff₀ h₀,mul_assoc,mul_assoc,← mul_assoc (pairCap _)]
  exact mul_le_mul_of_nonneg_left (D.team_rate F s hm he).1 (by norm_num)

theorem draw_price (s : Scale L N g h) (hm : 54*10^8 ≤ m) (he : ¬D.depleted F K k)
    (he' : ¬D.depleted F K l) (b : Fin N) :
    (D.draw F m K b k).avg (fun i => (D.draw F m K b l).avg (D.pairPrice F K i)) ≤
    (pairCap (D.risk F m K k)+pairCap (D.risk F m K l))/2 := by
  have ht := (Law.twice_mean (D.draw F m K b k) (D.draw F m K b l) (D.vector F K k)
    (D.vector F K l)).trans
      (add_le_add (D.draw_vector F s hm he b) (D.draw_vector F s hm he' b))
  simp only [vector,Plot.cross_dot,Law.smul] at ht
  apply le_trans _ (show (D.draw F m K b k).avg (fun i => (D.draw F m K b l).avg
    (fun j => (D.target k).cross (D.target l) F (D.entry F (K i)) (D.entry F (K j)))) ≤ _
      from by linarith only [ht])
  exact Law.on_support _ fun _ hi => Law.on_support _ fun _ hj =>
    D.chamber_cross F _ (D.draw_mark F s hm he hi) (D.draw_mark F s hm he' hj)

end Board

end

end BH

end

/-!
## Integrating shared label coincidences and weak repulsion on two edge sets
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

theorem Law.slight (p : Law Ω) (b v : Ω → ℝ)
    (hb : ∀ x, 1 ≤ b x) (hv : ∀ x, 0 < p.pm x → 0 ≤ v x ∧ v x ≤ 1/10000)
    {r : ℝ} (hr : 0 ≤ r) (hm : p.avg b ≤ 1+198/100*r)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 20) :
    p.avg (fun x => b x * Real.exp (t*v x)) ≤ Real.exp (2*r+(t+1/10)*p.avg v) := by
  have hh : p.avg (fun x => b x * Real.exp (t*v x)) ≤
      p.avg (fun x => 1 + (1003/1000*(b x - 1)+(t+1/10)*v x)) := by
    apply p.on_support
    intro x hx
    obtain ⟨h₁,h₂⟩ := hv x hx
    have ha : t*v x ≤ 2/1000 := by nlinarith only [ht',h₁,h₂]
    have he : Real.exp (t*v x) ≤ 1+1003/1000*(t*v x) := by
      apply (Real.exp_bound_div_one_sub_of_interval (mul_nonneg ht h₁)
        (by linarith only [ha])).trans
      rw [div_le_iff₀ (by linarith only [ha])]
      nlinarith only [mul_nonneg (mul_nonneg ht h₁) (sub_nonneg.mpr ha),mul_nonneg ht h₁]
    have hh' : Real.exp (t*v x) ≤ 1003/1000 := by linarith only [he,ha]
    nlinarith only [he,mul_le_mul_of_nonneg_left hh' (sub_nonneg.mpr (hb x)),
      mul_le_mul_of_nonneg_right ht' h₁,h₁]
  simp only [Law.add,Law.smul,Law.sub,Law.const] at hh
  apply hh.trans
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [hm,hr]

theorem Law.slight_prod (p : κ → Law Ω) (I : Finset κ) (b v : κ → Ω → ℝ)
    (hb : ∀ i ∈ I, ∀ x, 1 ≤ b i x)
    (hv : ∀ i ∈ I, ∀ x, 0 < (p i).pm x → 0 ≤ v i x ∧ v i x ≤ 1/10000)
    (r : κ → ℝ) (hr : ∀ i ∈ I, 0 ≤ r i) (hm : ∀ i ∈ I, (p i).avg (b i) ≤ 1+198/100*r i)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 20) :
    (Law.pi p).avg (fun A => (∏ i ∈ I, b i (A i))*Real.exp (t*∑ i ∈ I, v i (A i))) ≤
      Real.exp (2*(∑ i ∈ I, r i)+(t+1/10)*∑ i ∈ I, (p i).avg (v i)) := by
  have he (A : κ → Ω) : (∏ i ∈ I, b i (A i))*Real.exp (t*∑ i ∈ I, v i (A i)) =
      ∏ i ∈ I, b i (A i)*Real.exp (t*v i (A i)) := by
    rw [mul_sum,Real.exp_sum,prod_mul_distrib]
  simp only [he]
  rw [pi_subprod _ _ (fun i x => b i x * Real.exp (t*v i x)),mul_sum,mul_sum,
    ← sum_add_distrib,Real.exp_sum]
  exact prod_le_prod₀ (fun i hi => Law.nonneg _ fun x =>
      mul_nonneg (zero_le_one.trans (hb i hi x)) (Real.exp_pos _).le)
    (fun i hi => slight _ _ _ (hb i hi) (hv i hi) (hr i hi) (hm i hi) ht ht')

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

def sameSet (I J : Finset κ) (A B : κ → Ω) := J.filter (fun l => l ∈ I ∧ A l = B l)

def sharedExp (I J : Finset κ) (r : κ → ℝ) := 2*∑ j ∈ J, if j ∈ I then r j else 0

def pairTotal (I J : Finset κ) (v : Ω → Ω → ℝ) (A B : κ → Ω) :=
  ∑ i ∈ I, ∑ j ∈ J, v (A i) (B j)

structure Light (p : κ → Law Ω) (I : Finset κ) (v : Ω → Ω → ℝ) (j : κ) : Prop where
  cap : ∀ i ∈ I, ∀ x, 0 < (p i).pm x → ∀ y, 0 < (p j).pm y → 0 ≤ v x y
  sum : ∀ A : κ → Ω, (∀ i ∈ I, 0 < (p i).pm (A i)) → ∀ y, 0 < (p j).pm y →
    ∑ i ∈ I, v (A i) y ≤ 1/10000

omit [Fintype κ] in
theorem overlap_price (p : κ → Law Ω) (I : Finset κ) (A : κ → Ω)
    (r : κ → ℝ) {j : κ} (h : ∀ x, (p j).pm x ≤ r j) :
    (p j).avg (fun x => if j ∈ I ∧ A j = x then 298/100 else 1) ≤
    1+198/100*(if j ∈ I then r j else 0) := by
  by_cases hj : j ∈ I
  · have he (x) : (if j ∈ I ∧ A j = x then (298:ℝ)/100 else 1) =
        1 + if A j = x then 198/100 else 0 := by split_ifs <;> norm_num <;> tauto
    simp only [he,Law.add,Law.const]
    rw [ite_eq_left hj]
    simp only [Law.avg,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    gcongr
    exact h _
  simp [hj,Law.const]

theorem Law.matches (p : κ → Law Ω) (I J : Finset κ) (r : κ → ℝ)
    (hr : ∀ j ∈ J, ∀ x, (p j).pm x ≤ r j)
    (v : Ω → Ω → ℝ) (hs : ∀ j ∈ J, Light p I v j)
    (A : κ → Ω) (ha : ∀ i ∈ I, 0 < (p i).pm (A i)) :
    (Law.pi p).avg (fun B => (298/100)^(sameSet I J A B).card *
      Real.exp (191/10 * pairTotal I J v A B)) ≤
      Real.exp (sharedExp I J r) * Real.exp (192/10 *
        ∑ i ∈ I, ∑ j ∈ J, (p j).avg (v (A i))) := by
  have ht := Law.slight_prod p J
    (fun j x => if j ∈ I ∧ A j = x then 298/100 else 1)
    (fun j y => ∑ i ∈ I, v (A i) y)
    (fun _ _ _ => by split <;> norm_num)
    (fun j hj y hy => ⟨sum_nonneg (fun i hi => (hs j hj).cap i hi _ (ha i hi) y hy),
      (hs j hj).sum A ha y hy⟩)
    (fun j => if j ∈ I then r j else 0)
    (fun j hj => ite_nonneg (((p j).nn (A j)).trans (hr j hj _)) le_rfl)
    (fun j hj => overlap_price p I A r (hr j hj))
    (by norm_num : (0:ℝ) ≤ 191/10) (by norm_num)
  have he (B : κ → Ω) : (298/100:ℝ)^(sameSet I J A B).card =
      ∏ j ∈ J, if j ∈ I ∧ A j = B j then 298/100 else 1 := by
    rw [sameSet,← prod_const,prod_filter]
  have he' (B : κ → Ω) : pairTotal I J v A B = ∑ j ∈ J, ∑ i ∈ I, v (A i) (B j) := sum_comm
  simp only [he,he',← Real.exp_add,sharedExp]
  simp only [Law.sum,show (191:ℝ)/10+1/10 = 192/10 by norm_num] at ht
  rwa [sum_comm (s := J) (t := I)] at ht

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

theorem Law.double_price (p : κ → Law Ω) (I J : Finset κ) (r : κ → ℝ)
    (hr : ∀ j ∈ J, ∀ x, (p j).pm x ≤ r j)
    (v : Ω → Ω → ℝ) (hs : ∀ j ∈ J, Light p I v j)
    (ht : ∀ i ∈ I, Light p J (fun x y => v y x) i) :
    (Law.pi p).avg (fun A => (Law.pi p).avg fun B => (298/100)^(sameSet I J A B).card *
      Real.exp (191/10 * pairTotal I J v A B)) ≤
      Real.exp (sharedExp I J r + 193/10 *
        ∑ i ∈ I, ∑ j ∈ J, (p i).avg (fun x => (p j).avg (v x))) := by
  have hv (i) (hi : i ∈ I) (x) (hx : 0 < (p i).pm x) :
      0 ≤ ∑ j ∈ J, (p j).avg (v x) ∧ ∑ j ∈ J, (p j).avg (v x) ≤ 1/10000 := by
    have he : ∑ j ∈ J, (p j).avg (v x) = (Law.pi p).avg (fun B => ∑ j ∈ J, v x (B j)) := by
      rw [Law.sum]
      exact sum_congr rfl fun j _ => (Law.pi_one p j _).symm
    rw [he]
    constructor
    · rw [← Law.const (Law.pi p) 0]
      exact Law.on_support _ fun B hB => sum_nonneg fun j hj =>
        (ht i hi).cap j hj _ (Port.pi_inner hB _) x hx
    apply le_trans _ (Law.const (Law.pi p) _).le
    exact Law.on_support _ fun B hB => (ht i hi).sum B (fun _ _ => Port.pi_inner hB _) x hx
  have hh := Law.slight_prod p I (fun _ _ => 1) (fun _ x => ∑ j ∈ J, (p j).avg (v x))
    (fun _ _ _ => le_rfl) hv (fun _ => 0) (fun _ _ => le_rfl)
    (fun _ _ => by simp only [Law.const,mul_zero,add_zero,le_refl])
    (by norm_num : (0:ℝ) ≤ 192/10) (by norm_num)
  simp only [prod_const_one,one_mul,sum_const_zero,mul_zero,zero_add,Law.sum,
    show (192:ℝ)/10+1/10 = 193/10 by norm_num] at hh
  rw [Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  rw [← Law.smul]
  exact Law.on_support _ fun A hA => Law.matches p I J r hr v hs A
    (fun _ _ => Port.pi_inner hA _)

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def neighbors (S : Finset ι) (k : ι) := S.filter (fun l => D.Touch k l)

def Slender (S : Finset ι) := ∀ k, (D.neighbors S k).card ≤ 619

def Supplied (K : D.ListAt n N) (S : Finset ι) := ∀ k ∈ S, ¬D.depleted F K k

def Assigned (K : D.ListAt n N) (S : Finset ι) (a : ι → Fin N) :=
  ∀ k ∈ S, D.marked K (a k) k

def price (r : ι → ℝ) (k l : ι) :=
  if D.Touch k l then (pairCap (r k) + pairCap (r l))/2 else 0

def collisionCost (r : ι → ℝ) (S T : Finset ι) :=
  sharedExp S T (fun k => shareCap (r k)) + 193/10 * ∑ k ∈ S, ∑ l ∈ T, D.price r k l

variable {K : D.ListAt n N} {m : ℝ} {S T : Finset ι} {l : ι}

theorem pairPrice_total (s : Scale L N g h) (hs : D.Slender S)
    {a : ι → Fin N} (ha : D.Assigned K S a) {j : Fin N} (hj : D.marked K j l) :
    ∑ k ∈ S, D.pairPrice F K (a k) j ≤ 1/10000 := by
  have he (k) (hk : k ∈ S) :
      D.pairPrice F K (a k) j ≤ if D.Touch l k then 54/10*g else 0 := by
    split
    · exact D.pairPrice_max F (ha k hk) j
    next h₀ => exact (D.pairPrice_far F (ha k hk) hj (mt D.touch_symm h₀)).le
  apply (sum_le_sum he).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h₁ : ((D.neighbors S l).card:ℝ) ≤ 619 := by exact_mod_cast hs l
  unfold neighbors at h₁
  linarith only [mul_le_mul_of_nonneg_right h₁ s.coupling.le,s.small]

theorem draw_light (s : Scale L N g h) (hm : 54*10^8 ≤ m)
    (hs : D.Slender S) (he : D.Supplied F K S) (hl : ¬D.depleted F K l) (b : Fin N) :
    Light (D.draw F m K b) S (D.pairPrice F K) l :=
  ⟨fun _ _ _ _ _ _ => D.pairPrice_nn F K _ _,fun _ ha _ hy =>
    D.pairPrice_total F s hs (fun k hk => D.draw_mark F s hm (he k hk) (ha k hk))
      (D.draw_mark F s hm hl hy)⟩

theorem draw_bill (s : Scale L N g h) (hm : 54*10^8 ≤ m)
    (hs : D.Slender S) (ht : D.Slender T) (he : D.Supplied F K S) (he' : D.Supplied F K T)
    (b : Fin N) :
    let p := Law.pi (D.draw F m K b)
    p.avg (fun a => p.avg fun c => (298/100)^(sameSet S T a c).card *
      Real.exp (191/10*pairTotal S T (D.pairPrice F K) a c)) ≤
      Real.exp (D.collisionCost (D.risk F m K) S T) := by
  have ht' (k) (hk : k ∈ S) :
      Light (D.draw F m K b) T (fun x y => D.pairPrice F K y x) k := by
    rw [show (fun x y => D.pairPrice F K y x) = D.pairPrice F K from
      funext fun _ => funext fun _ => D.pairPrice_symm _ _ _ _]
    exact D.draw_light F s hm ht he' (he k hk) b
  apply (Law.double_price (D.draw F m K b) S T (fun k => shareCap (D.risk F m K k))
    (fun l hl => D.draw_single F s hm (he' l hl) b) (D.pairPrice F K)
    (fun l hl => D.draw_light F s hm hs he (he' l hl) b) ht').trans
  apply Real.exp_le_exp.mpr
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum (fun k hk => ?_)) (by norm_num))
  apply sum_le_sum
  intro l hl
  rw [price]
  split
  · exact D.draw_price F s hm (he k hk) (he' l hl) b
  next hx =>
    apply le_trans _ (Law.const (D.draw F m K b k) 0).le
    apply Law.on_support
    intro i hi
    apply le_trans _ (Law.const (D.draw F m K b l) 0).le
    exact Law.on_support _ fun j hj => (D.pairPrice_far F
      (D.draw_mark F s hm (he k hk) hi) (D.draw_mark F s hm (he' l hl) hj) hx).le

end Board

end

end BH

end

/-!
## Interaction and local fees for two deterministic assignments
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

omit [Fintype κ] [Fintype Ω] in
theorem sameSet_mem {S T : Finset κ} {a c : κ → Ω} {l : κ} :
    l ∈ sameSet S T a c ↔ l ∈ T ∧ l ∈ S ∧ a l = c l := mem_filter

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

variable {K : D.ListAt n N} {S T : Finset ι} {a c : ι → Fin N} {u : ι} {b : Fin N}

def address (K : D.ListAt n N) (u : ι) (i : Fin N) := (D.tag (K i)).getD u

theorem marked_addr {i : Fin N} {k : ι} (hi : D.marked K i k) (u : ι) :
    D.address K u i = k := by rw [address,hi];rfl

theorem assigned_inj (ha : D.Assigned K S a) : Set.InjOn a S := by
  intro x hx y hy hxy
  exact Option.some.inj ((ha x hx).symm.trans (hxy.symm ▸ ha y hy : D.marked K (a x) y))

theorem assigned_off (ha : D.Assigned K S a) (hb : D.marked K b u) (hs : u ∉ S) :
    b ∉ S.image a := by
  intro h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact hs (Option.some.inj ((ha x hx).symm.trans hb) ▸ hx)

def crew (S : Finset ι) (a : ι → Fin N) (b : Fin N) := insert b (S.image a)

theorem crew_id (ha : D.Assigned K S a) (hb : D.marked K b u)
    {i : Fin N} (hi : i ∈ crew S a b) : D.marked K i (D.address K u i) := by
  rcases mem_insert.mp hi with rfl|hi
  · rwa [D.marked_addr hb]
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  rw [D.marked_addr (ha x hx)]
  exact ha x hx

theorem crew_inter (ha : D.Assigned K S a) (hc : D.Assigned K T c) (hb : D.marked K b u)
    (hs : u ∉ S) :
    ((crew S a b ∩ crew T c b).erase b).card = (sameSet S T a c).card := by
  have he : (crew S a b ∩ crew T c b).erase b = (sameSet S T a c).image c := by
    ext i
    constructor
    · intro hi
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hi
      obtain ⟨h₃,h₄⟩ := mem_inter.mp h₂
      obtain ⟨k,hk,hki⟩ := mem_image.mp ((mem_insert.mp h₃).resolve_left h₁)
      obtain ⟨l,hl,hli⟩ := mem_image.mp ((mem_insert.mp h₄).resolve_left h₁)
      have hkl : k = l := by
        rw [← D.marked_addr (ha k hk) u,← D.marked_addr (hc l hl) u,hki,hli]
      subst l
      exact mem_image.mpr ⟨k,sameSet_mem.mpr ⟨hl,hk,hki.trans hli.symm⟩,hli⟩
    intro hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    obtain ⟨ht,hk,he⟩ := sameSet_mem.mp hl
    have h₁ : c l ∈ S.image a := mem_image.mpr ⟨_,hk,he⟩
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem h₁ (D.assigned_off ha hb hs),
      mem_inter.mpr ⟨mem_insert_of_mem h₁,mem_insert_of_mem (mem_image_of_mem c ht)⟩⟩
  rw [he]
  exact card_image_of_injOn ((D.assigned_inj hc).mono (fun _ h => (sameSet_mem.mp h).1))

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

variable {K : D.ListAt n N} {S T : Finset ι} {a c : ι → Fin N} {u : ι} {b : Fin N}

theorem crew_degree (ha : D.Assigned K S a) (hs : D.Slender S) (u : ι) (b i : Fin N) :
    (D.degree (crew S a b) (D.address K u) i).card ≤ 620 := by
  have he : D.degree (crew S a b) (D.address K u) i ⊆
      insert b ((D.neighbors S (D.address K u i)).image a) := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    rcases mem_insert.mp h₁ with rfl|h₁
    · exact mem_insert_self _ _
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h₁
    rw [D.marked_addr (ha k hk)] at h₂
    exact mem_insert_of_mem (mem_image_of_mem a (mem_filter.mpr ⟨hk,h₂⟩))
  exact (card_le_card he).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (hs _)) _))

theorem crew_degrees (ha : D.Assigned K S a) (hc : D.Assigned K T c)
    (hs : D.Slender S) (ht : D.Slender T) (u : ι) (b i : Fin N) :
    (D.degree (crew S a b ∪ crew T c b) (D.address K u) i).card ≤ 1240 := by
  rw [degree,filter_union]
  exact (card_union_le _ _).trans
    (add_le_add (D.crew_degree ha hs u b i) (D.crew_degree hc ht u b i))

theorem crew_price (ha : D.Assigned K S a) (hc : D.Assigned K T c) (b : Fin N) :
    (D.chamber F K).bill (crew S a b \ crew T c b) (crew T c b \ crew S a b)
      (D.exhibit F K).prior ≤ pairTotal S T (D.pairPrice F K) a c := by
  have hh (E H : Finset ι) (x y : ι → Fin N) : crew E x b \ crew H y b ⊆ E.image x := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    exact (mem_insert.mp hi).resolve_left (by rintro rfl;exact hi' (mem_insert_self _ _))
  let v := D.pairPrice F K
  have hn := D.pairPrice_nn F K
  have he : ∑ i ∈ S.image a, ∑ j ∈ T.image c, v i j = pairTotal S T v a c := by
    rw [sum_image (D.assigned_inj ha)]
    exact sum_congr rfl fun k _ => sum_image (D.assigned_inj hc)
  rw [← he]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (hh S T a c) fun i _ _ =>
    sum_nonneg fun j _ => hn i j)
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (hh T S c a)
    (fun _ _ _ => hn _ _)

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

variable {K : D.ListAt n N} {S T : Finset ι} {a c : ι → Fin N} {u : ι} {b : Fin N}

theorem touch_self (hp : 0 < h) (k : ι) : D.Touch k k := by
  have hc : 0 < closeSize h := Nat.ceil_pos.mpr (by positivity)
  intro j
  simp [sub_self,radius,ZMod.valMinAbs_zero,hc]

def activeSite (S T : Finset ι) (K : D.ListAt n N) (u : ι) (b i : Fin N) :=
  i = b ∨ (D.neighbors S (D.address K u i)).Nonempty ∧
    (D.neighbors T (D.address K u i)).Nonempty

theorem near_self (hp : 0 < h) (ha : D.Assigned K S a) (u : ι) {i : Fin N}
    (hi : i ∈ S.image a) : (D.neighbors S (D.address K u i)).Nonempty := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
  rw [D.marked_addr (ha l hl)]
  exact ⟨_,mem_filter.mpr ⟨hl,D.touch_self hp l⟩⟩

theorem active_both (hp : 0 < h) (ha : D.Assigned K S a) (hc : D.Assigned K T c)
    (u : ι) {i : Fin N} (hi : i ∈ crew S a b ∩ crew T c b) :
    D.activeSite S T K u b i := by
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
  by_cases hh : i = b
  · exact Or.inl hh
  exact Or.inr ⟨D.near_self hp ha u ((mem_insert.mp h₁).resolve_left hh),
    D.near_self hp hc u ((mem_insert.mp h₂).resolve_left hh)⟩

theorem active_across (hp : 0 < h) (ha : D.Assigned K S a) (hc : D.Assigned K T c)
    (u : ι) {i j : Fin N} (hi : i ∈ crew S a b \ crew T c b)
    (hj : j ∈ crew T c b \ crew S a b) (h₀ : D.Touch (D.address K u i) (D.address K u j)) :
    D.activeSite S T K u b i ∧ D.activeSite S T K u b j := by
  have he {i} {E H : Finset ι} {x y : ι → Fin N}
      (h₁ : D.Assigned K E x) (h₂ : i ∈ crew E x b \ crew H y b) :
      D.address K u i ∈ E := by
    obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₂
    rcases mem_insert.mp h₃ with rfl|h₃
    · exact (h₄ (mem_insert_self _ _)).elim
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h₃
    rwa [D.marked_addr (h₁ k hk)]
  exact ⟨Or.inr ⟨⟨_,mem_filter.mpr ⟨he ha hi,D.touch_self hp _⟩⟩,
    ⟨_,mem_filter.mpr ⟨he hc hj,h₀⟩⟩⟩,
    Or.inr ⟨⟨_,mem_filter.mpr ⟨he ha hi,D.touch_symm h₀⟩⟩,
      ⟨_,mem_filter.mpr ⟨he hc hj,D.touch_self hp _⟩⟩⟩⟩

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

variable {K : D.ListAt n N} {S T : Finset ι} {a c : ι → Fin N} {u : ι} {b : Fin N}

def touched (S T : Finset ι) := S.filter fun k => (D.neighbors T k).Nonempty

def due (u : ι) (S T : Finset ι) (Z : Family (Report L n ι) N) :=
  D.outlay F u Z + ((∑ k ∈ D.touched S T, D.outlay F k Z) +
    ∑ k ∈ D.touched T S, D.outlay F k Z)

theorem due_bound (ha : D.Assigned K S a) (hc : D.Assigned K T c)
    (hb : D.marked K b u) (hs : u ∉ S) (ht : u ∉ T) (Z : Family (Report L n ι) N) :
    ∑ i ∈ crew S a b ∪ crew T c b,
      (if D.activeSite S T K u b i then D.outlay F (D.address K u i) Z else 0) ≤
      D.due F u S T Z := by
  let v (i : Fin N) := if D.activeSite S T K u b i then D.outlay F (D.address K u i) Z else 0
  have hn (i) : 0 ≤ v i := ite_nonneg (D.outlay_nn F _ _) le_rfl
  have he : crew S a b ∪ crew T c b = insert b (S.image a ∪ T.image c) := by
    ext i;simp [crew]
  have h₁ := D.assigned_off ha hb hs
  have h₂ := D.assigned_off hc hb ht
  change (∑ i ∈ crew S a b ∪ crew T c b, v i) ≤ _
  rw [due,he,sum_insert (by simp [h₁,h₂]),show v b = D.outlay F u Z from by
    simp [v,activeSite,D.marked_addr hb]]
  apply add_le_add le_rfl
  apply le_trans (le_add_of_nonneg_right (sum_nonneg (s := S.image a ∩ T.image c)
    (fun i _ => hn i)))
  rw [sum_union_inter,sum_image (D.assigned_inj ha),sum_image (D.assigned_inj hc),
    touched,touched,sum_filter,sum_filter]
  apply add_le_add
  · exact sum_le_sum fun k hk => by
      have hne : a k ≠ b := ne_of_mem_of_not_mem (mem_image_of_mem a hk) h₁
      unfold v activeSite
      rw [D.marked_addr (ha k hk)]
      split_ifs <;> first | exact le_rfl | exact D.outlay_nn _ _ _ | tauto
  · exact sum_le_sum fun k hk => by
      have hne : c k ≠ b := ne_of_mem_of_not_mem (mem_image_of_mem c hk) h₂
      unfold v activeSite
      rw [D.marked_addr (hc k hk)]
      split_ifs <;> first | exact le_rfl | exact D.outlay_nn _ _ _ | tauto

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

variable {K : D.ListAt n N} {S T : Finset ι} {a c : ι → Fin N} {u : ι} {b : Fin N}

theorem crew_cost (s : Scale L N g h) (ha : D.Assigned K S a) (hc : D.Assigned K T c)
    (hb : D.marked K b u) (hs : u ∉ S) (ht : u ∉ T) (h₁ : D.Slender S) (h₂ : D.Slender T)
    {i j : Fin N} {r v : Fin N → Site L → ℝ}
    (h₃ : Permit (D.exhibit F K).law (crew S a b) b i r)
    (h₄ : Permit (D.exhibit F K).law (crew T c b) b j v)
    (f : Site L → ℝ) (hf : ∀ x, 0 ≤ f x) :
    D.ledger F K (fun A => f (F.inspect A b) * D.claim F K (crew S a b) r b i A *
      D.claim F K (crew T c b) v b j A) ≤
    D.ledger F K (fun A => (D.exhibit F K).adjustment (D.chamber F K) b A f *
      (1026/1000 * Real.exp (572/100*D.due F u S T A)) *
      ((298/100)^(sameSet S T a c).card * Real.exp (191/10*pairTotal S T
        (D.pairPrice F K) a c))) := by
  let X := crew S a b
  let Y := crew T c b
  have hh : Trio (X ∪ Y) (X \ Y) (Y \ X) (X ∩ Y) := by
    constructor
    · ext;simp;tauto
    all_goals rw [disjoint_left];intro a; simp only [mem_inter,Finset.mem_sdiff];tauto
  have h₃' : Permit (D.exhibit F K).law (X \ Y ∪ X ∩ Y) b i r := by
    rwa [sdiff_union_inter]
  have h₄' : Permit (D.exhibit F K).law (Y \ X ∪ X ∩ Y) b j v := by
    rwa [inter_comm,sdiff_union_inter]
  have h₀ : ∀ i ∈ X ∪ Y, D.marked K i (D.address K u i) := fun _ hi =>
    (mem_union.mp hi).elim (D.crew_id ha hb) (D.crew_id hc hb)
  have h₅ := D.claim_cost F s hh h₀ (fun i _ => D.crew_degrees ha hc h₁ h₂ u b i)
    (B := D.activeSite S T K u b) (fun _ hi => D.active_both F.pos ha hc u hi)
    (fun _ hi _ hj => D.active_across F.pos ha hc u hi hj)
    h₃' h₄' (mem_inter.mpr ⟨h₃.marked,h₄.marked⟩) f hf
  have hy : Y \ X ∪ X ∩ Y = Y := by rw [inter_comm,sdiff_union_inter]
  rw [sdiff_union_inter,hy,D.crew_inter ha hc hb hs] at h₅
  apply h₅.trans
  apply D.ledger_mono
  intro A
  apply (mul_le_mul_of_nonneg_left
    (Port.invoiceCost_le (D.due_bound F ha hc hb hs ht A) (D.crew_price F ha hc b) _)
    (Port.adjust_nn _ _ _ _ hf)).trans_eq
  rw [Port.invoiceCost,Real.exp_add]
  ring

end Board

end

end BH

end

/-!
## Connected edge sets and a movable distinguished observation
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι)

def socket (k u : ι) :=
  (D.target u).area ⊆ (D.target k).area ∧
    ((D.target k).area.card:ℝ) ≤ 201/100 * (D.target u).area.card

def Plugs (S : Finset ι) (R : ι → ι) := ∀ k ∈ S, D.socket k (R k)

def Link (S : Finset ι) (u v : ι) := ∃ k ∈ S, D.socket k u ∧ D.socket k v

def Path (S : Finset ι) (u v : ι) :=
  ∀ p : ι → Prop, (∀ x y, D.Link S x y → p x → p y) → p u → p v

theorem link_path {S : Finset ι} {u v : ι} (he : D.Link S u v) : D.Path S u v :=
  fun _ h => h _ _ he

theorem socket_self (k : ι) : D.socket k k :=
  ⟨Subset.refl _,by linarith only [Nat.cast_nonneg (α := ℝ) (D.target k).area.card]⟩

end Board

inductive Pivot (S : Finset ι) (e : ι) (R : ι → ι) : ι → (ι → ι) → Prop
  | start : Pivot S e R e R
  | next {j k G} (prev : Pivot S e R j G) (hj : j ∈ S) (hk : k ∈ S) :
      Pivot S e R k (Function.update G j (G k))

namespace Board

variable (D : Board L h ι)

def Spans (S T : Finset ι) (e : ι) :=
  ∀ R, D.Plugs S R → ∃ G, D.Plugs S G ∧ (∀ i ∉ T, G i = R i) ∧
    ∀ k ∈ T, ∃ H, D.Plugs S H ∧ (∀ i ∉ T, H i = R i) ∧ Pivot S e G k H

theorem spans_start (S : Finset ι) (e : ι) : D.Spans S {e} e := by
  intro R hr
  refine ⟨R,hr,fun _ _ => rfl,?_⟩
  intro k hk
  rw [mem_singleton.mp hk]
  exact ⟨R,hr,fun _ _ => rfl,.start⟩

theorem spans_add {S T : Finset ι} {e j k u : ι} (h : D.Spans S T e)
    (hj : j ∈ T) (hs : j ∈ S) (hk : k ∈ S) (ho : k ∉ T)
    (hp : D.socket j u) (hq : D.socket k u) : D.Spans S (insert k T) e := by
  intro R hr
  let W := Function.update R k u
  have hw : D.Plugs S W := by
    intro i hi
    by_cases hh : i=k
    · simpa only [W,hh,Function.update_self] using hq
    simpa only [W,Function.update_of_ne hh] using hr i hi
  obtain ⟨G,hg,he,ha⟩ := h W hw
  have ht {X : ι → ι} (hX : ∀ i ∉ T, X i = W i) (i) (hi : i ∉ insert k T) :
      X i = R i := by
    simp only [mem_insert,not_or] at hi
    rw [hX i hi.2,show W i = _ from Function.update_of_ne hi.1 u R]
  refine ⟨G,hg,ht he,?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · obtain ⟨H,hh,hl,hm⟩ := ha j hj
    refine ⟨_,?_,?_,.next hm hs hk⟩
    · intro i hi
      by_cases hij : i=j
      · simpa only [hij,Function.update_self,hl x ho,W] using hp
      rw [Function.update_of_ne hij]; exact hh i hi
    intro i hi
    have hij : i ≠ j := ne_of_mem_of_not_mem (mem_insert_of_mem hj) hi |>.symm
    rw [Function.update_of_ne hij,ht hl i hi]
  obtain ⟨H,hh,hl,hm⟩ := ha x hx
  exact ⟨H,hh,ht hl,hm⟩

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

structure Cable (S : Finset ι) (v : ι) where
  start : ι
  in_set : start ∈ S
  base : ι → ι
  valid : D.Plugs S base
  reach : ∀ u, D.Path S v u → ∃ k ∈ S, D.socket k u ∧
    ∃ H, D.Plugs S H ∧ Pivot S start base k H

theorem cable_exists {S : Finset ι} {v e : ι} (he : e ∈ S) (hv : D.socket e v) :
    Nonempty (D.Cable S v) := by
  let Q := S.powerset.filter (fun T => e ∈ T ∧ D.Spans S T e)
  have hs : {e} ∈ Q := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr he),
    mem_singleton_self e,D.spans_start S e⟩
  obtain ⟨T,hT,hmax⟩ := exists_max_image Q card ⟨_,hs⟩
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hT
  have ht := mem_powerset.mp h₁
  have hp (u) (hu : D.Path S v u) : ∃ k ∈ T, D.socket k u := by
    apply hu (fun x => ∃ k ∈ T, D.socket k x) _ ⟨e,h₂,hv⟩
    rintro x y ⟨k,hk,hx,hy⟩ ⟨j,hj,hj'⟩
    refine ⟨k,?_,hy⟩
    by_contra hn
    exact (not_lt.mpr (hmax (insert k T) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hk ht),mem_insert_of_mem h₂,
        D.spans_add h₃ hj (ht hj) hk hn hj' hx⟩))) (card_lt_card (ssubset_insert hn))
  obtain ⟨G,hG,_,hG'⟩ := h₃ id (fun _ _ => D.socket_self _)
  refine ⟨e,he,G,hG,?_⟩
  intro u hu
  obtain ⟨k,hk,hm⟩ := hp _ hu
  obtain ⟨H,hy,_,hr⟩ := hG' k hk
  exact ⟨k,ht hk,hm,H,hy,hr⟩

structure Tip (S : Finset ι) (u : ι) where
  index : ι
  edge : index ∈ S
  hits : D.socket index u
  rest : ι → ι
  plugs : D.Plugs S rest

variable {D} {S : Finset ι} {u v : ι}

def Cable.tip (P : D.Cable S v) (hu : D.Path S v u) : D.Tip S u :=
  let he := P.reach u hu
  ⟨he.choose,he.choose_spec.1,he.choose_spec.2.1,he.choose_spec.2.2.choose,
    he.choose_spec.2.2.choose_spec.1⟩

theorem Cable.turn (P : D.Cable S v) (hu : D.Path S v u) :
    Pivot S P.start P.base (P.tip hu).index (P.tip hu).rest :=
  (P.reach u hu).choose_spec.2.2.choose_spec.2

end Board

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

omit [Fintype κ] in
theorem Law.equal {p q : Law Ω} (h : ∀ f, p.avg f = q.avg f) : p = q := by
  have he : p.pm = q.pm := by
    ext x
    simpa [avg] using h (fun y => if x=y then 1 else 0)
  cases p;cases q;simp_all

def Law.chair (I : Finset κ) (p : κ → Law Ω) (i : κ) (X : κ → Ω) (x : Ω)
    (f : κ → (κ → Ω) → ℝ) :=
  Law.tally p (fun Y => f i (patch I (Function.update Y i x) X))

theorem Law.chair_local {I : Finset κ} {p q : κ → Law Ω} {i : κ}
    (he : ∀ j ∈ I, j ≠ i → p j = q j)
    (X : κ → Ω) (x : Ω) (f : κ → (κ → Ω) → ℝ) :
    Law.chair I p i X x f = Law.chair I q i X x f := by
  apply Law.pi_local p q (I := I.erase i) _ (fun j hj =>
    he j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
  intro A B h
  apply congrArg (f i)
  ext j
  by_cases hi : j=i
  · subst j; simp [patch]
  by_cases hj : j ∈ I
  · simp [patch,hj,hi,h j (mem_erase.mpr ⟨hi,hj⟩)]
  simp [patch,hj]

theorem Law.chair_switch {I : Finset κ} {p q : κ → Law Ω} {i j : κ}
    (hi : i ∈ I) (hj : j ∈ I) (he : ∀ k ∈ I, k ≠ i → k ≠ j → p k = q k)
    (hij : p j = q i) (X : κ → Ω) (x : Ω) (f : κ → (κ → Ω) → ℝ)
    (hf : ∀ Y, f i Y = f j (Y ∘ Equiv.swap i j)) :
    Law.chair I p i X x f = Law.chair I q j X x f := by
  by_cases h : i=j
  · subst j
    exact Law.chair_local (fun _ hk hn => he _ hk hn hn) _ _ _
  unfold Law.chair Law.tally
  rw [Law.pi_update p j,Law.pi_update q i,hij]
  have hxy (A B : κ → Ω) (hA : ∀ k ∈ I, k ≠ i → k ≠ j → A k = B k) (y : Ω) :
      f i (patch I (Function.update (Function.update A j y) i x) X) =
      f j (patch I (Function.update (Function.update B i y) j x) X) := by
    rw [hf]
    congr 1
    ext k
    by_cases h₁ : k=i
    · simp [h₁,h,Ne.symm h,patch,hi,hj]
    by_cases h₂ : k=j
    · simp [h₂,patch,hi,hj]
    by_cases hk : k ∈ I <;>
      simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂,h₁,h₂,patch,hk,show k ∈ I → A k = B k from
        fun hk => hA _ hk h₁ h₂]
  simp_rw [fun A => hxy A A (fun _ _ _ _ => rfl)]
  apply Law.pi_local p q (I := (I.erase i).erase j)
  · intro A B hA
    exact congrArg _ (funext fun y => (hxy _ _ (fun _ _ _ _ => rfl) y).symm.trans
      (hxy A B (fun _ hk h₁ h₂ => hA _ (mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hk⟩⟩)) y))
  intro k hk
  simp only [mem_erase] at hk
  exact he k hk.2.2 hk.2.1 hk.1

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

variable {K : D.ListAt n N} {S T : Finset ι} {a c : ι → Fin N} {u : ι} {b : Fin N}

def chairs (K : D.ListAt n N) (u : ι) (R : ι → ι) (i : Fin N) :=
  D.areaLaw (R (D.address K u i)) F.pos

def seated (K : D.ListAt n N) (S : Finset ι) (a : ι → Fin N) (u e : ι)
    (R : ι → ι) (Y : Labels L N) (x : Site L) (f : Fin N → Field L N) :=
  Law.chair (S.image a) (D.chairs F K u R) (a e) Y x f

theorem seated_move (ha : D.Assigned K S a) (u : ι) {j k : ι} {R G : ι → ι}
    (ht : Pivot S j R k G) (Y : Labels L N) (x : Site L) (f : Fin N → Field L N)
    (hf : ∀ i j A, f i A = f j (A ∘ Equiv.swap i j)) :
    D.seated F K S a u j R Y x f = D.seated F K S a u k G Y x f := by
  induction ht with
  | start => rfl
  | @next j' k' R' _ hj hk ih =>
    rw [ih]
    apply Law.chair_switch (mem_image_of_mem a hj) (mem_image_of_mem a hk)
    · intro i hi hn _
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
      have hv : l ≠ j' := fun h => hn (congrArg a h)
      simp only [chairs,D.marked_addr (ha l hl),Function.update_of_ne hv]
    · simp only [chairs,D.marked_addr (ha j' hj),D.marked_addr (ha k' hk),Function.update_self]
    intro Z
    convert hf _ _ Z using 2
    congr!

end Board

end

end BH

end

/-!
## Matching all tag positions to one common marginal
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

variable {K : D.ListAt n N} {S T : Finset ι} {a c : ι → Fin N} {u : ι} {b : Fin N}

def ratio (k u : ι) (x : Site L) :=
  if x ∈ (D.target u).area then ((D.target k).area.card:ℝ)/(D.target u).area.card else 0

theorem area_change {k : ι} (he : D.socket k u) (hp : 0 < h) (f : Site L → ℝ) :
    (D.areaLaw k hp).avg (fun x => D.ratio k u x * f x) = (D.areaLaw u hp).avg f :=
  by
    unfold areaLaw ratio
    convert Law.flat_parent (D.nonempty _ hp) (D.nonempty _ hp) he.1 f using 2
    congr!

theorem area_bound {k : ι} (he : D.socket k u) (hp : 0 < h) (x : Site L) :
    D.ratio k u x ≤ 201/100 := by
  unfold ratio
  split
  · exact (div_le_iff₀ ((D.target _).area_pos hp)).mpr he.2
  norm_num

theorem mark_law {k : ι} {i : Fin N} (hi : D.marked K i k) :
    (D.exhibit F K).law i = D.areaLaw k F.pos := by
  obtain ⟨p,hp,rfl⟩ := D.marked_seat hi
  change D.place F (K i) = _
  rw [hp];rfl

variable {D}

def Tip.fill (P : D.Tip S u) := Function.update P.rest P.index u

theorem Tip.valid (P : D.Tip S u) : D.Plugs S P.fill := by
  intro k hk
  by_cases he : k=P.index
  · simpa only [fill,he,Function.update_self] using P.hits
  simpa only [fill,Function.update_of_ne he] using P.plugs k hk

def Tip.basis (P : D.Tip S u) (K : D.ListAt n N) (a : ι → Fin N) (i : Fin N) :=
  if i ∈ S.image a then D.ratio (D.address K u i) (P.fill (D.address K u i))
  else fun _ => 1

theorem Tip.change (P : D.Tip S u) (ha : D.Assigned K S a) {k : ι} (hk : k ∈ S)
    (f : Site L → ℝ) :
    ((D.exhibit F K).law (a k)).avg (fun x => P.basis K a (a k) x * f x) =
      (D.areaLaw (P.fill k) F.pos).avg f := by
  rw [basis,ite_eq_left (mem_image_of_mem a hk),D.marked_addr (ha k hk),D.mark_law F (ha k hk)]
  exact D.area_change (P.valid k hk) _ _

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

variable {K : D.ListAt n N} {S T : Finset ι} {a c : ι → Fin N} {u : ι} {b : Fin N}

variable {D}

theorem Tip.permit (P : D.Tip S u) (ha : D.Assigned K S a) (hb : D.marked K b u)
    (hu : u ∉ S) :
    Permit (D.exhibit F K).law (crew S a b) b (a P.index) (P.basis K a) := by
  have h₀ := D.assigned_off ha hb hu
  have h₁ := mem_image_of_mem a P.edge
  refine ⟨mem_insert_self _ _,mem_insert_of_mem h₁,ne_of_mem_of_not_mem h₁ h₀,
    ?_,?_,?_,?_,?_⟩
  · intro j x
    unfold basis ratio
    split_ifs <;> positivity
  · intro j hj x
    have hh : j ∉ S.image a := by
      rcases hj with hj|rfl
      · exact fun h => hj (mem_insert_of_mem h)
      exact h₀
    rw [basis,ite_eq_right hh]
  · intro j x
    rw [basis]
    split
    next hj =>
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      rw [D.marked_addr (ha k hk)]
      exact D.area_bound (P.valid k hk) F.pos _
    norm_num
  · intro j
    by_cases hj : j ∈ S.image a
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      simpa only [mul_one,Law.const] using P.change F ha hk (fun _ => 1)
    rw [basis,ite_eq_right hj,Law.const]
  intro f
  rw [P.change F ha P.edge,fill,Function.update_self,D.mark_law F hb]

theorem Tip.post (P : D.Tip S u) (ha : D.Assigned K S a) (hb : D.marked K b u)
    (hu : u ∉ S) (v : ι) (f : Fin N → Field L N) (Y : Labels L N) (x : Site L) :
    Law.chair ((crew S a b).erase b) (P.permit F ha hb hu).aim (a P.index) Y x f =
      D.seated F K S a v P.index P.rest Y x f := by
  rw [show (crew S a b).erase b = S.image a from erase_insert (D.assigned_off ha hb hu)]
  apply Law.chair_local
  intro i hi hn
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  have h₁ : k ≠ P.index := fun h => hn (congrArg a h)
  apply Law.equal
  intro g'
  rw [Permit.aim_eq,P.change F ha hk,chairs,D.marked_addr (ha k hk),fill,
    Function.update_of_ne h₁]

end Board

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

theorem Law.chair_avg (I : Finset κ) (p : κ → Law Ω) (i : κ) (X : κ → Ω)
    (q : Law Ω) (f : κ → (κ → Ω) → ℝ) :
    Law.tally p (fun Y => q.avg fun x => f i (patch I (Function.update Y i x) X)) =
      q.avg fun x => Law.chair I p i X x f := Law.swap _ _ _

theorem Law.chair_one (I : Finset κ) (p : κ → Law Ω) (i : κ) (X : κ → Ω) (x : Ω) :
    Law.chair I p i X x (fun _ _ => 1) = 1 := Law.const _ _

theorem Law.chair_free (I : Finset κ) (p : κ → Law Ω) (i : κ) (X : κ → Ω) (x : Ω)
    (f : κ → (κ → Ω) → ℝ) :
    Law.chair I p i X x f = Law.tally p (fun Y => f i (patch I (Function.update Y i x) X)) :=
  rfl

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

variable {K : D.ListAt n N} {S T : Finset ι} {a c : ι → Fin N} {u : ι} {b : Fin N}

variable {D}

def Tip.voucher (P : D.Tip S u) (K : D.ListAt n N) (a : ι → Fin N) (b : Fin N) :=
  D.claim F K (crew S a b) (P.basis K a) b (a P.index)

theorem Tip.voucher_nn (P : D.Tip S u) (ha : D.Assigned K S a) (hb : D.marked K b u)
    (hu : u ∉ S) (A : Family (Report L n ι) N) : 0 ≤ P.voucher F K a b A :=
  D.claim_nn F (P.permit F ha hb hu) A

def Cable.common {v : ι} (P : D.Cable S v) (K : D.ListAt n N) (a : ι → Fin N)
    (Y : Labels L N) (x : Site L) (f : Fin N → Field L N) :=
  D.seated F K S a v P.start P.base Y x f

theorem Cable.voucher_pay {v : ι} (P : D.Cable S v) (ht : D.Path S v u)
    (ha : D.Assigned K S a) (hb : D.marked K b u) (hu : u ∉ S)
    (f : Fin N → Field L N) (hf : ∀ i j A, f i A = f j (A ∘ Equiv.swap i j)) :
    D.ledger F K (fun A => (P.tip ht).voucher F K a b A * f b (F.inspect A)) =
    D.ledger F K (fun A => (D.areaLaw u F.pos).avg fun x =>
      P.common F K a (F.inspect A) x f) := by
  unfold Tip.voucher
  have hp := (P.tip ht).permit F ha hb hu
  rw [D.claim_pay F hp f (hf b _)]
  congr 1
  ext A
  rw [D.mark_law F hb]
  apply Eq.trans _ (show (D.areaLaw u F.pos).avg (fun x =>
      Law.chair ((crew S a b).erase b) hp.aim (a (P.tip ht).index) (F.inspect A) x f) =
    (D.areaLaw u F.pos).avg (fun x => P.common F K a (F.inspect A) x f) from ?_)
  · convert Law.chair_avg _ hp.aim (a (P.tip ht).index) (F.inspect A) (D.areaLaw u F.pos) f using 2
    congr!
  apply Law.congr
  intro x _
  exact ((P.tip ht).post F ha hb hu v f _ _).trans
    (D.seated_move F ha v (P.turn ht) _ x f hf).symm

end Board

end

end BH

end

/-!
## One common distribution and its weighted second moments
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

variable (K : D.ListAt n N)

theorem ledger_smul (x : ℝ) (f : Family (Report L n ι) N → ℝ) :
    D.ledger F K (fun A => x*f A) = x*D.ledger F K f := by
  simp only [ledger_eq,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem ledger_sum {X : Type} (I : Finset X) (f : X → Family (Report L n ι) N → ℝ) :
    D.ledger F K (fun A => ∑ i ∈ I, f i A) = ∑ i ∈ I, D.ledger F K (f i) := by
  simp only [ledger_eq,mul_sum,sum_mul]
  rw [sum_comm]

theorem ledger_avg {X : Type} [Fintype X] (p : Law X)
    (f : X → Family (Report L n ι) N → ℝ) :
    D.ledger F K (fun A => p.avg (fun i => f i A)) = p.avg (fun i => D.ledger F K (f i)) := by
  simp only [Law.avg,ledger_eq,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem ledger_add (f v : Family (Report L n ι) N → ℝ) :
    D.ledger F K (fun A => f A + v A) = D.ledger F K f + D.ledger F K v := by
  simp only [ledger_eq,mul_add,add_mul,sum_add_distrib]

theorem ledger_zero : D.ledger F K (fun _ => 0) = 0 := by simp [ledger_eq]

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

variable {K : D.ListAt n N} {S T : Finset ι} {a c : ι → Fin N} {u : ι} {b : Fin N}

variable {D}

structure Table (D : Board L h ι) (F : Frame L n h g) (N : ℕ) where
  scale : Scale L N g h
  m : ℝ
  lower : 54*10^8 ≤ m

namespace Table

variable {F} (Q : D.Table F N)

def lottery (K : D.ListAt n N) := Law.pi (D.draw F Q.m K ⟨0,Q.scale.number⟩)

theorem assigned (hs : D.Supplied F K S) (ha : 0 < (Q.lottery K).pm a) :
    D.Assigned K S a :=
  fun k hk => D.draw_mark F Q.scale Q.lower (hs k hk) (Port.pi_inner ha k)

def charge (K : D.ListAt n N) (P : D.Tip S u) (b : Fin N) (A : Family (Report L n ι) N) :=
  (Q.lottery K).avg (fun a => P.voucher F K a b A)

def reception {v : ι} (K : D.ListAt n N) (P : D.Cable S v) (Y : Labels L N) (x : Site L)
    (f : Fin N → Field L N) := (Q.lottery K).avg (fun a => P.common F K a Y x f)

theorem charge_nn (P : D.Tip S u) (hs : D.Supplied F K S) (hu : u ∉ S) (hb : D.marked K b u)
    (A : Family (Report L n ι) N) : 0 ≤ Q.charge K P b A := by
  rw [← Law.const (Q.lottery K) 0]
  exact Law.on_support _ fun _ ha => P.voucher_nn F (Q.assigned hs ha) hb hu A

theorem reception_one {v : ι} (K : D.ListAt n N) (P : D.Cable S v) (Y : Labels L N) (x : Site L) :
    Q.reception K P Y x (fun _ _ => 1) = 1 := by
  simp only [reception,Cable.common,seated,Law.chair_one,Law.const]

theorem charge_pay {v : ι} (P : D.Cable S v) (ht : D.Path S v u)
    (hs : D.Supplied F K S) (hu : u ∉ S) (hb : D.marked K b u)
    (f : Fin N → Field L N) (hf : ∀ i j A, f i A = f j (A ∘ Equiv.swap i j)) :
    D.ledger F K (fun A => Q.charge K (P.tip ht) b A * f b (F.inspect A)) =
    D.ledger F K (fun A => (D.areaLaw u F.pos).avg fun x =>
      Q.reception K P (F.inspect A) x f) := by
  simp only [charge,← Law.mul,reception]
  have he (Y : Labels L N) :
      (D.areaLaw u F.pos).avg (fun x =>
        (Q.lottery K).avg (fun a => P.common F K a Y x f)) =
      (Q.lottery K).avg (fun a => (D.areaLaw u F.pos).avg fun x =>
        P.common F K a Y x f) := Law.swap _ _ _
  simp only [he,ledger_avg _ _ _ (Q.lottery K)]
  exact Law.congr _ fun _ ha => P.voucher_pay F ht (Q.assigned hs ha) hb hu f hf

end Table

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

variable {K : D.ListAt n N} {S T : Finset ι} {a c : ι → Fin N} {u : ι} {b : Fin N}

variable {D}

namespace Table

variable {F} (Q : D.Table F N)

def expense (K : D.ListAt n N) (u : ι) (S T : Finset ι) (A : Family (Report L n ι) N) :=
  1026/1000 * Real.exp (572/100*D.due F u S T A + D.collisionCost (D.risk F Q.m K) S T)

theorem charge_two (P : D.Tip S u) (R : D.Tip T u)
    (hs : D.Supplied F K S) (ht : D.Supplied F K T)
    (h₁ : D.Slender S) (h₂ : D.Slender T) (h₃ : u ∉ S) (h₄ : u ∉ T) (hb : D.marked K b u)
    (f : Site L → ℝ) (hf : ∀ x, 0 ≤ f x) :
    D.ledger F K (fun A => f (F.inspect A b) * Q.charge K P b A * Q.charge K R b A) ≤
    D.ledger F K (fun A => (D.exhibit F K).adjustment (D.chamber F K) b A f *
      Q.expense K u S T A) := by
  let p := Q.lottery K
  let w (A : Family (Report L n ι) N) :=
    (D.exhibit F K).adjustment (D.chamber F K) b A f *
      (1026/1000 * Real.exp (572/100*D.due F u S T A))
  let r (a c : ι → Fin N) := (298/100:ℝ)^(sameSet S T a c).card *
    Real.exp (191/10*pairTotal S T (D.pairPrice F K) a c)
  have he (A : Family (Report L n ι) N) :
      f (F.inspect A b) * Q.charge K P b A * Q.charge K R b A =
      p.avg (fun a => p.avg (fun c =>
        f (F.inspect A b)*P.voucher F K a b A * R.voucher F K c b A)) := by
    simp only [Law.smul,Law.mul,charge,p]
  apply le_trans (b := D.ledger F K (fun A => p.avg (fun a => p.avg (fun c => w A*r a c))))
  · simp only [he,ledger_avg]
    exact Law.on_support _ fun a ha => Law.on_support _ fun c hc =>
      D.crew_cost F Q.scale (Q.assigned hs ha) (Q.assigned ht hc) hb h₃ h₄ h₁ h₂
        (P.permit F (Q.assigned hs ha) hb h₃) (R.permit F (Q.assigned ht hc) hb h₄) f hf
  apply D.ledger_mono
  intro A
  simp only [Law.smul]
  have hw : 0 ≤ w A := mul_nonneg (Port.adjust_nn _ _ _ _ hf) (by positivity)
  apply (mul_le_mul_of_nonneg_left (D.draw_bill F Q.scale Q.lower h₁ h₂ hs ht
    ⟨0,Q.scale.number⟩) hw).trans_eq
  rw [expense,Real.exp_add]
  unfold w
  ring

end Table

end Board

end

end BH

end
