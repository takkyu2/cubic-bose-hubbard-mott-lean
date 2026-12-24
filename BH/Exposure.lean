module

public import BH.PathTrace
public import BH.Reserves

/-!
# Confined bridge estimates and integrated contact bounds
-/

@[expose] public section
noncomputable section

/-!
## Return probabilities for pinned trajectories
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def NearTime (t : ℝ) (z : Coord L) :=
  (radius z:ℝ)^2 ≤ 500*t ∧ (radius z:ℝ) ≤ t/50

theorem arch_ineq {t v w a r b c : ℝ} (ht : 0 < t) (ht' : v+w = t)
    (ha : 0 ≤ a) (ha' : a ≤ 1/100) (hr : r*a ≤ 250)
    (he : r = 2*t*a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : r ≤ b+c) :
    Real.exp (1001/1000*v*a^2+2*a-min r b*a) *
      Real.exp (1001/1000*w*a^2+2*a-min r c*a) ≤
        121/100 * Real.exp (-r*(r+1)/(4*t)) := by
  have hr0 : 0 ≤ r := by rw [he]; positivity
  have hmin : r ≤ min r b+min r c := by
    simp only [min_def]; split_ifs <;> linarith
  have hi : -r*(r+1)/(4*t) = -t*a^2-a/2 := by rw [he]; field_simp; ring
  have hu : Real.exp (17/100) ≤ 121/100 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
  rw [← Real.exp_add,← Real.exp_add,hi]
  apply Real.exp_le_exp.mpr
  linarith only [hr,mul_le_mul_of_nonneg_right hmin ha,congrArg (· * a) he,
    congrArg (· * a^2) ht',ha']

theorem arch_line {h t v w : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (ht : 500000 ≤ t)
    (ht' : t ≤ 4*h^2) (hv : 0 < v) (hw : v ≤ w) (hs : v+w = t) (x y : Coord L)
    (hr : NearTime t (x+y)) :
    periodic L v x * periodic L w y ≤ 2 * skellam v 0 * periodic L t (x+y) := by
  have hw' := hv.trans_le hw
  have ht₀ : 0 < t := by linarith
  let r : ℝ := radius (x+y)
  let a := r/(2*t)
  have hr₀ : 0 ≤ r := Nat.cast_nonneg _
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1/100 :=
    (div_le_iff₀ (by positivity)).mpr (by unfold r; linarith only [hr.2])
  have har : r*a ≤ 250 := by
    unfold a
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    unfold r
    linarith only [hr.1]
  have he : r = 2*t*a := by unfold a; field_simp
  have hc := arch_ineq ht₀ hs ha ha' har he (Nat.cast_nonneg (radius x))
    (Nat.cast_nonneg (radius y)) (by unfold r; exact_mod_cast radius_add x y)
  have hp := periodic_cap hh hl hv (by linarith) ha ha' har x
  have hq := periodic_cap hh hl hw' (by linarith) ha ha' har y
  have hm := (skellam_min ht₀ (radius (x+y))).trans (periodic_lower ht₀.le (x+y))
  have hk := center_ratio (s := w) (t := t) (by linarith) (by linarith) (by linarith)
  have hu := (skellam_nn hv.le 0)
  have hd := (skellam_nn hw'.le 0)
  apply (mul_le_mul hp hq (periodic_pos hw' _).le ((periodic_pos hv _).le.trans hp)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity))
  have hz := mul_le_mul hk hc (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (hd.trans hk)
  change _ ≤ 2 * skellam v 0 * (skellam t 0 * Real.exp (-r*(r+1)/(4*t)))
  have hu' := skellam_nn ht₀.le 0
  linarith only [mul_le_mul_of_nonneg_left hz hu,
    show 0 ≤ skellam v 0 * skellam t 0 * Real.exp (-r*(r+1)/(4*t)) by positivity]

def CloseFor (t : ℝ) (x y : Site L) := ∀ j, NearTime t ((y-x) j)

theorem CloseFor.symm {t : ℝ} {x y : Site L} (h : CloseFor t x y) : CloseFor t y x := by
  intro j
  rw [← neg_sub y x,Pi.neg_apply]
  unfold NearTime
  rw [radius_neg]
  exact h j

def arch (v w : ℝ) (x y z : Site L) :=
  walk L v x z * walk L w z y / walk L (v+w) x y

theorem arch_pos {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (x y z : Site L) :
    0 ≤ arch v w x y z :=
  div_nonneg (mul_nonneg (walk_nonneg hv _ _) (walk_nonneg hw _ _))
    (walk_nonneg (add_nonneg hv hw) _ _)

theorem arch_sum {v w : ℝ} (h : 0 < v+w) (x y : Site L) :
    ∑ z, arch v w x y z = 1 := by
  unfold arch
  rw [← sum_div,← Matrix.mul_apply,← walk_add,div_self (walk_strict h _ _).ne']

theorem arch_symm (v w : ℝ) (x y z : Site L) :
    arch w v y x z = arch v w x y z := by
  unfold arch
  rw [walk_symm w y z,walk_symm v z x,add_comm w,walk_symm (v+w) y x,mul_comm]

theorem arch_center {v : ℝ} (hv : 3 ≤ v) :
    (2 * skellam v 0)^3 ≤ 8 * transient v := by
  have hx : 0 < v := by linarith
  have hp := skellam_nn hx.le 0
  unfold transient
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_one]
  have h := pow_le_pow_left₀ (show 0 ≤ skellam v 0 * Real.sqrt (1+v) by positivity)
    (central_medium hv) 3
  rw [mul_pow,pow_succ (Real.sqrt _),Real.sq_sqrt (by positivity)] at h
  linarith only [h]

theorem arch_le' {h v w : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    (ht : 500000 ≤ v+w) (ht' : v+w ≤ 4*h^2) (hv : 0 ≤ v) (hw : v ≤ w)
    {x y : Site L} (hr : CloseFor (v+w) x y) (z : Site L) :
    arch v w x y z ≤ 8 * transient v := by
  have hw' : 0 < w := by linarith
  have ht₀ : 0 < v+w := by linarith
  rcases le_total v 3 with hs|hs
  · apply (single_le_sum (fun b _ => arch_pos hv hw'.le x y b) (mem_univ z)).trans
    rw [arch_sum ht₀]
    have he : Real.sqrt (1+3) = 2 := by norm_num
    have hm := transient_anti hv hs
    unfold transient at *
    rw [he] at hm
    linarith only [hm]
  have hv' : 0 < v := by linarith
  apply le_trans _ (arch_center hs)
  unfold arch
  apply (div_le_iff₀ (walk_strict ht₀ x y)).mpr
  rw [walk_product hv,walk_product hw'.le,walk_product ht₀.le,← prod_mul_distrib]
  have he : (2 * skellam v 0)^3 = ∏ _j : Fin 3, 2 * skellam v 0 := by simp
  rw [he,← prod_mul_distrib]
  apply prod_le_prod₀
  · exact fun _ _ => mul_nonneg (periodic_pos hv' _).le (periodic_pos hw' _).le
  intro j _
  have hh' : (z-x) j + (y-z) j = (y-x) j := by simp
  simpa only [hh'] using arch_line hh hl ht ht' hv' hw rfl ((z-x) j) ((y-z) j)
    (by rw [hh'];exact hr j)

theorem arch_le {h v w : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    (ht : 500000 ≤ v+w) (ht' : v+w ≤ 4*h^2) (hv : 0 ≤ v) (hw : 0 ≤ w)
    {x y : Site L} (hr : CloseFor (v+w) x y) (z : Site L) :
    arch v w x y z ≤ 8 * transient (min v w) := by
  rcases le_total v w with he|he
  · rw [min_eq_left he]
    exact arch_le' hh hl ht ht' hv he hr z
  rw [min_eq_right he,← arch_symm]
  exact arch_le' hh hl (by rwa [add_comm]) (by rwa [add_comm]) hw he
    (by rw [add_comm];exact hr.symm) z

end BH

end

/-!
## A comparison principle for paths confined throughout the time grid
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ} {g t : ℝ} {n : ℕ}

def fenced (Q : Site L → Prop) [DecidablePred Q] {n : ℕ} : Film L n → ℝ :=
  Nat.rec (motive := fun m => Film L m → ℝ)
    (fun z => if Q z then 1 else 0)
    (fun _ prev z => (if Q (Prod.fst z).1 ∧ Q (Prod.fst z).2 then 1 else 0) *
      prev (Prod.snd z)) n

theorem fenced_start (Q : Site L → Prop) [DecidablePred Q] (z : Film L 0) :
    fenced Q z = if Q z then 1 else 0 := rfl

theorem fenced_step (Q : Site L → Prop) [DecidablePred Q] (z : Film L (n+1)) :
    fenced Q z = (if Q (Prod.fst z).1 ∧ Q (Prod.fst z).2 then 1 else 0) *
      fenced Q (Prod.snd z) := rfl

theorem fenced_iff (Q : Site L → Prop) [DecidablePred Q] (a : Film L n) :
    fenced Q a = 0 ∨ fenced Q a = 1 := by
  induction n with
  | zero => simp only [fenced_start]; split <;> simp
  | succ n ih =>
    rw [fenced_step]
    split
    · rw [one_mul]; exact ih _
    · simp

theorem fenced_reads (Q : Site L → Prop) [DecidablePred Q] (a : Film L n)
    (ha : 0 < fenced Q a) (i : MomentPair n) : Q (readAt L i a) := by
  induction n with
  | zero => exact Fin.elim0 i.1
  | succ n ih =>
    rw [fenced_step] at ha
    split_ifs at ha with hh
    · rw [one_mul] at ha
      rcases i with ⟨i,b⟩
      cases i using Fin.cases with
      | zero =>
        cases b
        · exact hh.1
        · exact hh.2
      | succ j => exact ih _ ha (j,b)
    · simp at ha

theorem tick_fence (hg : 0 ≤ g) (ht : 0 ≤ t) (Q : Site L → Prop) [DecidablePred Q]
    (x y : Site L) :
    (tick L hg ht).single (fun z => if Q z.1 ∧ Q z.2 then 1 else 0) x y =
      if Q x ∧ Q y then walk L t x y else 0 := by
  simp [Segment.single,Segment.trialPath,tick,Fintype.sum_prod_type,ite_and]

theorem walk_lost (t u : ℝ) (r : ℕ) (x y : Site L) :
    ∑ z, walk L t x z * (walk L u z y - lost u r z y) =
      walk L (t+u) x y - lost (t+u) r x y := by
  simp only [lost,walk_add,Matrix.mul_apply,mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm (s := (univ : Finset (Site L))) (t := (univ : Finset Axis))]
  simp_rw [sum_comm (s := (univ : Finset (Site L))) (t := (univ : Finset Bool))]

theorem fence_loss (hg : 0 ≤ g) (ht : 0 < t) {r : ℕ} (hr : 0 < r)
    (x y : Site L) :
    walk L (n*t) x y - lost (n*t) r x y ≤
      (slice L hg ht.le n).single (fenced (Zone y r)) x y := by
  have he (z : Site L) (hz : ¬ Zone y r z) : z ≠ y := by
    rintro rfl
    exact hz (fun j => by simpa [radius])
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    apply le_trans (sub_le_self _ (lost_nn le_rfl _ _ _))
    rw [walk_zero,Matrix.one_apply]
    change _ ≤ (still L).single (@fenced L (Zone y r) _ 0) x y
    have hy : Zone y r y := fun j => by simpa [radius]
    simp [Segment.single,Segment.trialPath,still,ite_and,fenced,eq_comm]
    split_ifs <;> simp_all
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ t]
    by_cases hx : Zone y r x
    · rw [← walk_lost]
      let Q := Zone y r
      have hq : (slice L hg ht.le (n+1)).single (fenced Q) =
          (tick L hg ht.le).single (fun z => if Q z.1 ∧ Q z.2 then 1 else 0) *
           (slice L hg ht.le n).single (fenced Q) :=
        Segment.link_single (tick L hg ht.le) (slice L hg ht.le n)
          (fun z => if Q z.1 ∧ Q z.2 then 1 else 0) (fenced Q)
      rw [hq,Matrix.mul_apply]
      refine sum_le_sum fun z _ => ?_
      rw [tick_fence]
      change _ ≤ (if Zone y r x ∧ Zone y r z then walk L t x z else 0) * _
      by_cases hz : Zone y r z
      · rw [ite_eq_left ⟨hx,hz⟩]
        exact mul_le_mul_of_nonneg_left (ih z) (walk_nonneg ht.le _ _)
      rw [ite_eq_right (fun h => hz h.2),zero_mul]
      refine mul_nonpos_of_nonneg_of_nonpos (walk_nonneg ht.le _ _) (sub_nonpos.mpr ?_)
      rcases Nat.eq_zero_or_pos n with hn|hn
      · rw [hn,Nat.cast_zero,zero_mul,walk_zero,Matrix.one_apply,ite_eq_right (he z hz)]
        exact lost_nn le_rfl _ _ _
      exact outside_loss (by positivity) hz
    apply (sub_nonpos.mpr (outside_loss (by positivity) hx)).trans
    exact Segment.single_nn _ (fun z => by rcases fenced_iff (Zone y r) z with h|h <;> simp [h]) _ _

def track (hg : 0 ≤ g) (ht : 0 ≤ t) {n : ℕ} (r : ℕ) (x y : Site L)
    (a : Film L n) : ℝ :=
  (slice L hg ht n).trialPath (fenced (Zone y r)) x y a / walk L (n*t) x y

theorem track_nn (hg : 0 ≤ g) (ht : 0 ≤ t) (r : ℕ) (x y : Site L) (a : Film L n) :
    0 ≤ track hg ht r x y a := by
  apply div_nonneg _ (walk_nonneg (by positivity) _ _)
  rw [Segment.trialPath]
  split
  · apply mul_nonneg _ (Segment.nonneg _ _)
    rcases fenced_iff (Zone y r) a with h|h <;> simp [h]
  exact le_rfl

theorem track_mono (hg : 0 ≤ g) (ht : 0 ≤ t) (r : ℕ) (x y : Site L) (a : Film L n)
    {c : ℝ} (hc : 0 ≤ c) :
    c * track hg ht r x y a ≤
      (slice L hg ht n).trialPath (fun _ => c) x y a / walk L (n*t) x y := by
  rw [track,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (walk_nonneg (by positivity) _ _)
  rw [Segment.trialPath,Segment.trialPath]
  split
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Segment.nonneg _ _)
    exact mul_le_of_le_one_right hc (by rcases fenced_iff (Zone y r) a with h|h <;> simp [h])
  simp

theorem track_range (hg : 0 ≤ g) (ht : 0 < t) {h : ℝ} (hh : 5000 ≤ h)
    (hl : 512*h ≤ L+3) (hn : 0 < n) (ht' : n*t ≤ 4*h^2)
    {r : ℕ} {x y : Site L} (hb : Buffered (n*t) r x y) :
    999/1000 ≤ ∑ a : Film L n, track hg ht.le r x y a ∧
    (∑ a : Film L n, track hg ht.le r x y a) ≤ 1 := by
  have hp : 0 < (n:ℝ)*t := by positivity
  have hw := walk_strict hp x y
  constructor
  · simp only [track,← sum_div,le_div_iff₀ hw]
    have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (hb.inner 0)
    apply le_trans _ (fence_loss hg ht hr x y)
    linarith only [loss_le hh hl hp ht' hb]
  have hh' := sum_le_sum (s := univ) fun (a : Film L n) _ =>
    track_mono hg ht.le r x y a (c := 1) zero_le_one
  simp only [one_mul,← sum_div] at hh'
  apply hh'.trans
  change (slice L hg ht.le n).single (fun _ => 1) x y / _ ≤ _
  rw [slice_single,div_self hw.ne']

end BH

end

/-!
## Local mass bounds imply admissible endpoint costs
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem diffuse_gradient {t : ℝ} (ht : 0 ≤ t) (p : Landscape L) (x : Site L) :
    fgrad (diffuse t p) x ≤ diffuse t (fgrad p) x := by
  have hh (a : Site L) :
      (diffuse t p x - diffuse t p (x+a))^2 ≤
      diffuse t (fun y => (p y - p (y+a))^2) x := by
    have h := diffuse_square ht (fun y => p (y+a) - p y) x
    rw [diff_step,sub_sq_comm] at h
    simpa only [sub_sq_comm (p (_ + a))] using h
  have he (y : Site L) : fgrad p y =
      ∑ j, ((p y-p (y+step L j))^2 + (p y-p (y-step L j))^2) :=
    neighbors_apply _ (fun z => (p y-p z)^2)
  rw [fgrad,neighbors_apply x (fun y => (diffuse t p x-diffuse t p y)^2)]
  have h := sum_le_sum (s := univ) fun j _ => add_le_add (hh (step L j)) (hh (-step L j))
  simp only [← sub_eq_add_neg] at h
  apply h.trans
  simp only [diffuse,Matrix.mulVec,dotProduct,he,Finset.mul_sum,mul_add,sum_add_distrib]
  rw [sum_comm,sum_comm (s := (univ : Finset Axis))]

theorem diffuse_fgrad {r : ℝ} (hr : 0 ≤ r) (p : Landscape L) (x : Site L) :
    r*fgrad (diffuse r p) x ≤ diffuse r (fun y => p y^2) x - diffuse r p x ^ 2 := by
  have hh (t : ℝ) (ht : t ∈ Set.Icc 0 r) :
      -diffuse (r-t) (fgrad (diffuse t p)) x ≤ -fgrad (diffuse r p) x := by
    have ha := diffuse_gradient (sub_nonneg.mpr ht.2) (diffuse t p) x
    rw [← diffuse_add,sub_add_cancel] at ha
    exact neg_le_neg ha
  have he := rate_cap hr (fun t => diffuse_energy r t p x) hh
  rw [sub_self,sub_zero,diffuse_zero,diffuse_zero] at he
  linarith only [he]

theorem diffuse_fine {r M : ℝ} (hr : 0 ≤ r) {f : Landscape L}
    (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ M) (x : Site L) :
    r*fgrad (diffuse r f) x ≤ M*diffuse r f x := by
  have hh := diffuse_mono hr (f := fun y => f y^2) (g := fun y => M*f y)
    (fun y => by rw [sq]; exact mul_le_mul_of_nonneg_right (hu y) (hl y)) x
  rw [diffuse_constant] at hh
  linarith only [hh,diffuse_fgrad hr f x,sq_nonneg (diffuse r f x)]

variable {g h t r : ℝ} {n : ℕ}

theorem skellam_cut (hh : 5000 ≤ h) (ht : h^2/50 ≤ t) :
    skellam t 0 * h ≤ 201/100 := by
  have hp : 250000 ≤ t := by nlinarith
  have hz : h ≤ 71/10 * Real.sqrt t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    linarith only [ht,hp]
  linarith only [(central_band hp).2,mul_le_mul_of_nonneg_left hz (skellam_nn (by linarith : 0 ≤ t) 0)]

theorem Sparse.dilution (hh : 5000 ≤ h) (ht : h^2/50 ≤ t) (hn : n ≤ L+3) (hk : 8*h ≤ n)
    {f : Landscape L} (hf : ∀ x, 0 ≤ f x) (hs : Sparse n f (h^3/10^6)) (x : Site L) :
    diffuse t f x ≤ 1/100000 := by
  have hp : 0 < h := by linarith
  have hz : 0 < t := lt_of_lt_of_le (by positivity) ht
  have ha := hs.smooth hn (by positivity) hz hf x
  have he : (1+n*skellam t 0)*h ≤ (214/100:ℝ)*n := by
    linarith only [hk,mul_le_mul_of_nonneg_left (skellam_cut hh ht)
      (Nat.cast_nonneg (α := ℝ) n),hp]
  have hnn : 0 < (n:ℝ) := by linarith
  have hd := pow_le_pow_left₀ (mul_nonneg
    (add_nonneg zero_le_one (mul_nonneg hnn.le (skellam_nn hz.le _))) hp.le) he 3
  apply le_of_mul_le_mul_left _ (pow_pos hnn 3)
  linarith only [ha,hd,pow_pos hnn 3]

theorem diffuse_nn {f : Landscape L} (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) (x : Site L) :
    0 ≤ diffuse t f x :=
  sum_nonneg fun _ _ => mul_nonneg (walk_nonneg ht _ _) (hf _)

def smoothCost (L N : ℕ) (g : ℝ) := 4/5 * (g * rho L N)

theorem Sparse.mild (s : Scale L N g h) (hr : h^2/25 ≤ r) (hn : n ≤ L+3) (hk : 8*h ≤ n)
    {f : Landscape L} (hf : ∀ x, 0 ≤ f x) (hs : Sparse n f (h^3/10^6)) :
    Mild N g (diffuse r f) (smoothCost L N g) := by
  have hu := mul_pos s.coupling s.ρ
  have h0 : 0 ≤ r := le_trans (by positivity) hr
  have hx : h^2/50 ≤ r/2 := by linarith
  have hp := hs.dilution s.size (by linarith : h^2/50 ≤ r) hn hk hf
  have hg (x) : 8*fgrad (diffuse r f) x ≤ smoothCost L N g / 200 * diffuse r f x := by
    have he := diffuse_fine (half_pos (show 0 < r by nlinarith [s.size])).le
      (diffuse_nn hf (show 0 ≤ r/2 by positivity)) (hs.dilution s.size hx hn hk hf) x
    rw [← diffuse_add,add_halves] at he
    unfold smoothCost
    linarith only [mul_le_mul_of_nonneg_left he hu.le, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx hu.le) (fgrad_pos (diffuse r f) x),
      congrArg (fun t => t*fgrad (diffuse r f) x) s.identity]
  refine ⟨diffuse_nn hf h0,fun x => by linarith only [hp x],?_,?_⟩
  · intro x
    have hh := hg x
    unfold smoothCost at *
    linarith only [hh,hu,mul_le_mul_of_nonneg_left (hp x) hu.le]
  · simpa only [← mul_sum] using sum_le_sum (s := univ) fun x _ => hg x

end BH

end

/-!
## A padded path estimate with a localized trace remainder
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def pad (r : ℝ) (C : Orb L) := walk L r * C * walk L r

def rowLoad (c : ℝ) (C : Orb L) : Landscape L := fun x => c * ∑ y, C x y

theorem row_pad (r c : ℝ) (C : Orb L) :
    rowLoad c (pad r C) = diffuse r (rowLoad c C) := by
  ext x
  simp only [rowLoad,pad,diffuse,Matrix.mulVec,dotProduct,Matrix.mul_apply]
  rw [sum_comm]
  simp only [← Finset.mul_sum,walk_row,mul_one]
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem col_pad (r c : ℝ) (C : Orb L) (y : Site L) :
    c * ∑ x, pad r C x y = diffuse r (rowLoad c Cᵀ) y := by
  have hh : (pad r C)ᵀ = pad r Cᵀ := by
    have he : (walk L r)ᵀ = walk L r := Matrix.ext fun x y => walk_symm r y x
    rw [pad,pad,transpose_mul,transpose_mul,he,Matrix.mul_assoc]
  rw [← row_pad,← hh]
  rfl

theorem row_nonneg {c : ℝ} (hc : 0 ≤ c) {C : Orb L} (ha : ∀ x y, 0 ≤ C x y)
    (x : Site L) : 0 ≤ rowLoad c C x := mul_nonneg hc (sum_nonneg fun _ _ => ha _ _)

theorem row_has_pos {c : ℝ} (hc : 0 < c) {C : Orb L} (ha : ∀ x y, 0 ≤ C x y)
    {x y} (hp : 0 < C x y) : 0 < rowLoad c C x :=
  mul_pos hc (sum_pos' (fun _ _ => ha _ _) ⟨y,mem_univ _,hp⟩)

theorem pad_nonneg {r : ℝ} (hr : 0 ≤ r) {C : Orb L} (ha : ∀ x y, 0 ≤ C x y)
    (x y : Site L) : 0 ≤ pad r C x y := by
  simp only [pad,Matrix.mul_apply]
  exact sum_nonneg fun _ _ => mul_nonneg (sum_nonneg fun _ _ =>
    mul_nonneg (walk_nonneg hr _ _) (ha _ _)) (walk_nonneg hr _ _)

theorem pad_bound {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) {C : Orb L}
    (ha : ∀ x y, 0 ≤ C x y) (f : Landscape L)
    (he : ∀ x y, 0 < C x y → ∀ u, walk L r u x ≤ f u) (x y : Site L) :
    c * pad r C x y ≤ f x * diffuse r (rowLoad c Cᵀ) y := by
  have h (z : Site L) : (walk L r * C) x z ≤ f x * ∑ u, C u z := by
    rw [Matrix.mul_apply,mul_sum]
    apply sum_le_sum
    intro u _
    rcases (ha u z).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_right (he _ _ h _) h.le
  rw [pad,Matrix.mul_apply,diffuse,Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro z _
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h _) (walk_nonneg hr _ _)) hc)
  simp only [rowLoad,transpose_apply,walk_symm r z y]
  exact le_of_eq (by ring)

variable {g h t r β : ℝ} {n : ℕ}

theorem Scale.paddedCore (s : Scale L N g h)
    (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β) (ht : 0 ≤ t) (ht' : 2*t ≤ β)
    (hr : h^2/25 ≤ r) (hn : n ≤ L+3) (hk : 8*h ≤ n)
    (C : Orb L) (ha : ∀ x y, 0 ≤ C x y)
    (hc : Sparse n (rowLoad (Real.exp (t*slabEnergy L N g)) C) (h^3/10^6))
    (hd : Sparse n (rowLoad (Real.exp (t*slabEnergy L N g)) Cᵀ) (h^3/10^6))
    (f : Landscape L) (hf : ∀ x, 0 ≤ f x)
    (he : ∀ x y, pad r C x y ≤ f x * ∑ z, pad r C z y) :
    pathTest N g β t (pad r C) ≤ sectorZ L N g β *
      Real.exp (1031/1000 * (rho L N * ∑ x, rowLoad (Real.exp (t*slabEnergy L N g)) C x) +
        4 + 2*Real.exp (-2000)*∑ x, f x) := by
  let c := Real.exp (t*slabEnergy L N g)
  have hp : 0 < c := Real.exp_pos _
  have hu := mul_pos s.coupling s.ρ
  have hz : 0 < r := lt_of_lt_of_le (div_pos (pow_pos s.pos 2) (by norm_num)) hr
  have h₀ : 1000 ≤ β * smoothCost L N g := by
    rw [smoothCost]
    linarith only [mul_le_mul_of_nonneg_right hb hu.le,s.identity]
  have hh (x y) : 0 ≤ Cᵀ x y := ha _ _
  have hu₁ := row_nonneg hp.le ha
  have hu₂ := row_nonneg hp.le hh
  have h₁ := hc.mild s hr hn hk hu₁
  have h₂ := hd.mild s hr hn hk hu₂
  have h₃ := (diffuse_sum r (rowLoad c C)).le
  have h₄ : ∑ x, diffuse r (rowLoad c Cᵀ) x ≤ ∑ x, rowLoad c C x := by
    rw [diffuse_sum]
    simp only [rowLoad,transpose_apply,← Finset.mul_sum]
    rw [sum_comm]
  by_cases hm : ∃ x y, 0 < C x y
  · obtain ⟨x,y,hxy⟩ := hm
    have hv := diffuse_strict hz hu₁ (row_has_pos hp ha hxy)
    have hw := diffuse_strict hz hu₂ (row_has_pos hp hh (x := y) (y := x) hxy)
    exact s.slab_bound hl hb ht ht' h₁ h₂ h₀ hv hw _ (pad_nonneg hz.le ha)
      (fun i => (congrFun (row_pad r c C) i).le) (fun i => (col_pad r c C i).le)
      f hf (by
        intro i j
        rw [← col_pad,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (he i j) hp.le) h₃ h₄
  have hr₀ : contraction (0 : Orb L) := by
    intro v
    simp only [Matrix.zero_mulVec,Pi.zero_apply,sq,zero_mul,sum_const_zero]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  have hq := s.path_bound hl hb ht ht' h₁ h₂ h₀ hr₀ h₃ h₄
  have heq : C = 0 := Matrix.ext fun x y => le_antisymm (not_lt.mp (fun h => hm ⟨x,y,h⟩)) (ha x y)
  simp only [scaledKernel,mul_zero,zero_mul,smul_zero,hsq_sum,Matrix.zero_apply,
    sq,sum_const_zero,add_zero] at hq
  rw [show pad r C = 0 by rw [heq,pad,mul_zero,zero_mul]]
  apply hq.trans
  apply mul_le_mul_of_nonneg_left _ (sector_pos _ _ _ _).le
  apply Real.exp_le_exp.mpr
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _))

theorem Scale.padded (s : Scale L N g h)
    (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β) (ht : 0 ≤ t) (ht' : 2*t ≤ β)
    (hr : h^2/25 ≤ r) (hn : n ≤ L+3) (hk : 8*h ≤ n)
    (C : Orb L) (ha : ∀ x y, 0 ≤ C x y)
    (hc : Sparse n (rowLoad (Real.exp (t*slabEnergy L N g)) C) (h^3/10^6))
    (hd : Sparse n (rowLoad (Real.exp (t*slabEnergy L N g)) Cᵀ) (h^3/10^6))
    (f : Landscape L) (hf : ∀ x, 0 ≤ f x)
    (he : ∀ x y, 0 < C x y → ∀ u, walk L r u x ≤ f u) :
    pathTest N g β t (pad r C) ≤ sectorZ L N g β *
      Real.exp (1031/1000 * (rho L N * ∑ x, rowLoad (Real.exp (t*slabEnergy L N g)) C x) +
        4 + 2*Real.exp (-2000)*∑ x, f x) := by
  apply s.paddedCore hl hb ht ht' hr hn hk C ha hc hd f hf
  intro i j
  have hh := pad_bound (c := 1) zero_le_one ((by positivity : 0 ≤ h^2/25).trans hr) ha f he i j
  rwa [← col_pad,one_mul,one_mul] at hh

def covered (m : ℕ) (I : Finset (Site L)) (x : Site L) :=
  ∃ a ∈ I, ∃ u ∈ cube L m, x = a+u

def shades (m : ℕ) (r : ℝ) (I : Finset (Site L)) : Landscape L :=
  fun z => ∑ a ∈ I, screen m r (a-z)

variable {r h : ℝ} {m : ℕ} {I : Finset (Site L)}

theorem shades_nn (hr : 0 < r) (z : Site L) : 0 ≤ shades m r I z :=
  sum_nonneg fun _ _ => screen_nn _ hr _

theorem covered.shades_ge {x : Site L} (hx : covered m I x) (hr : 0 < r) (z : Site L) :
    walk L r z x ≤ shades m r I z := by
  obtain ⟨a,ha,u,hu,rfl⟩ := hx
  exact (screen_max hr hu z a).trans
    (single_le_sum (f := fun y => screen m r (y-z)) (fun _ _ => screen_nn m hr _) ha)

theorem shades_sum (hh : 5000 ≤ h) (hr : h^2/25 ≤ r) (hm : m ≤ 100*h) :
    2*Real.exp (-2000)*(∑ z, shades m r I z) ≤ I.card/10^20 := by
  have hp : 0 < h := by linarith
  have hz : 0 < r := lt_of_lt_of_le (by positivity) hr
  have he : 1+m*skellam r 0 ≤ 202 := by
    linarith only [skellam_cut hh (by linarith : h^2/50 ≤ r),
      mul_le_mul_of_nonneg_right hm (skellam_nn hz.le 0)]
  have h₁ : ∑ z, shades m r I z ≤ I.card*202^3 := by
    unfold shades
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro a _
    rw [show ∑ z, screen m r (a-z) = _ from Equiv.sum_comp (Equiv.subLeft a) (screen m r)]
    exact (screen_sum L m hz).trans (pow_le_pow_left₀
      (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (skellam_nn hz.le 0))) he _)
  have h₂ : Real.exp (-2000) ≤ 1/10^30 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    apply le_trans _ (Real.exp_le_exp.mpr (by norm_num : ((100:ℕ):ℝ) ≤ 2000))
    exact le_trans (by norm_num) (exp_nat_lower 100)
  linarith only [mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-2000)).le,
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) I.card),
    Nat.cast_nonneg (α := ℝ) I.card]

end BH

end

/-!
## Equilibrium exponential tests at a sharp time
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

variable {g h β : ℝ} {m n : ℕ} {I : Finset (Site L)}

theorem Sparse.adjust {q : Landscape L} (hq : ∀ x, 0 ≤ q x) {a : ℝ}
    (ha' : a ≤ 1089/1000) {A : ℝ} (hs : Sparse n q (9*A/10)) :
    Sparse n (fun x => a*q x) A := by
  intro x
  rw [← mul_sum]
  have hv := sum_nonneg (s := cube L n) fun u _ => hq (x+u)
  linarith only [hs x,hv,mul_le_mul_of_nonneg_right ha' hv]

theorem Scale.cost_pin (s : Scale L N g h) :
    Real.exp ((h^2/25+h^2/25)*slabEnergy L N g) ≤ 1089/1000 := by
  rw [slabEnergy,show (h^2/25+h^2/25)*(101/100*(g*rho L N)) = 101/1250 by
    linarith only [s.identity]]
  exact le_trans (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) (by norm_num)

theorem row_diag (c : ℝ) (q : Landscape L) :
    rowLoad c (diagonal q) = fun x => c*q x := by
  ext x
  simp [rowLoad,diagonal_apply]

theorem Scale.static_test (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (hn : n ≤ L+3) (hk : 8*h ≤ n) (hm : m ≤ 100*h)
    {q : Landscape L} (hq : ∀ x, 0 ≤ q x)
    (hs : Sparse n q (9*(h^3/10^6)/10)) (hsu : ∀ x, 0 < q x → covered m I x) :
    testAvg (N := N) g β 0 (prodW (fun x => 1+q x)) ≤
      Real.exp (1123/1000 * (rho L N * ∑ x, q x) + 4 + I.card/10^20) := by
  let r := h^2/25
  let a := Real.exp ((r+r)*slabEnergy L N g)
  have hhp := s.pos
  have hr : 0 < r := by unfold r; positivity
  have ht : 2*(r+r) ≤ β := by unfold r; linarith only [hb,sq_nonneg h]
  have hh : Sparse n (rowLoad a (diagonal q)) (h^3/10^6) := by
    rw [row_diag]
    exact hs.adjust hq s.cost_pin
  have ha (x y : Site L) : 0 ≤ diagonal q x y := by
    rw [diagonal_apply]
    split
    exact hq x
    exact le_rfl
  have he (x y : Site L) (hy : 0 < diagonal q x y) (u : Site L) :
      walk L r u x ≤ shades m r I u := by
    rw [diagonal_apply] at hy
    split at hy
    · exact (hsu x hy).shades_ge hr _
    · exact (lt_irrefl _ hy).elim
  have hr' : h^2/25 ≤ r := le_rfl
  have hx := s.padded hl hb (add_nonneg hr.le hr.le) ht hr' hn hk (diagonal q) ha hh
    (by rw [diagonal_transpose]; exact hh) _ (shades_nn hr) he
  rw [row_diag,← mul_sum] at hx
  apply le_of_mul_le_mul_left _ (sector_pos L N g β)
  apply (pin_moment N s.coupling.le hr hr (by linarith) hq).trans
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ (sector_pos L N g β).le
  apply Real.exp_le_exp.mpr
  have hv := mul_nonneg s.ρ.le (sum_nonneg (s := univ) fun x _ => hq x)
  unfold r
  linarith only [shades_sum (I := I) s.size hr' hm,hv,mul_le_mul_of_nonneg_right s.cost_pin hv]

def excessField (p : Landscape L) (x : Site L) := Real.exp (p x) - 1

def laplace (N : ℕ) (g β : ℝ) (p : Landscape L) :=
  testAvg (N := N) g β 0 (fun m => Real.exp (countW p m))

theorem laplace_test (N : ℕ) (g β : ℝ) (p : Landscape L) :
    laplace N g β p = testAvg (N := N) g β 0 (prodW (fun x => 1+excessField p x)) := by
  unfold excessField
  rw [show (fun x => 1+(Real.exp (p x)-1)) = (fun x => Real.exp (p x)) from
    funext fun _ => by ring,laplace]
  exact congrArg (testAvg g β 0) (funext fun m => (prodW_exp p m).symm)

theorem laplace_tail (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β) (p : Landscape L) (K : ℝ) :
    canonicalProb (N := N) g β⁻¹ (fun m => K ≤ countW p m) ≤
      Real.exp (-K) * laplace N g β p := by
  rw [laplace,testAvg_diag,canonicalProb,← ext_state L N g hb,Finset.mul_sum]
  apply sum_le_sum
  intro m _
  rw [mul_left_comm,← Real.exp_add]
  have hp := Gibbs_pos_diag g hb.le (0 : Landscape L) m
  split_ifs with h
  · exact le_mul_of_one_le_right hp (Real.one_le_exp_iff.mpr (by linarith))
  exact mul_nonneg hp (Real.exp_pos _).le

theorem excess_nn {p : Landscape L} (hp : ∀ x, 0 ≤ p x) (x) : 0 ≤ excessField p x :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hp _))

theorem excess_le (p : Landscape L) (x : Site L) :
    excessField p x ≤ p x * Real.exp (p x) := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-p x)) (Real.exp_pos (p x)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
  unfold excessField
  linarith only [hh]

theorem Scale.static_exp {g h β : ℝ} {m n : ℕ} {I : Finset (Site L)}
    (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (hn : n ≤ L+3) (hk : 8*h ≤ n) (hm : m ≤ 100*h)
    {p : Landscape L} (hp : ∀ x, 0 ≤ p x)
    (hs : Sparse n (excessField p) (9*(h^3/10^6)/10))
    (hsu : ∀ x, 0 < p x → covered m I x) :
    laplace N g β p ≤
      Real.exp (1123/1000 * (rho L N * ∑ x, excessField p x) + 4 + I.card/10^20) := by
  rw [laplace_test]
  exact s.static_test hl hb hn hk hm (excess_nn hp) hs (fun x hx =>
    hsu x (Real.one_lt_exp_iff.mp (sub_pos.mp hx)))

end BH

end

/-!
## Integrating one-time tests without an independence hypothesis
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem exp_tangent (a b : ℝ) : Real.exp b * (a-b+1) ≤ Real.exp a := by
  have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
  rwa [← Real.exp_add,add_sub_cancel] at hu

theorem weighted_exp_lower {ι : Type} [Fintype ι] (w X : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (K : ℝ) (he : K * (∑ i, w i) ≤ ∑ i, w i*X i) :
    Real.exp K * (∑ i, w i) ≤ ∑ i, w i * Real.exp (X i) := by
  have hs := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (exp_tangent (X i) K) (hw i)
  simp only [mul_left_comm (w _) (Real.exp K),mul_add,mul_one,mul_sub,
    sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum] at hs
  apply le_trans _ hs
  linarith only [mul_le_mul_of_nonneg_left he (Real.exp_pos K).le]

theorem weighted_exp {ι Ω : Type} [Fintype ι] [Fintype Ω]
    (p : Ω → ℝ) (w : ι → ℝ) (X : ι → Ω → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i)
    {M : ℝ} (hm : ∀ i, ∑ a, Real.exp (X i a)*p a ≤ M)
    (E : Ω → Prop) (K : ℝ) (he : ∀ a, E a → K * (∑ i, w i) ≤ ∑ i, w i*X i a) :
    (∑ a, if E a then p a else 0) ≤ Real.exp (-K)*M := by
  rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _)]
  apply le_of_mul_le_mul_left _ hs
  rw [Finset.sum_mul (a := Real.exp K),mul_sum]
  have hh (a) :
      (∑ i, w i) * ((if E a then p a else 0) * Real.exp K) ≤
        ∑ i, w i * (Real.exp (X i a)*p a) := by
    split_ifs with h
    · rw [mul_comm (p a),← mul_assoc,mul_comm _ (Real.exp K)]
      simp only [← mul_assoc,← sum_mul]
      exact mul_le_mul_of_nonneg_right (weighted_exp_lower w (fun i => X i a) hw K (he a h)) (hp a)
    rw [zero_mul,mul_zero]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg (Real.exp_pos _).le (hp a))
  apply (sum_le_sum (s := univ) fun a _ => hh a).trans
  rw [sum_comm,sum_mul]
  simp only [← mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (hw i)

def Dominated {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (Y : Ω → Fock L N) (g β c : ℝ) : Prop :=
  ∀ F : Fock L N → ℝ, (∀ m, 0 ≤ F m) →
    (∑ a, F (Y a) * p a) ≤ c * testAvg g β 0 F

theorem cut_dom (L N : ℕ) {g β r : ℝ} (hg : 0 ≤ g) (hr : 0 < r) (hb : r ≤ β)
    {c : ℝ} (hc : 1 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ i : MomentPair n,
      Dominated ((runFilm L hg hr.le n).massAt (bare L N g (β-r)))
        (fun a => pack (seen L i a)) g β (c*sectorZ L N g β) := by
  filter_upwards [read_control L N hg hr hb hc] with n hn
  intro i F hF
  rw [mul_assoc]
  exact hn i F hF

theorem integrated_tail {Ω ι : Type} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (Y : ι → Ω → Fock L N) (hp : ∀ a, 0 ≤ p a)
    {g β c : ℝ} (hc : 0 ≤ c) (hd : ∀ i, Dominated p (Y i) g β c)
    (F : ι → Landscape L) (U w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i)
    {A : ℝ} (hm : ∀ i, laplace N g β (F i) ≤ Real.exp (U i + A))
    (E : Ω → Prop) (K : ℝ)
    (he : ∀ a, E a → K * (∑ i, w i) + (∑ i, w i*U i) ≤
      ∑ i, w i * countW (F i) (Y i a)) :
    (∑ a, if E a then p a else 0) ≤ c * Real.exp (A-K) := by
  rw [sub_eq_add_neg,Real.exp_add,mul_comm (Real.exp A),← mul_assoc,mul_comm c,mul_assoc]
  refine weighted_exp p w (fun i a => countW (F i) (Y i a) - U i) hp hw hs ?_ E K ?_
  · intro i
    have hx := (hd i (fun m => Real.exp (countW (F i) m))
      (fun _ => (Real.exp_pos _).le)).trans (mul_le_mul_of_nonneg_left (hm i) hc)
    simp only [Real.exp_sub,div_mul_eq_mul_div,← Finset.sum_div]
    rw [div_le_iff₀ (Real.exp_pos _)]
    rw [Real.exp_add,mul_comm (Real.exp (U i)),← mul_assoc] at hx
    exact hx
  intro a ha
  simp only [mul_sub,sum_sub_distrib]
  linarith only [he a ha]

end BH

end

/-!
## Time-dependent Laplace parameters and the exponential remainder
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def slackFactor (h : ℝ) := Real.exp (Real.log h / 16)

variable {h : ℝ}

theorem exp27 (n : ℕ) : (27/10)^n ≤ Real.exp n := by
  rw [← mul_one (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _

theorem exp_half_integer (n : ℕ) : (27/10)^n * (3/2) ≤ Real.exp (n+1/2) := by
  rw [Real.exp_add]
  exact mul_le_mul (exp27 n) (by linarith only [Real.add_one_le_exp (1/2)]) (by norm_num)
    (Real.exp_pos _).le

theorem log_scale (hh : 5000 ≤ h) : 8 ≤ Real.log h := by
  rw [Real.le_log_iff_exp_le (by linarith),
    show (8:ℝ) = (8:ℕ)*1 by norm_num,Real.exp_nat_mul]
  linarith only [hh,pow_le_pow_left₀ (Real.exp_pos _).le
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 28/10) 8]

theorem slack_sqrt (hh : 5000 ≤ h) : 29 * slackFactor h ≤ Real.sqrt h := by
  have ht := exp_half_integer 3
  norm_num at ht
  have hv : 29 ≤ Real.exp (Real.log h/2-Real.log h/16) := by
    apply le_trans _ (Real.exp_le_exp.mpr
      (by linarith only [log_scale hh] : 7/2 ≤ Real.log h/2-Real.log h/16))
    linarith only [ht]
  rw [Real.exp_sub] at hv
  rw [slackFactor,← le_div_iff₀ (Real.exp_pos _),← Real.exp_log (show 0 < h by linarith)]
  rw [Real.log_exp,← Real.exp_half]
  exact hv

theorem log_slack (hh : 5000 ≤ h) : 180*Real.log h * slackFactor h ≤ h := by
  have ha := log_scale hh
  have ht := exp_half_integer 7
  norm_num at ht
  let a := Real.log h
  have hv : 180*a ≤ Real.exp (a - a/16) := by
    rw [show a-a/16 = 7/2+4+(15/16)*(a-8) by ring,Real.exp_add]
    have hw : 1500 ≤ Real.exp (7/2+4) := by
      rw [show (7:ℝ)/2+4 = 15/2 by norm_num]
      linarith only [ht]
    change 8 ≤ a at ha
    linarith only [ha,mul_le_mul_of_nonneg_right hw (Real.exp_pos (15/16*(a-8))).le,
      Real.add_one_le_exp (15/16*(a-8))]
  unfold a at hv
  rw [Real.exp_sub,Real.exp_log (by linarith),le_div_iff₀ (Real.exp_pos _)] at hv
  exact hv

theorem exp_chord {x u q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hx : x ≤ q*u) : Real.exp x ≤ 1 + q * Real.exp u := by
  have hh := convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ 0) hq
    (sub_nonneg.mpr hq') (show q+(1-q) = 1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at hh
  exact (Real.exp_le_exp.mpr hx).trans (by linarith only [hh,hq])

def tariff (h u : ℝ) := 16*u + 8192/h^2

def intensity (h u : ℝ) := Real.log h / tariff h u

def chordError (h u : ℝ) := 16*u/tariff h u * slackFactor h

variable {h u : ℝ}

theorem tariff_pos (hh : 5000 ≤ h) (hu : 0 ≤ u) : 0 < tariff h u := by
  have hp : 0 < h := by linarith
  unfold tariff
  positivity

theorem intensity_pos (hh : 5000 ≤ h) (hu : 0 ≤ u) : 0 < intensity h u :=
  div_pos (by linarith only [log_scale hh]) (tariff_pos hh hu)

theorem intensity_mass (hh : 5000 ≤ h) (hu : 0 ≤ u) :
    intensity h u * slackFactor h ≤ 9*(h^3/10^6)/10 := by
  have hp : 0 < h := by linarith
  have hz : 8192/h^2 ≤ tariff h u := le_add_of_nonneg_left (by positivity)
  rw [intensity,div_mul_eq_mul_div,div_le_iff₀ (tariff_pos hh hu)]
  have he : 9*(h^3/10^6)/10 * (8192/h^2) = (9*8192)/(10*10^6)*h := by field_simp
  linarith only [log_slack hh,he,mul_le_mul_of_nonneg_left hz
    (show 0 ≤ 9*(h^3/10^6)/10 by positivity),hp]

theorem chord_limits (hh : 5000 ≤ h) (hu : 0 ≤ u) :
    0 ≤ chordError h u ∧ chordError h u ≤ slackFactor h ∧
    chordError h u ≤ u*h^2/512 * slackFactor h := by
  have hp : 0 < h := by linarith
  have ht := tariff_pos hh hu
  have hv := Real.exp_pos (Real.log h / 16)
  unfold chordError slackFactor
  refine ⟨by positivity,mul_le_of_le_one_left hv.le ((div_le_one ht).mpr
    (le_add_of_nonneg_right (by positivity))),mul_le_mul_of_nonneg_right ?_ hv.le⟩
  rw [div_le_iff₀ ht,tariff]
  have he : u*h^2/512*(8192/h^2) = 16*u := by field_simp; ring
  linarith only [he,show 0 ≤ u*h^2/512*(16*u) by positivity]

theorem scaled_exp (hh : 5000 ≤ h) (hu : 0 ≤ u) {x : ℝ} (hx : x ≤ u) :
    Real.exp (intensity h u * x) ≤ slackFactor h ∧
      Real.exp (intensity h u * x) ≤ 1 + chordError h u := by
  have hh' := log_scale hh
  have ht := tariff_pos hh hu
  have hq : 16*u/tariff h u ≤ 1 :=
    (div_le_one ht).mpr (le_add_of_nonneg_right (by positivity))
  have hs : intensity h u * x ≤ 16*u/tariff h u * (Real.log h/16) := by
    apply (mul_le_mul_of_nonneg_left hx (intensity_pos hh hu).le).trans
    exact le_of_eq (by unfold intensity; ring)
  exact ⟨Real.exp_le_exp.mpr (hs.trans (mul_le_of_le_one_left (by linarith) hq)),
    exp_chord (by positivity) hq hs⟩

def taxed (h u : ℝ) (F : Landscape L) : Landscape L := fun x => intensity h u * F x

theorem Sparse.tax {h u : ℝ} (hh : 5000 ≤ h) (hu : 0 ≤ u) {n : ℕ}
    {F : Landscape L} (hf : ∀ x, 0 ≤ F x) (hm : ∀ x, F x ≤ u) (hs : Sparse n F 1) :
    Sparse n (excessField (taxed h u F)) (9*(h^3/10^6)/10) := by
  intro y
  have hp := intensity_pos hh hu
  apply le_trans _ (intensity_mass hh hu)
  apply le_trans _ (mul_le_of_le_one_right (show 0 ≤ intensity h u * slackFactor h from
    mul_nonneg hp.le (Real.exp_pos _).le) (hs y))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro z _
  apply (excess_le _ _).trans
  rw [taxed,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (scaled_exp hh hu (hm _)).1 hp.le) (hf _)

theorem tax_sum {h u k : ℝ} (hh : 5000 ≤ h) (hu : 0 ≤ u)
    {F : Landscape L} (hf : ∀ x, 0 ≤ F x) (hm : ∀ x, F x ≤ u) (hs : (∑ x, F x) ≤ k) :
    ∑ x, excessField (taxed h u F) x ≤ intensity h u * (1+chordError h u) * k := by
  have hp := intensity_pos hh hu
  apply le_trans _ (mul_le_mul_of_nonneg_left hs
    (mul_nonneg hp.le (add_nonneg zero_le_one (chord_limits hh hu).1)))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x _
  apply (excess_le _ _).trans
  rw [taxed,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (scaled_exp hh hu (hm _)).2 hp.le) (hf _)

theorem Scale.tax_test {g h β u k : ℝ} {m n : ℕ} {I : Finset (Site L)}
    (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (hn : n ≤ L+3) (hk : 8*h ≤ n) (hm : m ≤ 100*h)
    {F : Landscape L} (hf : ∀ x, 0 ≤ F x) (hu : 0 ≤ u) (hx : ∀ x, F x ≤ u)
    (hs : Sparse n F 1) (hsu : ∀ x, 0 < F x → covered m I x)
    (ht : (∑ x, F x) ≤ k) :
    laplace N g β (taxed h u F) ≤
      Real.exp (1123/1000 * (rho L N * (intensity h u * (1+chordError h u) * k)) +
        (4 + I.card/10^20)) := by
  have hp := intensity_pos s.size hu
  have he := s.static_exp hl hb hn hk hm (fun x => mul_nonneg hp.le (hf _))
    (hs.tax s.size hu hf hx) (fun x hv => hsu x (pos_of_mul_pos_right hv hp.le))
  apply he.trans
  rw [Real.exp_le_exp,add_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (tax_sum s.size hu hf hx ht) s.ρ.le) (by positivity)) _

end BH

end

/-!
## A simultaneous exponential bound for integrated occupation probes
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem taxed_count (h u : ℝ) (F : Landscape L) (m : Fock L N) :
    countW (taxed h u F) m = intensity h u * countW F m := by
  rw [countW,countW,mul_sum]
  exact sum_congr rfl fun x _ => mul_assoc _ _ _

theorem tariff_mul {h u : ℝ} (hh : 5000 ≤ h) (hu : 0 ≤ u) :
    tariff h u * intensity h u = Real.log h :=
  mul_div_cancel₀ _ (tariff_pos hh hu).ne'

def integralPrice {ι : Type} [Fintype ι] (δ u : ι → ℝ) (h : ℝ) :=
  ∑ i, δ i * tariff h (u i)

def integralMean {ι : Type} [Fintype ι] (δ u : ι → ℝ) (h : ℝ) :=
  ∑ i, δ i * (1+chordError h (u i))

def integralObs {ι : Type} [Fintype ι] (δ : ι → ℝ) (F : ι → Landscape L)
    (Y : ι → Fock L N) := ∑ i, δ i * countW (F i) (Y i)

variable {ι : Type} [Fintype ι] {h g : ℝ}

theorem tariff_payment (s : Scale L N g h) (δ u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (F : ι → Landscape L) (Y : ι → Fock L N) (K k : ℝ)
    (he : (g*K*integralPrice δ u h + 1123/1000*(g*rho L N)*integralMean δ u h)*k ≤
      g*integralObs δ F Y) :
    K*Real.log h*k * (∑ i, δ i * tariff h (u i)) +
      (∑ i, δ i * tariff h (u i) * (1123/1000 * (rho L N *
        (intensity h (u i) * (1+chordError h (u i)) * k)))) ≤
      ∑ i, δ i * tariff h (u i) * countW (taxed h (u i) (F i)) (Y i) := by
  have hp := Real.log_pos (by linarith only [s.size] : 1 < h)
  have hx (i : ι) : δ i * tariff h (u i) * (1123/1000 * (rho L N *
      (intensity h (u i) * (1+chordError h (u i)) * k))) =
        (1123/1000*rho L N*Real.log h*k) * (δ i*(1+chordError h (u i))) := by
    conv_rhs => rw [← tariff_mul s.size (hu i)]
    ring
  have hy (i : ι) : δ i * tariff h (u i) * countW (taxed h (u i) (F i)) (Y i) =
      Real.log h * (δ i * countW (F i) (Y i)) := by
    rw [taxed_count,← tariff_mul s.size (hu i)]
    ring
  simp only [hx,hy,← mul_sum]
  apply le_of_mul_le_mul_left _ s.coupling
  unfold integralPrice integralMean integralObs at he
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

theorem Scale.integrated {g h β c K k : ℝ} {m n : ℕ} {I : Finset (Site L)}
    {ι Ω : Type} [Fintype ι] [Nonempty ι] [Fintype Ω]
    (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (hn : n ≤ L+3) (hk : 8*h ≤ n) (hm : m ≤ 100*h)
    (p : Ω → ℝ) (Y : ι → Ω → Fock L N) (hp : ∀ a, 0 ≤ p a)
    (hc : 0 ≤ c) (hd : ∀ i, Dominated p (Y i) g β c)
    (δ u : ι → ℝ) (hδ : ∀ i, 0 < δ i) (hu : ∀ i, 0 ≤ u i)
    (F : ι → Landscape L)
    (hf : ∀ i x, 0 ≤ F i x) (hx : ∀ i x, F i x ≤ u i)
    (hs : ∀ i, Sparse n (F i) 1) (hsu : ∀ i x, 0 < F i x → covered m I x)
    (ht : ∀ i, (∑ x, F i x) ≤ k)
    (E : Ω → Prop)
    (he : ∀ a, E a → (g*K*integralPrice δ u h + 1123/1000*(g*rho L N)*integralMean δ u h)*k ≤
      g*integralObs δ F (fun i => Y i a)) :
    (∑ a, if E a then p a else 0) ≤ c * Real.exp (4 + I.card/10^20 - K*Real.log h*k) := by
  have hw (i : ι) := mul_pos (hδ i) (tariff_pos s.size (hu i))
  exact integrated_tail p Y hp hc hd (fun i => taxed h (u i) (F i))
    (fun i => 1123/1000 * (rho L N * (intensity h (u i) * (1+chordError h (u i)) * k)))
    (fun i => δ i * tariff h (u i)) (fun i => (hw i).le)
    (sum_pos (fun i _ => hw i) univ_nonempty)
    (fun i => s.tax_test hl hb hn hk hm (hf i) (hu i) (hx i) (hs i) (hsu i) (ht i)) E _
    (fun a ha => tariff_payment s δ u hu F _ _ _ (he a ha))

end BH

end

/-!
## Two endpoints, the return envelope and uniform quadrature costs
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

variable {δ h : ℝ} {n : ℕ}

def markTime (δ : ℝ) (i : MomentPair n) : ℝ :=
  min (instant i * δ) ((n-instant i:ℕ)*δ)

def returnCap (δ : ℝ) (i : MomentPair n) := 16 * transient (markTime δ i)

theorem markTime_nn (hd : 0 ≤ δ) (i : MomentPair n) : 0 ≤ markTime δ i := by
  unfold markTime
  positivity

theorem returnCap_pos (hd : 0 ≤ δ) (i : MomentPair n) : 0 < returnCap δ i :=
  mul_pos (by norm_num) (transient_pos (markTime_nn hd i))

theorem double_clock (hd : 0 ≤ δ) (n : ℕ) (f : ℝ → ℝ) (hf : ∀ v, 0 ≤ v → 0 ≤ f v)
    (hm : AntitoneOn f (Set.Ici 0)) :
    ∑ i : MomentPair n, δ/2 * f (markTime δ i) ≤ 2 * ∑ i : Fin n, δ * f (i.val*δ) := by
  let q (j : ℕ) := δ * f (j*δ)
  have hq : Antitone q := by
    intro i j hi
    exact mul_le_mul_of_nonneg_left (hm (by simp; positivity) (by simp; positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd)) hd
  have hv (i : MomentPair n) : δ/2*f (markTime δ i) ≤ (q (instant i)+q (n-instant i))/2 := by
    have he (j : ℕ) : 0 ≤ q j := mul_nonneg hd (hf _ (by positivity))
    unfold markTime
    rcases le_total ((instant i:ℝ)*δ) (((n-instant i:ℕ):ℝ)*δ) with h|h
    · rw [min_eq_left h,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (he _)) (by norm_num)
    · rw [min_eq_right h,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (he _)) (by norm_num)
  apply (sum_le_sum (s := univ) fun i _ => hv i).trans
  rw [← sum_div,sum_add_distrib,reflected_quadrature,add_self_div_two]
  exact mesh_quadrature _ hq

theorem double_transient (hd : 0 ≤ δ) (hd' : δ ≤ 1/4) (n : ℕ)
    {u : ℝ} (hu : 0 ≤ u) :
    ∑ i : MomentPair n, δ/2 * transient (u+markTime δ i) ≤ 2 * (3/Real.sqrt (1+u)) := by
  apply (double_clock hd n (fun v => transient (u+v))
    (fun v hv => (transient_pos (add_nonneg hu hv)).le)
    (fun _ hx _ _ h => transient_anti (add_nonneg hu hx) (add_le_add_right h _))).trans
  exact mul_le_mul_of_nonneg_left (transient_grid hu hd hd' n) (by norm_num)

theorem double_early (hd : 0 ≤ δ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∑ i : MomentPair n, δ/2 * early u (markTime δ i) ≤ 2*(u+δ) := by
  have hm : AntitoneOn (early u) (Set.Ici 0) := by
    intro x _ y _ h
    unfold early
    split_ifs <;> linarith
  apply (double_clock hd n (early u) (fun _ _ => by unfold early; split <;> simp) hm).trans
  exact mul_le_mul_of_nonneg_left (early_grid hu hd n) (by norm_num)

theorem clock_mass (δ : ℝ) (n : ℕ) :
    ∑ _i : MomentPair n, δ/2 = n*δ := by
  simp [MomentPair]
  ring

theorem return_grid (hd : 0 ≤ δ) (hd' : δ ≤ 1/4) (n : ℕ) :
    ∑ i : MomentPair n, δ/2 * returnCap δ i ≤ 96 := by
  have h := double_transient hd hd' n (u := 0) le_rfl
  simp only [zero_add,add_zero,Real.sqrt_one,div_one] at h
  simp only [returnCap,mul_left_comm (δ/2) 16,← mul_sum] at *
  linarith only [h]

variable {h δ : ℝ} {n : ℕ}

theorem chord_point (hh : 5000 ≤ h) {v : ℝ} (hv : 0 ≤ v) :
    chordError h (16*transient v) ≤
      slackFactor h * (early (4*h) v + (3*h^2/32)*transient (4*h+v)) := by
  have hp : 0 < h := by linarith
  have hx := transient_pos hv
  have ht := chord_limits hh (by positivity : 0 ≤ 16*transient v)
  have hs : 0 < slackFactor h := Real.exp_pos _
  unfold early
  split_ifs with he
  · apply ht.2.1.trans
    have hz := transient_pos (by positivity : 0 ≤ 4*h+v)
    exact le_mul_of_one_le_right hs.le (le_add_of_nonneg_right (by positivity))
  · rw [zero_add,mul_comm (slackFactor h)]
    apply ht.2.2.trans
    apply mul_le_mul_of_nonneg_right _ hs.le
    linarith only [mul_le_mul_of_nonneg_right
      (transient_double (by positivity) (le_of_not_ge he)) (sq_nonneg h)]

theorem chord_total (hh : 5000 ≤ h) (hd : 0 ≤ δ) (hd' : δ ≤ 1/4) (n : ℕ) :
    ∑ i : MomentPair n, δ/2 * chordError h (returnCap δ i) ≤ h^2*14/1000 := by
  have hp : 0 < h := by linarith
  have hs : 0 < slackFactor h := Real.exp_pos _
  have he := sum_le_sum (s := univ) fun (i : MomentPair n) _ =>
    mul_le_mul_of_nonneg_left (chord_point hh (markTime_nn hd i)) (show 0 ≤ δ/2 by positivity)
  simp only [mul_left_comm (δ/2) (slackFactor h),← mul_sum,mul_add,
    mul_left_comm (δ/2) (3*h^2/32),sum_add_distrib] at he
  rw [← mul_sum]
  apply he.trans
  have ht := double_transient hd hd' n (by positivity : 0 ≤ 4*h)
  have h₀ := double_early hd n (by positivity : 0 ≤ 4*h)
  have h₁ : 70 ≤ Real.sqrt h := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have h₂ : 2*Real.sqrt h ≤ Real.sqrt (1+4*h) := by
    rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt hp.le]
    linarith
  have h₃ : slackFactor h * (3/Real.sqrt (1+4*h)) ≤ 3/58 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [slack_sqrt hh,h₂]
  have h₄ : 2030*slackFactor h ≤ h := by
    linarith only [mul_le_mul_of_nonneg_left (slack_sqrt hh) (Real.sqrt_nonneg h),
      mul_le_mul_of_nonneg_right h₁ hs.le,Real.sq_sqrt hp.le]
  rw [← mul_sum] at h₀ ht
  rw [← mul_add]
  apply (mul_le_mul_of_nonneg_left
    (add_le_add h₀ (mul_le_mul_of_nonneg_left ht (by positivity))) hs.le).trans
  linarith only [mul_le_mul_of_nonneg_right h₄ hp.le,
    mul_le_mul_of_nonneg_left hd' hs.le,mul_le_mul_of_nonneg_right hh hs.le,
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg h),sq_nonneg h]

variable {h g δ d : ℝ} {n : ℕ}

theorem tariff_grid (hp : 0 < h) (hd : 0 ≤ δ) (hd' : δ ≤ 1/4)
    (hn : n*δ = d*h^2) :
    integralPrice (fun _ : MomentPair n => δ/2) (returnCap δ) h ≤ 1536 + 8192*d := by
  simp only [integralPrice,tariff,mul_add,mul_left_comm (δ/2) 16,
    sum_add_distrib]
  rw [← mul_sum,← sum_mul,clock_mass,hn]
  rw [show d*h^2*(8192/h^2) = 8192*d by field_simp]
  linarith only [return_grid hd hd' n]

theorem mean_grid (hh : 5000 ≤ h) (hd : 0 ≤ δ) (hd' : δ ≤ 1/4)
    (hn : n*δ = d*h^2) :
    integralMean (fun _ : MomentPair n => δ/2) (returnCap δ) h ≤ d*h^2+h^2*14/1000 := by
  simp only [integralMean,mul_add,mul_one,sum_add_distrib]
  rw [clock_mass,hn]
  exact add_le_add_right (chord_total hh hd hd' n) _

theorem Scale.arc_rate (s : Scale L N g h) (hd : 0 ≤ δ) (hd' : δ ≤ 1/4)
    (hn : n*δ = d*h^2) :
    g*500*integralPrice (fun _ : MomentPair n => δ/2) (returnCap δ) h +
      1123/1000*(g*rho L N)*integralMean (fun _ : MomentPair n => δ/2) (returnCap δ) h ≤
      119/100*d+28/1000 := by
  have hh : 0 ≤ d := nonneg_of_mul_nonneg_left (hn ▸
    (mul_nonneg (Nat.cast_nonneg n) hd)) (pow_pos s.pos 2)
  have h₁ := tariff_grid s.pos hd hd' hn
  have h₂ := mean_grid s.size hd hd' hn
  have hu := mul_pos s.coupling s.ρ
  linarith only [hh,s.small,mul_le_mul_of_nonneg_right s.small hh,
    mul_le_mul_of_nonneg_left h₁ s.coupling.le,mul_le_mul_of_nonneg_left h₂ hu.le,
    congrArg (fun x => d*x) s.identity,s.identity]

end BH

end

/-!
## Simultaneous contact tails on a quadrature grid
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem Scale.arc_tail {Ω : Type} [Fintype Ω] {g h β δ d c : ℝ} {n k m : ℕ}
    {I : Finset (Site L)} (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (hk : k ≤ L+3) (hk' : 8*h ≤ k) (hm : m ≤ 100*h) (hi : I.Nonempty)
    (hn : 0 < n) (hd : 0 < δ) (hd' : δ ≤ 1/4) (ht : n*δ = d*h^2)
    (p : Ω → ℝ) (Y : MomentPair n → Ω → Fock L N) (hp : ∀ a, 0 ≤ p a)
    (hc : 0 ≤ c) (hy : ∀ i, Dominated p (Y i) g β c)
    (F : MomentPair n → Landscape L)
    (hf : ∀ i x, 0 ≤ F i x) (hx : ∀ i x, F i x ≤ returnCap δ i)
    (hs : ∀ i, Sparse k (F i) 1) (hsu : ∀ i x, 0 < F i x → covered m I x)
    (hw : ∀ i, (∑ x, F i x) ≤ I.card)
    (E : Ω → Prop)
    (he : ∀ a, E a → (119/100*d+28/1000)*I.card ≤
      g*integralObs (fun _ => δ/2) F (fun i => Y i a)) :
    (∑ a, if E a then p a else 0) ≤ c * Real.exp (-499*Real.log h*I.card) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have ht' := s.integrated hl hb hk hk' hm p Y hp hc hy (fun _ => δ/2) (returnCap δ)
    (fun _ => half_pos hd) (fun i => (returnCap_pos hd.le i).le)
    F hf hx hs hsu hw E (fun a ha => (mul_le_mul_of_nonneg_right (s.arc_rate hd.le hd' ht)
      (Nat.cast_nonneg _)).trans (he a ha))
  apply ht'.trans
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.exp_le_exp.mpr
  have hg : 1 ≤ (I.card:ℝ) := by exact_mod_cast hi.card_pos
  linarith only [hg,mul_le_mul_of_nonneg_right (log_scale s.size) (Nat.cast_nonneg (α := ℝ) I.card)]

end BH

end

/-!
## Exposure to a prescribed background on a confined bridge
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N n : ℕ} {g t : ℝ}

def exposure (p : Film L n → ℝ) (i : MomentPair n) (z : Site L) :=
  ∑ a, sameSite (readAt L i a) z * p a

theorem exposure_nn {p : Film L n → ℝ} (hp : ∀ a, 0 ≤ p a) (i : MomentPair n)
    (z : Site L) : 0 ≤ exposure p i z :=
  sum_nonneg fun a _ => mul_nonneg (by unfold sameSite; split <;> simp) (hp a)

theorem exposure_sum (p : Film L n → ℝ) (i : MomentPair n) :
    ∑ z, exposure p i z = ∑ a, p a := by
  unfold exposure
  rw [sum_comm]
  simp [sameSite]

theorem track_exposure (hg : 0 ≤ g) (ht : 0 ≤ t) (r : ℕ) (x y : Site L)
    (i : MomentPair n) {z : Site L} (hz : 0 < exposure (track hg ht r x y) i z) :
    Zone y r z := by
  by_contra hs
  apply not_le.mpr hz
  refine sum_nonpos fun a _ => le_of_not_gt fun ha => hs ?_
  unfold sameSite at ha
  split_ifs at ha with he
  · rw [← he]
    refine fenced_reads (Zone y r) a ?_ i
    rcases fenced_iff (Zone y r) a with h|h
    · simp [track,Segment.trialPath,h] at ha
    · rw [h]; exact zero_lt_one
  simp at ha

theorem markTime_eq (t : ℝ) (i : MomentPair n) :
    instant i * t + (n-instant i:ℕ)*t = n*t := by
  rw [← add_mul,← Nat.cast_add,Nat.add_sub_of_le (instant_le i)]

theorem exposure_arch (hg : 0 ≤ g) (ht : 0 ≤ t) (r : ℕ) (x y : Site L)
    (i : MomentPair n) (z : Site L) :
    exposure (track hg ht r x y) i z ≤
      arch (instant i*t) ((n-instant i:ℕ)*t) x y z := by
  let f := fun u => sameSite u z
  have hm := sum_le_sum (s := univ) fun a _ => track_mono hg ht r x y a
    (c := f (readAt L i a)) (by unfold f sameSite; split <;> simp)
  have he (a : Film L n) : (slice L hg ht n).trialPath (fun _ => f (readAt L i a)) x y a =
      (slice L hg ht n).trialPath (fun b => f (readAt L i b)) x y a := rfl
  simp only [he,← sum_div] at hm
  apply hm.trans
  change (slice L hg ht n).single (fun b => f (readAt L i b)) x y / _ ≤ _
  rw [tip_read,arch,markTime_eq,Matrix.mul_apply]
  simp [f,sameSite,Matrix.mul_diagonal]

theorem track_cap (hg : 0 ≤ g) (ht : 0 ≤ t) (r : ℕ) {h : ℝ} (hh : 5000 ≤ h)
    (hl : 512*h ≤ L+3) (hn : 500000 ≤ n*t) (ht' : n*t ≤ 4*h^2)
    {x y : Site L} (hc : CloseFor (n*t) x y) (i : MomentPair n) (z : Site L) :
    exposure (track hg ht r x y) i z ≤ 8 * transient (markTime t i) :=
  (exposure_arch hg ht r x y i z).trans (arch_le hh hl
    (by rwa [markTime_eq]) (by rwa [markTime_eq]) (by positivity) (by positivity)
    (by rwa [markTime_eq]) z)

theorem exposure_cost (hg : 0 ≤ g) (ht : 0 ≤ t) (p : Film L n → ℝ) (b : Film L n) :
    ∑ a, p a * (slice L hg ht n).cost a b =
      g * ∑ i, t/2 * exposure p i (readAt L i b) := by
  simp only [fee_sum,exposure,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def observe (b : Family (Film L n) N) (i : MomentPair n) :=
  pack (fun k => readAt L i (b k))

theorem exposure_total (hg : 0 ≤ g) (ht : 0 ≤ t) (p : Film L n → ℝ)
    (b : Family (Film L n) N) :
    ∑ a, p a * ∑ k, (slice L hg ht n).cost a (b k) =
      g * integralObs (fun _ => t/2) (exposure p) (observe b) := by
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [exposure_cost]
  simp only [integralObs,observe,count_labels,← mul_sum]
  rw [sum_comm]

theorem track_fixed (hg : 0 ≤ g) (ht : 0 ≤ t) (r : ℕ) {h : ℝ} (hh : 5000 ≤ h)
    (hl : 512*h ≤ L+3) (hn : 500000 ≤ n*t) (ht' : n*t ≤ 4*h^2) (hd : t ≤ 1/4)
    {x y : Site L} (hc : CloseFor (n*t) x y) (b : Film L n) :
    (∑ a, track hg ht r x y a * (slice L hg ht n).cost a b) ≤ 48*g := by
  rw [exposure_cost,mul_comm (48:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hg
  have he := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (track_cap hg ht r hh hl hn ht' hc i (readAt L i b)) (show 0 ≤ t/2 by positivity)
  have hq := double_transient ht hd n (u := 0) le_rfl
  simp only [zero_add,add_zero,Real.sqrt_one,div_one] at hq
  simp only [mul_left_comm (t/2) 8,← mul_sum] at he
  rw [← mul_sum] at hq ⊢
  linarith only [he,hq]

end BH

end

/-!
## Simultaneous lower deviations at separated Gaussian centers
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def zoneSet (c : Site L) (r : ℕ) := univ.filter (Zone c r)

theorem zone_mem (c : Site L) (r : ℕ) (x : Site L) :
    x ∈ zoneSet c r ↔ Zone c r x := by simp [zoneSet]

theorem Zone.rev {x y : Site L} {r : ℕ} (h : Zone x r y) : Zone y r x := by
  intro j
  rw [← neg_sub x y,Pi.neg_apply,radius_neg]
  exact h j

theorem Zone.trans {x y z : Site L} {r s : ℕ} (h : Zone x r y) (h' : Zone y s z) :
    Zone x (r+s) z := by
  intro j
  have he : (x-z) j = (x-y) j+(y-z) j := by simp
  rw [he]
  exact (radius_add _ _).trans_lt (Nat.add_lt_add (h j) (h' j))

theorem Zone.shift {x y : Site L} {r : ℕ} (h : Zone x r y) (j : Axis) :
    Zone x (r+1) (y+step L j) ∧ Zone x (r+1) (y-step L j) := by
  constructor <;> intro k
  · by_cases e : k=j
    · subst k
      simpa [step,sub_add_eq_sub_sub] using
        (radius_back ((x-y) j)).trans_lt (Nat.add_lt_add_right (h j) 1)
    simp [step,Pi.single_eq_of_ne e]
    simpa only [Pi.sub_apply] using (h k).le
  by_cases e : k=j
  · subst k
    simpa [step,sub_sub_eq_add_sub,sub_add_eq_add_sub] using
      (radius_front ((x-y) j)).trans_lt (Nat.add_lt_add_right (h j) 1)
  simp [step,Pi.single_eq_of_ne e]
  simpa only [Pi.sub_apply] using (h k).le

theorem zone_separate {x y : Site L} {r s : ℕ} (hd : ¬Zone x (r+s) y) :
    Disjoint (zoneSet x r) (zoneSet y s) := by
  rw [disjoint_left]
  intro z hx hy
  exact hd (((zone_mem _ _ _).mp hx).trans ((zone_mem _ _ _).mp hy).rev)

theorem zone_sub {z x : Site L} {r : ℕ} :
    Zone z r x ↔ ∀ j, radius ((x-z) j) < r := ⟨Zone.rev,Zone.rev⟩

theorem power_grad (p : Landscape L) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (x : Site L) :
    fgrad (powerWeight p) x ≤ 4*fgrad p x := by
  rw [fgrad,fgrad,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm (4:ℝ),powerWeight,powerWeight,sq_sub_sq,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (neighbors_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have he := pow_le_pow_left₀ (add_nonneg (hp x).1 (hp y).1)
    (add_le_add (hp x).2 (hp y).2) 2
  linarith only [he]

theorem zone_zero {p : Landscape L} {z : Site L} {r : ℕ}
    (hp : ∀ x, p x ≠ 0 → Zone z r x) {x : Site L} (hx : x ∉ zoneSet z (r+1)) :
    p x = 0 ∧ fgrad p x = 0 := by
  rw [zone_mem] at hx
  have h₀ : p x = 0 := by
    by_contra h
    exact hx (fun j => (hp x h j).trans (Nat.lt_succ_self _))
  refine ⟨h₀,?_⟩
  rw [fgrad,neighbors_apply x (fun y => (p x-p y)^2)]
  refine sum_eq_zero fun j _ => ?_
  have h₁ : p (x+step L j) = 0 := by
    by_contra h
    exact hx (by simpa only [add_sub_cancel_right] using ((hp _ h).shift j).2)
  have h₂ : p (x-step L j) = 0 := by
    by_contra h
    exact hx (by simpa only [sub_add_cancel] using ((hp _ h).shift j).1)
  simp [h₀,h₁,h₂]

theorem cloud_support {h : ℝ} (hh : 5000 ≤ h) {r : ℕ} (hr : 8*h ≤ r)
    (x : Site L) (hx : cloud L h x ≠ 0) : Zone 0 r x := by
  rw [zone_sub,sub_zero]
  intro j
  by_contra! hj
  have hm : 8*h ≤ radius (x j) := hr.trans (by exact_mod_cast hj)
  apply hx
  refine prod_eq_zero (f := fun k => clipped h (x k)) (mem_univ j) ?_
  exact far_zero (by linarith only [hh]) hm

theorem lap_move (a : Site L) (p : Landscape L) (x : Site L) :
    (lap L *ᵥ relocation a p) x = (lap L *ᵥ p) (x-a) := by
  rw [lap_vec,lap_vec]
  simp only [relocation,show ∀ z, x+z-a = x-a+z by intro;abel,
    show ∀ z, x-z-a = x-a-z by intro;abel]

theorem cloud_profile {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    {r : ℕ} (hr : 8*h ≤ r) (c : Site L) :
    TrialProfile h (zoneSet c (r+1)) (relocation c (cloud L h)) := by
  let p := cloud L h
  have he := cloud_size hh hl
  have hf : ∀ x, 0 ≤ relocation c p x ∧ relocation c p x ≤ 1 := fun _ => cloud_unit _ _
  have hp : 0 < h := by linarith only [hh]
  refine ⟨?_,fun x => (hf x).1,?_,?_,?_,?_⟩
  · refine ⟨?_,fun _ => sq_nonneg _,fun x => pow_le_one₀ (hf x).1 (hf x).2,?_,?_⟩
    · intro x hx
      apply zone_zero _ hx
      intro y hy
      have hm : cloud L h (y-c) ≠ 0 := fun h' => hy (by simp [powerWeight,relocation,h'])
      have ht := cloud_support hh hr _ hm
      rwa [zone_sub,sub_zero,← zone_sub] at ht
    · intro x
      apply (power_grad _ hf x).trans
      rw [fgrad_move]
      unfold p
      linarith only [cloud_grad hh (x-c),inv_nonneg.mpr (sq_nonneg h)]
    apply (sum_le_sum (s := univ) fun x _ => power_grad _ hf x).trans
    rw [← mul_sum,total_move,fgrad_sum,← lap_form]
    unfold p
    linarith only [he.2.2.2,mul_le_mul_of_nonneg_left he.2.1
      (inv_nonneg.mpr (sq_nonneg h)),mul_nonneg (inv_nonneg.mpr (sq_nonneg h)) (pow_pos hp 3).le]
  · rw [size_move]
    exact he.1
  · rw [size_move,show ∑ x, relocation c (cloud L h) x = ∑ x, cloud L h x from
      Equiv.sum_comp (Equiv.subRight c) _]
    exact he.2.2.1
  · intro x
    rw [lap_move]
    exact cloud_lap hh _
  rw [size_move,dotProduct]
  simp only [lap_move,relocation]
  exact (Equiv.sum_comp (Equiv.subRight c)
    (fun x => cloud L h x * (lap L *ᵥ cloud L h) x)).le.trans he.2.2.2

theorem Scale.cloud_shortage {ι : Type} {g h β : ℝ} (s : Scale L N g h)
    (hl : 512*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (I : Finset ι) (c : ι → Site L) {r : ℕ} (hr : 8*h ≤ r)
    (d : (I : Set ι).Pairwise (fun i j => ¬Zone (c i) (r+1+(r+1)) (c j))) :
    canonicalProb g β⁻¹ (fun m : Fock L N =>
      ∑ i ∈ I, countW (powerWeight (relocation (c i) (cloud L h))) m ≤
        17/10 * (rho L N*h^3) * I.card) ≤
      Real.exp (-(16/10^8 * (rho L N*h^3) * I.card)) :=
  s.profile_supply hl hb I (fun i => zoneSet (c i) (r+1)) _
    (fun i _ => cloud_profile s.size hl hr (c i))
    (fun _ hi _ hj hij => zone_separate (d hi hj hij))

end BH

end

/-!
## Extending a measured time interval by two free smoothing factors
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem wing_stamp (R : Raw L N) (g r : ℝ) :
    stamped (paths L N g r * R * paths L N g r) =
      bare L N g r * stamped R * bare L N g r := by
  have hr : paths L N g r * B L N = B L N * bare L N g r := paths_acts L N g r
  have ht := congrArg Matrix.transpose hr
  have hs : (paths L N g r)ᵀ = paths L N g r := thermal_symm (pathGen_symm _ _ _) _
  have hu : (bare L N g r)ᵀ = bare L N g r := thermal_symm (ext_symm _ _ _) _
  simp only [transpose_mul,hs,hu] at ht
  simp only [stamped,Matrix.mul_assoc,hr]
  rw [← Matrix.mul_assoc,ht,Matrix.mul_assoc]

theorem wing_trace (R : Raw L N) (g β r t : ℝ) :
    (bare L N g (β-(r+t+r)) * stamped (paths L N g r * R * paths L N g r)).trace =
    (bare L N g (β-t) * stamped R).trace := by
  rw [wing_stamp,← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← bare_add,← bare_add,show r+(β-(r+t+r))+r=β-t by ring]

theorem wing_bound {g t r c : ℝ} (hr : 0 < r) {R : Raw L N}
    (h : ∀ x y, stamped R x y ≤ c * bare L N g t x y) (x y) :
    stamped (paths L N g r * R * paths L N g r) x y ≤ c * bare L N g (r+t+r) x y := by
  rw [wing_stamp,bare_add,bare_add]
  simp only [Matrix.mul_apply,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (bare_pos _ hr _ _).le
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h i j) (bare_pos _ hr _ _).le

namespace Segment

variable {Ω : Type} [Fintype Ω] (S : Segment L Ω)
  {g β t r c : ℝ} (hg : 0 ≤ g) (hr : 0 < r)

def wings (n : ℕ) := ((runFilm L hg hr.le n).link S).link (runFilm L hg hr.le n)

theorem wings_control (ht : 0 < t) (hc : S.controlled N g t c) {a : ℝ} (ha : c < a) :
    ∀ᶠ n in atTop, (S.wings hg hr n).controlled N g (r+t+r) a := by
  unfold controlled
  apply (Filter.eventually_all_finite (Set.finite_Iic N)).mpr
  intro k hk
  rw [Filter.eventually_all]
  intro x
  rw [Filter.eventually_all]
  intro y
  simp only [wings,link_matrix]
  have h := film_limit L hg hr k
  have he := ((h.mul (MatLimit.const (S.matrix k))).mul h).stamp x y
  exact he.eventually (eventually_le_nhds ((wing_bound hr (hc k hk) x y).trans_lt
    (mul_lt_mul_of_pos_right ha (bare_pos _ (add_pos (add_pos hr ht) hr) x y))))

theorem measure_middle {T : Type} [Fintype T] (D : Segment L T) (F : Family Ω N → ℝ) :
    ((D.link S).link D).measure N (fun a => F (Prod.snd ∘ (Prod.fst ∘ a))) =
      D.matrix N * S.measure N F * D.matrix N := by
  rw [measure_first _ _ (fun a => F (Prod.snd ∘ a)), measure_second]

theorem wings_limit (β t : ℝ) (F : Family Ω N → ℝ) :
    Tendsto (fun n => (S.wings hg hr n).closed (bare L N g (β-(r+t+r)))
      (fun a => F (Prod.snd ∘ (Prod.fst ∘ a)))) atTop
      (𝓝 (S.closed (bare L N g (β-t)) F)) := by
  simp only [wings,closed_trace,measure_middle]
  rw [← wing_trace (S.measure N F) g β r t]
  have h := film_limit L hg hr N
  exact ((MatLimit.const _).mul ((h.mul (MatLimit.const (S.measure N F))).mul h).stamp).tr

end Segment

namespace Segment

variable {Ω : Type} [Fintype Ω] (S : Segment L Ω)
  {g β t r c : ℝ} (hg : 0 ≤ g) (hr : 0 < r)

theorem wings_single {n : ℕ} (hn : 0 < n) (f : Ω → ℝ) :
    (S.wings hg hr n).single (fun a => f a.1.2) = pad r (S.single f) := by
  let D := runFilm L hg hr.le n
  have h := (D.link S).link_single D (fun a => f a.2) (fun _ => 1)
  have he := D.link_single S (fun _ => 1) f
  simp only [mul_one] at h
  simp only [one_mul] at he
  rw [he,show D.single (fun _ => 1) = walk L r from runFilm_single _ _ _ hn] at h
  exact h

include hg hr in
theorem wing_moment (ht : 0 < t) (hc : S.controlled N g t c)
    (hb : r+t+r ≤ β) {f : Ω → ℝ} (hf : ∀ a, 0 ≤ f a) :
    S.closed (bare L N g (β-t)) (fun a => ∏ i, (1+f (a i))) ≤
      c * pathTest N g β (r+t+r) (pad r (S.single f)) := by
  let w := pathTest N g β (r+t+r) (pad r (S.single f))
  have hu : Tendsto (fun a : ℝ => a*w) (𝓝[>] c) (𝓝 (c*w)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 c)) (s := Set.Ioi c)).mul_const _
  apply ge_of_tendsto hu
  filter_upwards [self_mem_nhdsWithin] with a ha
  apply le_of_tendsto (S.wings_limit (N := N) hg hr β t (fun b => ∏ i, (1+f (b i))))
  filter_upwards [S.wings_control hg hr ht hc (a := a) ha,eventually_gt_atTop 0] with n h hn
  have h' := (S.wings hg hr n).moment_le h hb (f := fun z => f z.1.2) (fun _ => hf _)
  rw [S.wings_single hg hr hn] at h'
  exact h'

end Segment

end BH

end

/-!
## Separated translates of a single measured kernel
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem radius_val (x : Coord L) : radius x ≤ x.val := by
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val,Int.natAbs_natCast] using radius_min L (↑x.val)

theorem cube_zone {x : Site L} {n : ℕ} (h : x ∈ cube L n) : Zone x n 0 := by
  intro j
  rw [sub_zero]
  exact (radius_val _).trans_lt (cube_mem _ _ |>.mp h j)

variable {ι : Type} {I : Finset ι} {c : ι → Site L} {n : ℕ}

def Separated (I : Finset ι) (c : ι → Site L) (n : ℕ) :=
  (I : Set ι).Pairwise fun i j => ¬ Zone (c i) (n+n) (c j)

theorem Separated.sparse (hs : Separated I c n) {f : Landscape L}
    (hf : ∀ x, 0 ≤ f x) :
    Sparse n (fun x => ∑ i ∈ I, f (x-c i)) (∑ x, f x) := by
  intro y
  let d : Site L × ι → Site L := fun z => y+z.1-c z.2
  have hi : Set.InjOn d (↑(cube L n ×ˢ I)) := by
    rintro ⟨x,i⟩ hx ⟨z,j⟩ hz he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hz,hj⟩ := mem_product.mp hz
    change y+x-c i = y+z-c j at he
    have he' : c i - c j = x-z := by linear_combination -he
    have h : i = j := by
      by_contra h
      apply hs hi hj h
      intro k
      rw [he']
      exact ((cube_zone hx).trans (cube_zone hz).rev) k
    subst j
    simp [add_left_cancel (sub_left_inj.mp he)]
  change (∑ x ∈ cube L n, ∑ i ∈ I, f (d (x,i))) ≤ _
  rw [← sum_product _ _ (fun z => f (d z)),← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hf _

def replicateOrb (I : Finset ι) (c : ι → Site L) (P : Orb L) : Orb L :=
  Matrix.of fun x y => ∑ i ∈ I, P (x-c i) (y-c i)

def orbMass (P : Orb L) := ∑ x, ∑ y, P x y

theorem replicate_nn {P : Orb L} (h : ∀ x y, 0 ≤ P x y) (x y) :
    0 ≤ replicateOrb I c P x y :=
  sum_nonneg fun _ _ => h _ _

theorem replicate_row (I : Finset ι) (c : ι → Site L) (P : Orb L) (a : ℝ) (x) :
    rowLoad a (replicateOrb I c P) x = ∑ i ∈ I, rowLoad a P (x-c i) := by
  simp only [rowLoad,replicateOrb,of_apply,← Finset.mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.subRight (c i)) (P (x-c i))

theorem replicate_row_sum (I : Finset ι) (c : ι → Site L) (P : Orb L) (a : ℝ) :
    ∑ x, rowLoad a (replicateOrb I c P) x = a * orbMass P * I.card := by
  simp only [replicate_row]
  rw [sum_comm]
  have h (i) : ∑ x, rowLoad a P (x-c i) = ∑ x, rowLoad a P x :=
    Equiv.sum_comp (Equiv.subRight (c i)) _
  simp only [h,sum_const,nsmul_eq_mul]
  simp only [rowLoad,← Finset.mul_sum,orbMass,mul_comm]

theorem Separated.row (hs : Separated I c n) {P : Orb L}
    (hp : ∀ x y, 0 ≤ P x y) {a : ℝ} (ha : 0 ≤ a) :
    Sparse n (rowLoad a (replicateOrb I c P)) (a * orbMass P) := by
  have h := hs.sparse (row_nonneg ha hp)
  simp only [funext (replicate_row I c P a)]
  simpa only [rowLoad,← Finset.mul_sum,orbMass] using h

theorem Separated.col (hs : Separated I c n) {P : Orb L}
    (hp : ∀ x y, 0 ≤ P x y) {a : ℝ} (ha : 0 ≤ a) :
    Sparse n (rowLoad a (replicateOrb I c P)ᵀ) (a * orbMass P) := by
  have h := hs.row (P := Pᵀ) (fun _ _ => hp _ _) ha
  rw [show orbMass Pᵀ = orbMass P by simp only [orbMass,transpose_apply]; rw [sum_comm]] at h
  exact h

theorem Scale.replicated {g h β r t : ℝ} (s : Scale L N g h)
    (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β) (ht : 0 ≤ t) (ht' : 2*t ≤ β)
    (hr : h^2/25 ≤ r) (hn : n ≤ L+3) (hk : 8*h ≤ n)
    (hs : Separated I c n) {P : Orb L} (hp : ∀ x y, 0 ≤ P x y)
    {b : ℝ} (hsz : Real.exp (t*slabEnergy L N g) * orbMass P ≤ b)
    (hb' : b ≤ h^3/10^6)
    (f : Landscape L) (hf : ∀ x, 0 ≤ f x)
    (he : ∀ x y, pad r (replicateOrb I c P) x y ≤
      f x * ∑ z, pad r (replicateOrb I c P) z y)
    (htot : 2*Real.exp (-2000)*∑ x, f x ≤ I.card/10^8) :
    pathTest N g β t (pad r (replicateOrb I c P)) ≤ sectorZ L N g β *
      Real.exp (1031/1000 * (rho L N * (b * I.card)) + 4 + I.card/10^8) := by
  have ha := (Real.exp_pos (t*slabEnergy L N g)).le
  apply (s.paddedCore hl hb ht ht' hr hn hk _ (replicate_nn hp)
    (fun x => (hs.row hp ha x).trans (hsz.trans hb'))
    (fun x => (hs.col hp ha x).trans (hsz.trans hb')) f hf he).trans
  apply mul_le_mul_of_nonneg_left _ (sector_pos _ _ _ _).le
  apply Real.exp_le_exp.mpr
  rw [replicate_row_sum]
  exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsz (Nat.cast_nonneg _)) s.ρ.le)
    (by norm_num)) _) htot

end BH

end

/-!
## Joint position tests at three times under the canonical path law
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

abbrev Triple (L : ℕ) := Site L → Site L → Site L → ℝ

def viaKernel (t : ℝ) (f : Triple L) : Orb L :=
  Matrix.of fun x z => ∑ y, (walk L t x y * walk L t y z) * f x y z

theorem via_nn {t : ℝ} (ht : 0 ≤ t) {f : Triple L} (hf : ∀ x y z, 0 ≤ f x y z)
    (x z) : 0 ≤ viaKernel t f x z :=
  sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (walk_nonneg ht _ _) (walk_nonneg ht _ _)) (hf _ _ _)

theorem via_mono {t : ℝ} (ht : 0 ≤ t) {f p : Triple L} (hf : ∀ x y z, f x y z ≤ p x y z)
    (x z) : viaKernel t f x z ≤ viaKernel t p x z :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hf _ _ _)
    (mul_nonneg (walk_nonneg ht _ _) (walk_nonneg ht _ _))

theorem via_mass (t : ℝ) (f : Triple L) :
    orbMass (viaKernel t f) = ∑ y, ∑ x, ∑ z, (walk L t x y * walk L t y z) * f x y z := by
  simp only [orbMass,viaKernel,of_apply]
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]

theorem via_mid (t : ℝ) (p : Landscape L) :
    viaKernel t (fun _ y _ => p y) = pad t (diagonal p) := by
  ext x z
  rw [viaKernel,of_apply,pad,Matrix.mul_apply]
  simp only [mul_diagonal]
  exact sum_congr rfl fun _ _ => by ring

theorem pad_pad (r t : ℝ) (C : Orb L) :
    pad r (pad t C) = pad (r+t) C := by
  simp only [pad,walk_add,Matrix.mul_assoc]
  rw [← walk_add,add_comm t r,walk_add]

theorem pad_mono {r : ℝ} (hr : 0 ≤ r) {A C : Orb L} (ha : ∀ x y, A x y ≤ C x y)
    (x y) : pad r A x y ≤ pad r C x y := by
  simp only [pad,Matrix.mul_apply]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right
    (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (ha _ _) (walk_nonneg hr _ _))
    (walk_nonneg hr _ _)

end

section

theorem pad_mul (r b : ℝ) (C : Orb L) (x y) :
    pad r (b • C) x y = b * pad r C x y := by
  simp only [pad,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]

theorem via_smul (r b : ℝ) (f : Triple L) :
    viaKernel r (fun x y z => b*f x y z) = b • viaKernel r f := by
  ext
  simp only [viaKernel,of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem via_control {t r b : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (p H : Landscape L) (h : ∀ x y, 0 < p y → walk L (r+t) x y ≤ H x)
    (hn : ∀ x, 0 ≤ p x) (hm : ∀ x, 0 ≤ H x)
    {f : Triple L} (h₀ : ∀ x y z, p y ≤ b*f x y z) (h₁ : ∀ x y z, f x y z ≤ p y)
    (x y) :
    pad r (viaKernel t f) x y ≤ b * H x * ∑ z, pad r (viaKernel t f) z y := by
  have he (i j) (hx : 0 < diagonal p i j) (u) : walk L (r+t) u i ≤ H u := by
    rw [diagonal_apply] at hx
    split at hx
    · exact h _ _ hx
    · exact (lt_irrefl _ hx).elim
  have ha (i j) : 0 ≤ diagonal p i j := by
    rw [diagonal_apply]
    split
    exact hn _
    exact le_rfl
  have hb := pad_bound (c := 1) zero_le_one (add_nonneg hr ht) ha H he x y
  rw [← col_pad,one_mul,one_mul,← pad_pad,← via_mid] at hb
  have hlo (u v) := pad_mono hr (via_mono (p := fun i j k => b*f i j k)
    (f := fun _ j _ => p j) ht h₀) u v
  simp only [via_smul,pad_mul] at hlo
  apply (pad_mono hr (via_mono ht (p := fun _ j _ => p j) h₁) x y).trans
  apply hb.trans
  rw [mul_comm b,mul_assoc,Finset.mul_sum _ _ b]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => hlo _ _) (hm _)

end

section

variable {ι : Type}

def theirTriple (I : Finset ι) (c : ι → Site L) (f : Triple L) : Triple L :=
  fun x y z => ∑ i ∈ I, f (x-c i) (y-c i) (z-c i)

def theirField (I : Finset ι) (c : ι → Site L) (p : Landscape L) : Landscape L :=
  fun x => ∑ i ∈ I, p (x-c i)

theorem walk_relocate {t : ℝ} (ht : 0 ≤ t) (x y a : Site L) :
    walk L t (x-a) (y-a) = walk L t x y := by
  rw [walk_product ht,walk_product ht,sub_sub_sub_cancel_right]

theorem replicate_via {t : ℝ} (ht : 0 ≤ t) (I : Finset ι) (c : ι → Site L) (f : Triple L) :
    replicateOrb I c (viaKernel t f) = viaKernel t (theirTriple I c f) := by
  ext x z
  simp only [replicateOrb,viaKernel,theirTriple,of_apply,Finset.mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (Equiv.subRight (c i)) (fun y =>
    walk L t (x-c i) y * walk L t y (z-c i) * f (x-c i) y (z-c i))]
  simp only [Equiv.subRight_apply,walk_relocate ht]

theorem replicate_HS {t r b : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (I : Finset ι) (c : ι → Site L) (p H : Landscape L)
    (h : ∀ x y, 0 < theirField I c p y → walk L (r+t) x y ≤ H x)
    (hn : ∀ x, 0 ≤ p x) (hm : ∀ x, 0 ≤ H x)
    {f : Triple L} (h₀ : ∀ x y z, p y ≤ b*f x y z) (h₁ : ∀ x y z, f x y z ≤ p y)
    (x y) :
    pad r (replicateOrb I c (viaKernel t f)) x y ≤
      b * H x * ∑ z, pad r (replicateOrb I c (viaKernel t f)) z y := by
  rw [replicate_via ht]
  refine via_control ht hr (theirField I c p) H h
    (fun _ => sum_nonneg fun _ _ => hn _) hm ?_ ?_ _ _
  · intro u v w
    rw [theirTriple,Finset.mul_sum]
    exact sum_le_sum fun _ _ => h₀ _ _ _
  exact fun _ _ _ => sum_le_sum fun _ _ => h₁ _ _ _

end

section

namespace Segment

variable {Ω T : Type} [Fintype Ω] [Fintype T] (S : Segment L Ω) (D : Segment L T)

def via (f : Triple L) (a : Ω × T) := f (S.src a.1) (S.dst a.1) (D.dst a.2)

theorem via_single {t : ℝ} (hs : S.single (fun _ => 1) = walk L t)
    (hd : D.single (fun _ => 1) = walk L t) (f : Triple L) :
    (S.link D).single (S.via D f) = viaKernel t f := by
  ext x z
  have he := S.pin_single D (fun y => f x y z)
  rw [hs,hd] at he
  change _ = viaKernel t (fun _ y _ => f x y z) x z
  rw [via_mid,pad,← he,single,single,of_apply,of_apply]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  simp only [trialPath,via,link]
  split
  · next h => rw [h.1,h.2]
  · rfl

end Segment

end

section

def corner (m : ℕ) (a : Site L) : Site L := fun j => a j - m

theorem shifted_val {x : Coord L} {m : ℕ} (h : radius x < m) :
    (x+m).val < 2*m := by
  let k := x.valMinAbs+(m:ℤ)
  unfold radius at h
  have hk : k.toNat < 2*m ∧ 0 ≤ k := by unfold k;omega
  have he : (k.toNat : Coord L) = x+m := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hk.2]
    simp only [k,Int.cast_add,Int.cast_natCast,radius_cast]
  rw [← he,ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans_lt hk.1

theorem Zone.cover {x z : Site L} {m : ℕ} (h : Zone 0 m (x-z)) :
    x-corner m z ∈ cube L (2*m) := by
  rw [zone_sub,sub_zero] at h
  rw [cube_mem]
  intro j
  rw [Pi.sub_apply,corner,sub_sub_eq_add_sub,add_sub_right_comm]
  exact shifted_val (h j)

variable {ι : Type}

theorem cover_field (I : Finset ι) (c : ι → Site L) {p : Landscape L} {m : ℕ}
    (hp : ∀ x, p x ≠ 0 → Zone 0 m x)
    {x} (hx : 0 < theirField I c p x) :
    covered (2*m) (I.image (corner m ∘ c)) x := by
  obtain ⟨i,hi,h⟩ := exists_ne_zero_of_sum_ne_zero hx.ne'
  exact ⟨_,mem_image_of_mem _ hi,_,(hp _ h).cover,(add_sub_cancel _ _).symm⟩

end

section

variable {ι : Type} {g h β t r b : ℝ} {I : Finset ι} {c : ι → Site L} {n m : ℕ}

def paddedDuration (r t : ℝ) := r+(t+t)+r

theorem Scale.via_test (s : Scale L N g h) (hl : 2*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (ht : 0 ≤ t) (ht' : 2*paddedDuration r t ≤ β)
    (hr : h^2/25 ≤ r) (hn : n ≤ L+3) (hk : 8*h ≤ n) (hm : m ≤ 50*h)
    (hs : Separated I c n) {f : Triple L} (hf : ∀ x y z, 0 ≤ f x y z)
    (hsz : Real.exp (paddedDuration r t * slabEnergy L N g) * orbMass (viaKernel t f) ≤ b)
    (hb' : b ≤ h^3/10^6)
    (p : Landscape L) (hp : ∀ y, 0 ≤ p y) (hsu : ∀ y, p y ≠ 0 → Zone 0 m y)
    (h₀ : ∀ x y z, p y ≤ 10^12*f x y z) (h₁ : ∀ x y z, f x y z ≤ p y) :
    pathTest N g β (paddedDuration r t) (pad r (replicateOrb I c (viaKernel t f))) ≤
      sectorZ L N g β * Real.exp (1031/1000 * (rho L N * (b * I.card)) + 4 + I.card/10^8) := by
  have hz := lt_of_lt_of_le (div_pos (pow_pos s.pos 2) (by norm_num)) hr
  have hu := add_pos_of_pos_of_nonneg hz ht
  let J := I.image (corner m ∘ c)
  let H := shades (2*m) (r+t) J
  have hh : ∀ x, 0 ≤ H x := shades_nn hu
  have he (x y) (h' : 0 < theirField I c p y) : walk L (r+t) x y ≤ H x :=
    (cover_field I c hsu h').shades_ge hu x
  have hm' : (↑(2*m:ℕ):ℝ) ≤ 100*h := by push_cast; linarith only [hm]
  refine s.replicated hl hb (by unfold paddedDuration;positivity) ht' hr hn hk hs (via_nn ht hf)
    hsz hb' (fun x => 10^12*H x) (fun x => mul_nonneg (by norm_num) (hh x))
    (replicate_HS ht hz.le I c p H he hp hh h₀ h₁) ?_
  have hu' : h^2/25 ≤ r+t := le_add_of_le_of_nonneg hr ht
  have hj : (J.card:ℝ) ≤ I.card := by exact_mod_cast (show J.card ≤ I.card from card_image_le)
  rw [← Finset.mul_sum]
  unfold H
  linarith only [hj,shades_sum (I := J) s.size hu' hm']

end

section

variable {ι : Type} {I : Finset ι} {c : ι → Site L} {n : ℕ}

theorem Separated.exp_bound (hs : Separated I c n) {a f : Triple L}
    (h : ∀ x y z, a x y z ≠ 0 → Zone 0 n y)
    (hf : ∀ x y z, 0 ≤ f x y z)
    (ha : ∀ x y z, Real.exp (a x y z) ≤ 1 + f x y z) (x y z) :
    Real.exp (theirTriple I c a x y z) ≤ 1 + theirTriple I c f x y z := by
  by_cases he : theirTriple I c a x y z = 0
  · rw [he,Real.exp_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hf _ _ _)
  obtain ⟨i,hi,ha'⟩ := exists_ne_zero_of_sum_ne_zero he
  have hh (j : ι) (hj : j ∈ I) (h' : j ≠ i) : a (x-c j) (y-c j) (z-c j) = 0 := by
    by_contra h''
    have hz : Zone (c i) n y := by
      have hz := h _ _ _ ha'
      rw [zone_sub,sub_zero] at hz
      exact zone_sub.mpr hz
    have hw : Zone (c j) n y := by
      have hw := h _ _ _ h''
      rw [zone_sub,sub_zero] at hw
      exact zone_sub.mpr hw
    exact hs hi hj h'.symm (hz.trans hw.rev)
  rw [theirTriple,sum_eq_single_of_mem i hi hh]
  exact (ha _ _ _).trans (add_le_add_right (single_le_sum
    (f := fun j => f (x-c j) (y-c j) (z-c j)) (fun _ _ => hf _ _ _) hi) _)

namespace Segment

variable {Ω : Type} [Fintype Ω] (S : Segment L Ω)

theorem closed_tail {g t β : ℝ} (ht : t < β) {a f : Ω → ℝ}
    (hf : ∀ x, Real.exp (a x) ≤ 1+f x) (R : ℝ) :
    S.closed (bare L N g (β-t)) (fun A => if R ≤ ∑ i, a (A i) then 1 else 0) ≤
    Real.exp (-R) * S.closed (bare L N g (β-t)) (fun A => ∏ i, (1+f (A i))) := by
  rw [closed,closed,Finset.mul_sum]
  apply sum_le_sum
  intro A _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (S.value_nn A)
    (closure_pos g (sub_pos.mpr ht) _ _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun i _ => hf (A i))) (Real.exp_pos (-R)).le)
  rw [← Real.exp_sum,← Real.exp_add]
  split
  · exact Real.one_le_exp_iff.mpr (by linarith)
  · exact (Real.exp_pos _).le

end Segment

end

section

variable {ι Ω T : Type} [Fintype Ω] [Fintype T] {g h β t r b : ℝ}
  {I : Finset ι} {c : ι → Site L} {n m : ℕ}

theorem Scale.via_tail (s : Scale L N g h) (hl : 2*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (ht : 0 < t) (ht' : 2*paddedDuration r t ≤ β)
    (hr : h^2/25 ≤ r) (hn : n ≤ L+3) (hk : 8*h ≤ n) (hm : m ≤ 50*h)
    (hs : Separated I c n) {f : Triple L} (hf : ∀ x y z, 0 ≤ f x y z)
    (hsz : Real.exp (paddedDuration r t * slabEnergy L N g) * orbMass (viaKernel t f) ≤ b)
    (hb' : b ≤ h^3/10^6)
    (p : Landscape L) (hp : ∀ y, 0 ≤ p y) (hsu : ∀ y, p y ≠ 0 → Zone 0 m y)
    (h₀ : ∀ x y z, p y ≤ 10^12*f x y z) (h₁ : ∀ x y z, f x y z ≤ p y)
    (S : Segment L Ω) (D : Segment L T)
    (hS : S.single (fun _ => 1) = walk L t) (hD : D.single (fun _ => 1) = walk L t)
    {u : ℝ} (hu : 0 ≤ u) (hc : (S.link D).controlled N g (t+t) u)
    {a : Triple L} (h : ∀ x y z, a x y z ≠ 0 → Zone 0 n y)
    (ha : ∀ x y z, Real.exp (a x y z) ≤ 1 + f x y z) (R : ℝ) :
    (S.link D).closed (bare L N g (β-(t+t)))
      (fun A => if R ≤ ∑ i, S.via D (theirTriple I c a) (A i) then 1 else 0) ≤
      u * sectorZ L N g β *
      Real.exp (1031/1000 * (rho L N * (b * I.card)) + 4 + I.card/10^8 - R) := by
  have hz := lt_of_lt_of_le (div_pos (pow_pos s.pos 2) (by norm_num)) hr
  have hb₁ := s.via_test hl hb ht.le ht' hr hn hk hm hs hf hsz hb' p hp hsu h₀ h₁
  unfold paddedDuration at ht'
  have hv := (S.link D).wing_moment s.coupling.le hz (add_pos ht ht) hc (β := β)
    (by linarith) (f := S.via D (theirTriple I c f)) (fun _ => sum_nonneg fun _ _ => hf _ _ _)
  rw [S.via_single _ hS hD,← replicate_via ht.le] at hv
  have he (a' : Ω × T) : Real.exp (S.via D (theirTriple I c a) a') ≤
      1+S.via D (theirTriple I c f) a' := hs.exp_bound h hf ha _ _ _
  apply ((S.link D).closed_tail (by linarith) he R).trans
  apply (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hb₁ hu))
    (Real.exp_pos (-R)).le).trans
  rw [sub_eq_add_neg,Real.exp_add _ (-R)]
  exact le_of_eq (by ring)

end

end BH

end

/-!
## Sharper pointwise caps from the Poisson mass function
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem poisson_tangent {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.exp (-t)*t^n*Real.sqrt t ≤
      Real.exp (-(n+1/2:ℝ)) * (n+1/2:ℝ)^n * Real.sqrt (n+1/2) := by
  let s := (n:ℝ) + 1/2
  have hs : 0 < s := by unfold s;positivity
  have he := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < t/s by positivity)) hs.le
  rw [mul_sub,mul_div_cancel₀ _ hs.ne',Real.log_div ht.ne' hs.ne'] at he
  change _ ≤ Real.exp (-s)*s^n*Real.sqrt s
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (Real.exp_ne_zero _) (by positivity),
    Real.log_exp,Real.log_exp,Real.log_pow,Real.log_pow,Real.log_sqrt ht.le,Real.log_sqrt hs.le]
  linarith only [he,show s * Real.log t = (n+1/2:ℝ) * Real.log t from rfl,
    show s * Real.log s = (n+1/2:ℝ) * Real.log s from rfl]

theorem poisson_peak {t : ℝ} (ht : 0 < t) (n : ℕ) :
    poisson t n * Real.sqrt t ≤ 49/100 := by
  rw [poisson,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply (poisson_tangent ht n).trans
  have h₀ : Real.exp (-(1/2)) * Real.sqrt (1/2) ≤ 49/100 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt (by norm_num),sq,← Real.exp_add,← neg_add,Real.exp_neg,
      show (1/2+1/2:ℝ) = 1 from by norm_num]
    rw [← one_div,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.exp_one_gt_d9]
  by_cases hn : n = 0
  · simpa [hn] using h₀
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h₂ : Real.sqrt (n+1/2) ≤ 49/100 * Real.sqrt (2*Real.pi*n) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d4.le hp.le,h₁]
  have he : Real.exp (-(n+1/2:ℝ))*(n+1/2:ℝ)^n ≤ (n/Real.exp 1)^n := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < (n+1/2:ℝ)/n by positivity)
    rw [Real.log_div (by positivity) hp.ne'] at hh
    have h₃ := mul_le_mul_of_nonneg_left hh hp.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at h₃
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
      (by positivity),Real.log_exp,Real.log_pow,Real.log_pow,Real.log_div hp.ne'
      (by positivity),Real.log_exp]
    linarith only [h₃]
  apply le_trans (mul_le_mul he h₂ (Real.sqrt_nonneg _) (by positivity))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (Stirling.le_factorial_stirling n) (by norm_num))

theorem skellam_peak {t : ℝ} (ht : 0 < t) :
    skellam t 0 * Real.sqrt t ≤ 49/100 := by
  have he := (poisson_sum t).mul_left (49/100)
  rw [mul_one] at he
  apply hasSum_le _ ((skellam_sum ht.le 0).mul_right _) he
  intro i
  rw [Nat.add_zero,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (poisson_peak ht i) (poisson_nn ht.le i)

theorem arch_near_line {h t v w : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (ht : 500000 ≤ t)
    (ht' : t ≤ 4*h^2) (hv : 0 < v) (hw : v ≤ w) (hs₀ : v ≤ 1024) (hs : v+w = t) (x y : Coord L)
    (hr : NearTime t (x+y)) :
    periodic L v x * periodic L w y ≤ 127/100 * skellam v 0 * periodic L t (x+y) := by
  have hw' := hv.trans_le hw
  have ht₀ : 0 < t := by linarith
  let r : ℝ := radius (x+y)
  let a := r/(2*t)
  have hr₀ : 0 ≤ r := Nat.cast_nonneg _
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1/100 :=
    (div_le_iff₀ (by positivity)).mpr (by unfold r; linarith only [hr.2])
  have har : r*a ≤ 250 := by
    unfold a
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    unfold r
    linarith only [hr.1]
  have he : r = 2*t*a := by unfold a; field_simp
  have hc := arch_ineq ht₀ hs ha ha' har he (Nat.cast_nonneg (radius x))
    (Nat.cast_nonneg (radius y)) (by unfold r; exact_mod_cast radius_add x y)
  have hp := periodic_cap hh hl hv (by linarith) ha ha' har x
  have hq := periodic_cap hh hl hw' (by linarith) ha ha' har y
  have hm := (skellam_min ht₀ (radius (x+y))).trans (periodic_lower ht₀.le (x+y))
  have hk : skellam w 0 ≤ 102/100*skellam t 0 := by
    have hl' := (central_band (show 250000 ≤ t by linarith only [ht])).1
    have hu' := (central_band (show 250000 ≤ w by linarith only [hs,ht,hw])).2
    have hh' : Real.sqrt t ≤ 101/100 * Real.sqrt w := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt ht₀.le,mul_pow,Real.sq_sqrt hw'.le]
      linarith only [hs,ht,hs₀]
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos_of_pos hw')
    linarith only [hl',hu',mul_le_mul_of_nonneg_left hh' (skellam_nn ht₀.le 0)]
  have hu := (skellam_nn hv.le 0)
  have hd := (skellam_nn hw'.le 0)
  apply (mul_le_mul hp hq (periodic_pos hw' _).le ((periodic_pos hv _).le.trans hp)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity))
  have hz := mul_le_mul hk hc (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (hd.trans hk)
  change _ ≤ 127/100 * skellam v 0 * (skellam t 0 * Real.exp (-r*(r+1)/(4*t)))
  have hu' := skellam_nn ht₀.le 0
  linarith only [mul_le_mul_of_nonneg_left hz hu,
    show 0 ≤ skellam v 0 * skellam t 0 * Real.exp (-r*(r+1)/(4*t)) by positivity]

theorem sharp_line {h t v w : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (ht : 500000 ≤ t)
    (ht' : t ≤ 4*h^2) (hv : 0 < v) (hw : v ≤ w) (hs : v+w = t) (x y : Coord L)
    (hr : NearTime t (x+y)) :
    periodic L v x * periodic L w y ≤ (623/1000/Real.sqrt v) * periodic L t (x+y) := by
  have ht₀ : 0 < t := by linarith only [ht]
  rcases le_total v 1024 with h|h
  · apply (arch_near_line hh hl ht ht' hv hw h hs x y hr).trans
    apply mul_le_mul_of_nonneg_right _ (periodic_pos ht₀ _).le
    rw [le_div_iff₀ (by positivity)]
    linarith only [skellam_peak hv]
  have hv' : 32 ≤ Real.sqrt v := (Real.le_sqrt (by norm_num) hv.le).mpr (by linarith only [h])
  have hm : 3+ (33/10) * Real.sqrt v ≤ Real.sqrt (4*Real.pi*v) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    linarith only [Real.sq_sqrt hv.le, mul_le_mul_of_nonneg_right Real.pi_gt_d4.le hv.le,
      mul_le_mul_of_nonneg_right hv' (Real.sqrt_nonneg v),h]
  apply (arch_line hh hl ht ht' hv hw hs x y hr).trans
  apply mul_le_mul_of_nonneg_right _ (periodic_pos ht₀ _).le
  rw [le_div_iff₀ (by positivity)]
  linarith only [central_upper hv, mul_le_mul_of_nonneg_right hm (skellam_nn hv.le 0)]

def peakCap (t : ℝ) := (26/100)/(max (2/5) t * Real.sqrt (max (2/5) t))

theorem peakCap_pos (t : ℝ) : 0 < peakCap t := by
  have h : 0 < max (2/5) t := lt_max_of_lt_left (by norm_num)
  unfold peakCap
  positivity

theorem peakCap_anti : Antitone peakCap := by
  intro s t ht
  have hh := max_le_max_left (2/5) ht
  have h : 0 < max (2/5) s := lt_max_of_lt_left (by norm_num)
  unfold peakCap
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul hh (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg _) (h.le.trans hh))

theorem peak_le' {h v w : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    (ht : 500000 ≤ v+w) (ht' : v+w ≤ 4*h^2) (hv : 0 ≤ v) (hw : v ≤ w)
    {x y : Site L} (hr : CloseFor (v+w) x y) (z : Site L) :
    arch v w x y z ≤ peakCap v := by
  have hw' : 0 < w := by linarith
  have ht₀ : 0 < v+w := by linarith
  have h₀ : arch v w x y z ≤ 1 :=
    (single_le_sum (fun b _ => arch_pos hv hw'.le x y b) (mem_univ z)).trans_eq (arch_sum ht₀ x y)
  rcases le_total v (2/5) with hs|hs
  · rw [peakCap,max_eq_left hs]
    have hl' : Real.sqrt (2/5) ≤ 64/100 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    apply h₀.trans
    rw [le_div_iff₀ (by positivity)]
    linarith only [hl']
  have hv' : 0 < v := by linarith
  have hs' : ((623/1000)/Real.sqrt v)^3 ≤ peakCap v := by
    rw [peakCap,max_eq_right hs,div_pow,pow_succ (Real.sqrt v),Real.sq_sqrt hv]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  apply le_trans _ hs'
  unfold arch
  apply (div_le_iff₀ (walk_strict ht₀ x y)).mpr
  rw [walk_product hv,walk_product hw'.le,walk_product ht₀.le,← prod_mul_distrib]
  have he : ((623/1000)/Real.sqrt v)^3 = ∏ _j : Fin 3, (623/1000)/Real.sqrt v := by simp [div_pow]
  rw [he,← prod_mul_distrib]
  apply prod_le_prod₀
  · exact fun _ _ => mul_nonneg (periodic_pos hv' _).le (periodic_pos hw' _).le
  intro j _
  have hh' : (z-x) j + (y-z) j = (y-x) j := by simp
  simpa only [hh'] using sharp_line hh hl ht ht' hv' hw rfl ((z-x) j) ((y-z) j)
    (by rw [hh'];exact hr j)

theorem peak_le {h v w : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    (ht : 500000 ≤ v+w) (ht' : v+w ≤ 4*h^2) (hv : 0 ≤ v) (hw : 0 ≤ w)
    {x y : Site L} (hr : CloseFor (v+w) x y) (z : Site L) :
    arch v w x y z ≤ peakCap (min v w) := by
  rcases le_total v w with he|he
  · rw [min_eq_left he]
    exact peak_le' hh hl ht ht' hv he hr z
  rw [min_eq_right he,← arch_symm]
  exact peak_le' hh hl (by rwa [add_comm]) (by rwa [add_comm]) hw he
    (by rw [add_comm];exact hr.symm) z

end BH

end
