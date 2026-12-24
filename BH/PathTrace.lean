module

public import BH.ChoicesOfPaths
public import BH.LocalDensity

/-!
# Repulsive path weights, mesh limits and marked observations
-/

@[expose] public section
noncomputable section

/-!
## Finite product approximation for sub-Markov semigroups
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

variable {ι : Type} [Fintype ι]

structure Subkernel (A : SqR ι) : Prop where
  pos : ∀ i j, 0 ≤ A i j
  row : ∀ i, ∑ j, A i j ≤ 1

theorem Subkernel.mul {A D : SqR ι} (hA : Subkernel A) (hD : Subkernel D) : Subkernel (A*D) where
  pos i j := sum_nonneg fun k _ => mul_nonneg (hA.pos i k) (hD.pos k j)
  row i := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum]
    exact (sum_le_sum fun k _ => mul_le_of_le_one_right (hA.pos i k) (hD.row k)).trans (hA.row i)

theorem Subkernel.left {A D : SqR ι} (hA : Subkernel A)
    {a : ℝ} (ha : 0 ≤ a) (hD : ∀ i j, |D i j| ≤ a) (i j : ι) : |(A*D) i j| ≤ a := by
  rw [Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_of_le_one_left ha (hA.row i))
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul,abs_of_nonneg (hA.pos i k)]
  exact mul_le_mul_of_nonneg_left (hD k j) (hA.pos i k)

theorem Subkernel.right {A D : SqR ι} (hA : Subkernel Aᵀ)
    {a : ℝ} (ha : 0 ≤ a) (hD : ∀ i j, |D i j| ≤ a) (i j : ι) : |(D*A) i j| ≤ a := by
  change |(D*A)ᵀ j i| ≤ a
  rw [transpose_mul]
  exact hA.left ha (fun k l => hD l k) j i

variable [DecidableEq ι]

theorem subkernel_one (ι : Type) [Fintype ι] [DecidableEq ι] : Subkernel (1 : SqR ι) := by
  constructor
  · intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  intro i
  simp [Matrix.one_apply]

theorem Subkernel.pow {A : SqR ι} (ha : Subkernel A) (n : ℕ) : Subkernel (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact subkernel_one _
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem subkernel_diff {A D : SqR ι} (ha : Subkernel A) (hd : Subkernel Dᵀ)
    {a : ℝ} (hp : 0 ≤ a) (he : ∀ i j, |A i j - D i j| ≤ a) (n : ℕ) (i j : ι) :
    |(A^n) i j - (D^n) i j| ≤ n*a := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    have hu : A^(n+1)-D^(n+1) = A^n*(A-D)+(A^n-D^n)*D := by
      rw [pow_succ,pow_succ,Matrix.mul_sub,Matrix.sub_mul]
      abel
    rw [← Matrix.sub_apply,hu,Matrix.add_apply,Nat.cast_succ,add_mul,one_mul,add_comm _ a]
    exact (abs_add_le _ _).trans (add_le_add
      ((ha.pow n).left hp he i j) (hd.right (by positivity) ih i j))

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tangent_mesh {f g : ℝ → ℝ} {u : ℝ} (hf : HasDerivAt f u 0)
    (hg : HasDerivAt g u 0) (he : f 0 = g 0) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (n:ℝ) * (f (t/n) - g (t/n))) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => t / n) atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_pos ht (Nat.cast_pos.mpr hn)).ne'
  have hh := (hasDerivAt_iff_tendsto_slope_zero.mp (hf.fun_sub hg)).comp hn
  simp only [Function.comp_def,smul_eq_mul,zero_add,he,sub_self,sub_zero] at hh
  have hk := hh.const_mul t
  simpa only [mul_zero,inv_div,← mul_assoc,mul_div_cancel₀ _ ht.ne'] using hk

theorem thermal_pow {A : SqR ι} (ha : Aᵀ = A) (t : ℝ) (n : ℕ) :
    thermal A t ^ n = thermal A (n*t) := by
  induction n with
  | zero => simp [evolution_zero]
  | succ n ih => rw [pow_succ,ih,← thermal_add ha,Nat.cast_succ,add_mul,one_mul]

theorem tangent_limit {A : ℝ → SqR ι} {D : SqR ι}
    (ha : ∀ t, 0 ≤ t → Subkernel (A t)) (hi : A 0 = 1) (hd : Dᵀ = D)
    (he : ∀ t, 0 ≤ t → Subkernel (thermal D t)ᵀ)
    (h : MatrixDeriv A (-D) 0) {t : ℝ} (ht : 0 < t) (i j : ι) :
    Tendsto (fun n : ℕ => (A (t/n)^n) i j) atTop (𝓝 (thermal D t i j)) := by
  have hf := thermal_left hd 0
  rw [evolution_zero,Matrix.mul_one] at hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : ∀ᶠ n : ℕ in atTop, ∀ k l, |(n:ℝ) * (A (t/n) k l - thermal D (t/n) k l)| < ε/2 := by
    rw [Filter.eventually_all]
    intro k
    rw [Filter.eventually_all]
    intro l
    have hl := (tangent_mesh (h k l) (hf k l) (by rw [hi,evolution_zero]) ht).abs
    rw [abs_zero] at hl
    exact hl.eventually (eventually_lt_nhds (half_pos hε))
  filter_upwards [hh,eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have hu k l : |A (t/n) k l - thermal D (t/n) k l| ≤ ε/2/n := by
    rw [le_div_iff₀ hp,mul_comm,← abs_of_pos hp,← abs_mul,abs_of_pos hp]
    exact (hn k l).le
  have hc := subkernel_diff (ha (t/n) (by positivity)) (he _ (by positivity))
    (by positivity) hu n i j
  rw [thermal_pow hd,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne'] at hc
  rw [Real.dist_eq]
  exact hc.trans_lt (half_lt_self hε)

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem thermal_kill {A : SqR ι} (ha : Aᵀ = A)
    (ho : ∀ i j, i ≠ j → A i j ≤ 0) (hs : ∀ i, 0 ≤ ∑ j, A i j)
    {t : ℝ} (ht : 0 ≤ t) : Subkernel (thermal A t) where
  pos := thermal_nonneg ho ht
  row i := by
    let f := fun s => ∑ j, thermal A s i j
    let d := fun s => ∑ j, (-(thermal A s * A)) i j
    have hd (s) : HasDerivAt f (d s) s :=
      HasDerivAt.fun_sum fun j _ => thermal_right ha s i j
    have hh : AntitoneOn f (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).hasDerivWithinAt) ?_
      intro s h
      have hp := interior_subset h
      unfold d
      simp only [Matrix.neg_apply,sum_neg_distrib,Matrix.mul_apply,neg_nonpos]
      rw [sum_comm]
      simp only [← mul_sum]
      exact sum_nonneg fun k _ => mul_nonneg (thermal_nonneg ho hp i k) (hs k)
    simpa [f,evolution_zero,Matrix.one_apply] using hh (Set.self_mem_Ici) ht ht

end

end BH

end

/-!
## Exponential moments in the remaining-particle sectors
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N j : ℕ} {g β h d : ℝ} {p : Landscape L}

theorem exp_tail_sum {Ω : Type} [Fintype Ω] (p X : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hu : ∑ x, p x = 1) (C : ℝ)
    (ht : ∀ K, C ≤ K → (∑ x, if K ≤ X x then p x else 0) ≤ Real.exp (-2*(K-C))) :
    ∑ x, p x * Real.exp (X x) ≤ Real.exp (C+3) := by
  let H (n : ℕ) (x : Ω) := p x * Real.exp (min (X x) (C+n))
  have hh (n : ℕ) : ∑ x, H n x ≤ Real.exp C + Real.exp (C+1) * (2-2*(1/2:ℝ)^n) := by
    induction n with
    | zero =>
      simp only [pow_zero,mul_one,sub_self,mul_zero,add_zero]
      calc
        _ ≤ ∑ x, p x * Real.exp C := by
          apply sum_le_sum
          intro x _
          apply mul_le_mul_of_nonneg_left _ (hp x)
          rw [Nat.cast_zero,add_zero]
          exact Real.exp_le_exp.mpr (min_le_right _ _)
        _ = _ := by rw [← sum_mul,hu,one_mul]
    | succ n ih =>
      have he (x : Ω) : H (n+1) x ≤ H n x +
          (if C+n ≤ X x then p x else 0) * Real.exp (C+n+1) := by
        unfold H
        split_ifs with hx
        · apply le_add_of_nonneg_of_le (mul_nonneg (hp _) (Real.exp_pos _).le)
          apply mul_le_mul_of_nonneg_left _ (hp x)
          apply Real.exp_le_exp.mpr
          rw [Nat.cast_add_one,← add_assoc]
          exact min_le_right _ _
        · have hl : X x ≤ C+n := le_of_not_ge hx
          rw [zero_mul,add_zero,min_eq_left (by push_cast; linarith),min_eq_left hl]
      apply (sum_le_sum (fun x _ => he x)).trans
      rw [sum_add_distrib,← sum_mul]
      apply (add_le_add ih (mul_le_mul_of_nonneg_right
        (ht _ (le_add_of_nonneg_right (Nat.cast_nonneg n))) (Real.exp_pos _).le)).trans
      rw [← Real.exp_add,show -2*(C+n-C)+(C+n+1) = C+1+n*(-1:ℝ) by ring,
        Real.exp_add (C+1),Real.exp_nat_mul,pow_succ]
      have hx : Real.exp (-1) ≤ 1/2 := by
        rw [Real.exp_neg,← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hx n)
        (Real.exp_pos (C+1)).le]
  obtain ⟨n,hn⟩ := exists_nat_gt ((∑ x, |X x|) - C)
  have he : (fun x => p x * Real.exp (X x)) = H n := by
    ext x
    unfold H
    have hh' := single_le_sum (f := fun y => |X y|) (fun _ _ => abs_nonneg _) (mem_univ x)
    rw [min_eq_left (by linarith only [hn,le_abs_self (X x),hh'])]
  rw [he]
  apply (hh n).trans
  have hr : 7 ≤ Real.exp 3 := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num : (7:ℝ) ≤ 2^3)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] : 2 ≤ Real.exp 1) 3)
  rw [Real.exp_add,Real.exp_add]
  linarith only [Real.exp_pos C,mul_le_mul_of_nonneg_left hr (Real.exp_pos C).le,
    mul_lt_mul_of_pos_left Real.exp_one_lt_d9 (Real.exp_pos C),
    show 0 ≤ Real.exp C * Real.exp 1 * (1/2:ℝ)^n by positivity]

theorem Scale.remaining_density (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (hj : 3*N ≤ 4*j) (hj' : j ≤ N) (w : Landscape L)
    (hw : ∀ x, |w x| ≤ g*rho L N / 100000) (x : Site L) :
    occupationMean j g β w x ≤ 101/100 * rho L N := by
  have ht := s.density_iter hl hb w hw (j := j-N/4) (by omega) (N/4) (by omega) x
  rw [Nat.sub_add_cancel (by omega : N/4 ≤ j)] at ht
  have hh : h ≤ L+3 := by linarith only [s.pos,hl]
  have hp : (0:ℝ) < N := by exact_mod_cast s.number
  have hc : (N:ℝ) ≤ 4*(((N/4:ℕ):ℝ)+1) := by
    exact_mod_cast (by omega : N ≤ 4*(N/4+1))
  have hd : 2560000 ≤ rho L N * (N:ℝ)^3 := by
    linarith only [s.many hh,mul_le_mul_of_nonneg_right (s.mass_size hh) hp.le]
  have hu : (N:ℝ)/(((N/4:ℕ):ℝ)+1)^4 ≤ rho L N / 10000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hd hp.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hc 4) s.ρ.le]
  linarith only [ht,hu,s.ρ]

theorem Scale.remaining_gap (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (hj : 3*N ≤ 4*j) (hj' : j ≤ N) (v : Landscape L)
    (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, v x ≤ g*rho L N / 100000) :
    pot (extH j g (0 : Landscape L)) β - pot (extH j g (-v)) β ≤
      101/100 * rho L N * ∑ x, v x := by
  have hh := s.pos
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  apply (pot_comparison (ext_symm j g (-v)) (ext_symm j g (0 : Landscape L)) hp).trans
  have he : extH j g (0 : Landscape L) - extH j g (-v) = diagonal (countW v) := by
    rw [ext_field j g (-v)]
    have hc : countW (N := j) (-v) = (fun m => - countW v m) := by
      ext m
      simp only [countW,Pi.neg_apply,neg_mul,sum_neg_distrib]
    rw [hc,← diagonal_neg]
    abel
  rw [he]
  change testAvg g β (-v) (countW (N := j) v) ≤ _
  rw [field_linear,mul_comm (101/100 * rho L N),sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (s.remaining_density hl hb hj hj' (-v)
      (fun y => by rw [Pi.neg_apply,abs_neg,abs_of_nonneg (hv y)]; exact hw y) x) (hv x)

structure Mild (N : ℕ) (g : ℝ) (p : Landscape L) (d : ℝ) : Prop where
  lo : ∀ x, 0 ≤ p x
  hi : ∀ x, p x ≤ 1/1000
  pay : ∀ x, d * p x + 8 * fgrad p x ≤ g * rho L N / 100000
  mean : 8 * (∑ x, fgrad p x) ≤ d / 200 * ∑ x, p x

theorem Scale.mild_tail (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (hj : 3*N ≤ 4*j) (hj' : j ≤ N) (hm : Mild N g p d) (hd : 1000 ≤ β*d)
    {K : ℝ} (hk : 1031/1000 * (rho L N * ∑ x, p x) ≤ K) :
    canonicalProb (N := j) g β⁻¹ (fun m => K ≤ 101/100 * countW p m) ≤
      Real.exp (-2*(K - 1031/1000 * (rho L N * ∑ x, p x))) := by
  have hh := s.pos
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hz : 0 < d := pos_of_mul_pos_right (by linarith only [hd] : 0 < β*d) hp.le
  have hρ := s.ρ
  have hs := sum_nonneg (s := univ) fun x _ => hm.lo x
  have hk' : 0 ≤ K := le_trans (by positivity) hk
  let v := fun x => d*p x + 8*fgrad p x
  have hv (x) : 0 ≤ v x := add_nonneg (mul_nonneg hz.le (hm.lo x))
    (mul_nonneg (by positivity) (fgrad_pos p x))
  have hf := s.remaining_gap hl hb hj hj' v hv hm.pay
  have hv' : ∑ x, v x ≤ 1005/1000*d*∑ x, p x := by
    simp only [v,sum_add_distrib,← mul_sum]
    linarith only [hm.mean]
  have hc : pot (extH j g (0 : Landscape L)) β - pot (extH j g (-v)) β ≤
      d * (1016/1000 * rho L N * ∑ x, p x) := by
    linarith only [hf,mul_le_mul_of_nonneg_left hv' hρ.le,
      mul_nonneg (mul_nonneg hz.le hρ.le) hs]
  rw [show (fun m : Fock L j => K ≤ 101/100 * countW p m) =
      (fun m => 100/101*K ≤ countW p m) from by ext; constructor <;> intro hu <;> linarith]
  have ha : β * (-d*(1016/1000 * rho L N * (∑ x, p x) + K/250) +
      pot (extH j g (0 : Landscape L)) β - pot (extH j g (-v)) β) + 2*2*(100/101*K) ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_left hc hp.le,mul_le_mul_of_nonneg_right hd hk',hk']
  refine (upper_deviation j g hp (by norm_num : (0:ℝ) ≤ 2) hz.le p (by positivity)
    ?_ (-v) ?_ (by positivity) ha).trans ?_
  · intro x y
    rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul,abs_le]
    constructor <;> linarith only [hm.lo x,hm.lo y,hm.hi x,hm.hi y]
  · intro x
    rw [Pi.neg_apply]
    unfold v
    exact le_of_eq (by ring)
  · apply Real.exp_le_exp.mpr
    linarith only [hk,mul_nonneg hρ.le hs]

def tiltCost (N : ℕ) (g β : ℝ) (p : Landscape L) :=
  testAvg g β (0 : Landscape L) (N := N) (fun m => Real.exp (101/100 * countW p m))

theorem Scale.tilt_le (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (hj : 3*N ≤ 4*j) (hj' : j ≤ N) (hm : Mild N g p d) (hd : 1000 ≤ β*d) :
    tiltCost j g β p ≤ Real.exp (1031/1000 * (rho L N * ∑ x, p x) + 3) := by
  have hh := s.pos
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  rw [tiltCost,testAvg_diag]
  apply exp_tail_sum _ (fun m => 101/100 * countW p m)
    (Gibbs_pos_diag g hp.le _) (Gibbs_trace (ext_symm _ _ _) _)
  intro K hk
  rw [ext_state L j g hp]
  exact s.mild_tail hl hb hj hj' hm hd hk

theorem Mild.thin {k : ℕ} (hm : Mild N g p d) (hj : j ≤ 3*k) (hb : 0 ≤ β) :
    tiltCost j g β p ≤ Real.exp (k/100:ℝ) := by
  apply testAvg_le g hb
  intro m
  apply Real.exp_le_exp.mpr
  have hh : countW p m ≤ (1/1000:ℝ)*j := by
    have he : ∑ x, (occ m x : ℝ) = j := by exact_mod_cast occupation_sum m
    unfold countW
    rw [← he,mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hm.hi x) (Nat.cast_nonneg _)
  have ht : (j:ℝ) ≤ 3*k := by exact_mod_cast hj
  linarith only [hh,ht,Nat.cast_nonneg (α := ℝ) k]

end BH

end

/-!
## Uniform energy cost of extracting any number of labelled particles
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

variable {g β h : ℝ} {j k : ℕ}

theorem Scale.lower_any (s : Scale L N g h) (hb : 2^18*h^2 ≤ β) (j : ℕ) :
    -(errorScale L N g / 40) ≤ pot (extH j g (0 : Landscape L)) β := by
  have hh := s.pos
  have hβ : h^2 ≤ β := by linarith only [hb,sq_nonneg h]
  have hp : 0 < β := (pow_pos hh 2).trans_le hβ
  have hc : 7/2 * volume L / h^3 / β ≤ errorScale L N g / 40 := by
    rw [div_le_iff₀ hp, s.volume_eq]
    apply le_trans _ (mul_le_mul_of_nonneg_left hβ (div_nonneg s.error_pos.le (by norm_num)))
    rw [div_mul_eq_mul_div (errorScale L N g),mul_comm (errorScale _ _ _),s.rescaled]
    have hg := s.coupling
    have hn : (0:ℝ) < N := by exact_mod_cast s.number
    field_simp
    linarith only [s.size]
  have he := ext_energy j g hp hh (by linarith only [hb,sq_nonneg h]) (0 : Landscape L)
  have hw := testAvg_nonneg j g hp.le (0 : Landscape L) (countW (0 : Landscape L))
    (fun m => by rw [count_zero])
  have ht := testAvg_nonneg j g hp.le (0 : Landscape L) (@pairs L j) pairs_nonneg
  linarith only [he,hw,mul_nonneg s.coupling.le ht,meanK_nonneg j g β (0 : Landscape L),hc]

theorem Scale.pot_remove (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (hk : j+k = N) :
    pot (extH N g (0 : Landscape L)) β - pot (extH j g (0 : Landscape L)) β ≤
      1001/1000 * (g*rho L N)*k := by
  have hu := mul_pos s.coupling s.ρ
  by_cases hj : N ≤ 2*j
  · have hi : ∀ m ≤ k, pot (extH (j+m) g (0 : Landscape L)) β -
        pot (extH j g (0 : Landscape L)) β ≤ 1001/1000 * (g*rho L N)*m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro hm
        have hd := s.half_insert hl hb (0 : Landscape L)
          (fun x => by rw [Pi.zero_apply,abs_zero]; positivity)
          (show N ≤ 2*(j+m) by omega) (by omega)
        unfold increment at hd
        rw [← Nat.add_assoc,Nat.cast_succ]
        linarith only [hd,ih (by omega)]
    subst N
    exact hi k le_rfl
  have hp : 0 < β := lt_of_lt_of_le (by have := s.pos; positivity) hb
  have ht := ext_trial N g hp (0 : Landscape L)
  simp only [Pi.zero_apply,sum_const_zero,mul_zero,add_zero,trial_rho] at ht
  have hkn : (N:ℝ) ≤ 2*k := by exact_mod_cast (by omega : N ≤ 2*k)
  have he := s.lower_any hb j
  unfold errorScale at he
  linarith only [ht,he,mul_le_mul_of_nonneg_left hkn hu.le,
    mul_le_mul_of_nonneg_right s.small (mul_nonneg hu.le (Nat.cast_nonneg (α := ℝ) N)),
    div_nonneg (mul_nonneg s.coupling.le (Nat.cast_nonneg (α := ℝ) N))
      (show 0 ≤ 2 * volume L by have := volume_pos L; positivity),
    mul_nonneg hu.le (Nat.cast_nonneg (α := ℝ) N)]

variable {d : ℝ} {p : Landscape L}

def sectorZ (L N : ℕ) (g β : ℝ) := total (extH N g (0 : Landscape L)) β

theorem sector_pos (L N : ℕ) (g β : ℝ) : 0 < sectorZ L N g β :=
  total_pos (ext_symm _ _ _) _

theorem sector_eq (L N : ℕ) (g : ℝ) (hb : 0 < β) :
    sectorZ L N g β = Real.exp (-(β * pot (extH N g (0 : Landscape L)) β)) := by
  rw [Real.exp_neg,← one_div,eq_div_iff (Real.exp_pos _).ne',mul_comm]
  exact total_gap (ext_symm _ _ _) hb

def slabEnergy (L N : ℕ) (g : ℝ) := 101/100 * (g * rho L N)
def slabCost (N : ℕ) (p : Landscape L) :=
  Real.exp (1031/1000 * (rho L N * ∑ x, p x) + 3)

theorem slabCost_pos (N : ℕ) (p : Landscape L) : 0 < slabCost N p := Real.exp_pos _

theorem Scale.slab_discount (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (hk : j+k = N) (hm : Mild N g p d) (hd : 1000 ≤ β*d) :
    Real.exp (-(β*(slabEnergy L N g * k))) * sectorZ L j g β * tiltCost j g β p ≤
      Real.exp (-2000:ℝ)^k * (sectorZ L N g β * slabCost N p) := by
  have hh := s.pos
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hu := mul_pos s.coupling s.ρ
  have hρ := s.ρ
  have hs := sum_nonneg (s := univ) fun x _ => hm.lo x
  have ha : 1 ≤ slabCost N p := Real.one_le_exp_iff.mpr (by positivity)
  have ht : tiltCost j g β p ≤ Real.exp (k/100:ℝ) * slabCost N p := by
    by_cases hj : 3*N ≤ 4*j
    · exact (s.tilt_le hl hb hj (by omega) hm hd).trans
        (le_mul_of_one_le_left (slabCost_pos _ _).le (Real.one_le_exp_iff.mpr (by positivity)))
    exact (hm.thin (by omega) hp.le).trans (le_mul_of_one_le_right (Real.exp_pos _).le ha)
  have he : 2^18 ≤ β*(g*rho L N) := by
    linarith only [mul_le_mul_of_nonneg_right hb hu.le,s.identity]
  apply (mul_le_mul_of_nonneg_left ht (mul_nonneg (Real.exp_pos _).le (sector_pos _ _ _ _).le)).trans
  rw [← mul_assoc _ _ (slabCost N p),← mul_assoc _ _ (slabCost N p),sector_eq _ _ _ hp,sector_eq _ _ _ hp]
  apply mul_le_mul_of_nonneg_right _ (slabCost_pos _ _).le
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  unfold slabEnergy
  linarith only [mul_le_mul_of_nonneg_left (s.pot_remove hl hb hk) hp.le,
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) k),Nat.cast_nonneg (α := ℝ) k]

end BH

end

/-!
## Norms and full partition product of the auxiliary modes
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def prodW (p : Landscape L) (m : Fock L N) := ∏ x, p x ^ occ m x

theorem prodW_labels (p : Landscape L) (X : Labels L N) :
    prodW p (pack X) = ∏ i, p (X i) := by
  rw [prodW,← prod_fiberwise univ X (fun i => p (X i))]
  apply prod_congr rfl
  intro x _
  rw [occ_pack,← prod_const]
  apply prod_congr rfl
  exact fun i hi => congrArg p (mem_filter.mp hi).2.symm

theorem prodW_mul (p z : Landscape L) (m : Fock L N) :
    prodW (fun x => p x * z x) m = prodW p m * prodW z m := by
  simp [prodW,mul_pow,prod_mul_distrib]

theorem prodW_scale (p : Landscape L) (c : ℝ) (m : Fock L N) :
    prodW (fun x => c * p x) m = c^N * prodW p m := by
  obtain ⟨X,rfl⟩ := pack_surjective L N m
  simp [prodW_labels,prod_mul_distrib]

theorem prodW_exp (p : Landscape L) (m : Fock L N) :
    prodW (fun x => Real.exp (p x)) m = Real.exp (countW p m) := by
  rw [prodW,countW,Real.exp_sum]
  apply prod_congr rfl
  intro x _
  rw [← Real.exp_nat_mul,mul_comm]

theorem prodW_nn {p : Landscape L} (hp : ∀ x, 0 ≤ p x) (m : Fock L N) : 0 ≤ prodW p m :=
  prod_nonneg fun x _ => pow_nonneg (hp x) _

theorem prodW_le {p : Landscape L} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, p x ≤ 1)
    (m : Fock L N) : prodW p m ≤ 1 :=
  prod_le_one₀ (fun x _ => pow_nonneg (hp x) _) fun x _ => pow_le_one₀ (hp x) (hq x)

theorem lift_diagonal (N : ℕ) (p : Landscape L) :
    liftAll N (diagonal p) = diagonal (fun X => prodW p (pack X)) := by
  ext X Y
  by_cases h : X = Y
  · subst Y
    simp [liftAll,tens,prodW_labels]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [diagonal_apply_ne _ h]
  exact prod_eq_zero (mem_univ i) (diagonal_apply_ne _ hi)

theorem induced_diagonal (N : ℕ) (p : Landscape L) :
    induced N (diagonal p) = diagonal (prodW p) := by
  rw [induced,lift_diagonal,Matrix.mul_assoc]
  have he : diagonal (fun X : Labels L N => prodW p (pack X)) * B L N =
      B L N * (diagonal (prodW p) : Op L N) := by
    ext X m
    rw [diagonal_mul,mul_diagonal,B,Matrix.of_apply]
    split_ifs with h
    · rw [h,mul_comm]
    · simp
  rw [he,← Matrix.mul_assoc,B_isometry,Matrix.one_mul]

theorem induced_mul (N : ℕ) (A D : Orb L) :
    induced N (A*D) = induced N A * induced N D := by
  change _ = ((B L N)ᵀ * liftAll N A * B L N) * induced N D
  rw [Matrix.mul_assoc,induced_B,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (liftAll N A) (liftAll N D)]
  have hh : liftAll N A * liftAll N D = liftAll N (A*D) :=
    tens_mul (fun _ => A) (fun _ => D)
  rw [hh,induced]

variable {ι : Type} [Fintype ι]

def contraction (R : SqR ι) : Prop :=
  ∀ v : ι → ℝ, ∑ i, (R *ᵥ v) i ^ 2 ≤ ∑ i, v i ^ 2

def hsq (R : SqR ι) := (Rᵀ * R).trace

theorem hsq_sum (R : SqR ι) : hsq R = ∑ i, ∑ j, R j i ^ 2 := by
  simp only [hsq,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]

theorem hsq_transpose (R : SqR ι) : hsq Rᵀ = hsq R := by
  rw [hsq,transpose_transpose,trace_mul_comm,hsq]

theorem hsq_nn (R : SqR ι) : 0 ≤ hsq R := by
  rw [hsq_sum]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable [DecidableEq ι]

theorem hsq_modes {R U : SqR ι} (hu : Uᵀ * U = 1)
    {a : ι → ℝ} (he : Rᵀ * R = U * diagonal a * Uᵀ) :
    hsq R = ∑ i, a i := by
  rw [hsq,he,trace_mul_cycle,hu,Matrix.one_mul,trace_diagonal]

theorem square_modes {R U : SqR ι} {a : ι → ℝ} (he : Rᵀ * R = U * diagonal a * Uᵀ)
    (v : ι → ℝ) : ∑ i, (R *ᵥ v) i ^ 2 = ∑ i, a i * (Uᵀ *ᵥ v) i ^ 2 := by
  have hh : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ (Rᵀ*R) *ᵥ v := by
    rw [← mulVec_mulVec,dotProduct_mulVec v,vecMul_transpose]
  rw [he,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec v,← mulVec_transpose] at hh
  simp only [dotProduct,mulVec_diagonal] at hh
  simpa only [sq,mul_left_comm _ (a _)] using hh

theorem square_mode_bounds {R U : SqR ι} (hr : contraction R) (hu : Uᵀ * U = 1)
    {a : ι → ℝ} (he : Rᵀ * R = U * diagonal a * Uᵀ) (i : ι) :
    0 ≤ a i ∧ a i ≤ 1 := by
  have hx : Uᵀ *ᵥ U.col i = Pi.single i 1 := by
    rw [← Matrix.mulVec_single_one, mulVec_mulVec,hu,one_mulVec]
  have ht := square_modes he (U.col i)
  rw [hx] at ht
  have he' : ∑ j, (R *ᵥ U.col i) j ^ 2 = a i := by
    simpa [Pi.single_apply] using ht
  rw [← he']
  exact ⟨sum_nonneg fun _ _ => sq_nonneg _,(hr _).trans_eq (orth_cols hu i)⟩

theorem induced_square {R U : Orb L} {a : Landscape L}
    (he : Rᵀ * R = U * diagonal a * Uᵀ) (k : ℕ) :
    (induced k R)ᵀ * induced k R =
      induced k U * diagonal (prodW a) * (induced k U)ᵀ := by
  rw [induced_transpose,← induced_mul,he,induced_mul,induced_mul,induced_diagonal,
    induced_transpose]

theorem induced_contraction {R : Orb L} (hr : contraction R) (k : ℕ) :
    contraction (induced k R) := by
  obtain ⟨U,a,hu,he⟩ := split_real (A := Rᵀ * R) (by rw [transpose_mul,transpose_transpose])
  have hp := square_mode_bounds hr hu he
  have hv := induced_ortho k hu
  intro v
  rw [square_modes (induced_square he k)]
  apply le_trans _ (sum_sq_isometry (induced k U)ᵀ
    (by rw [transpose_transpose]; exact mul_eq_one_comm.mp hv) v).le
  exact sum_le_sum fun m _ => mul_le_of_le_one_left (sq_nonneg _)
    (prodW_le (fun x => (hp x).1) (fun x => (hp x).2) m)

abbrev AllFock (L N : ℕ) := Σ k : Fin (N+1), Fock L k.val

def occupancyCode (m : AllFock L N) (x : Site L) : Fin (N+1) :=
  ⟨occ m.2 x, lt_of_le_of_lt ((Multiset.count_le_card x _).trans_eq m.2.property) m.1.isLt⟩

theorem code_unique : Function.Injective (occupancyCode (L := L) (N := N)) := by
  rintro ⟨k,m⟩ ⟨l,n⟩ h
  have ht (x) : occ m x = occ n x := congrArg Fin.val (congrFun h x)
  have hk : k = l := Fin.ext (by rw [← occupation_sum m,← occupation_sum n]; simp only [ht])
  subst l
  have hm : m = n := Sym.ext (Multiset.ext.mpr ht)
  subst n
  rfl

theorem grand_product (N : ℕ) {p : Landscape L} (hp : ∀ x, 0 ≤ p x) :
    (∑ k ∈ range (N+1), ∑ m : Fock L k, prodW p m) ≤
      ∏ x, ∑ k : Fin (N+1), p x ^ k.val := by
  let f := fun F : Site L → Fin (N+1) => ∏ x, p x ^ (F x).val
  rw [Fintype.prod_sum (κ := fun _ : Site L => Fin (N+1))]
  apply le_trans _ (sum_le_univ_sum_of_nonneg
    (s := univ.image (occupancyCode (L := L) (N := N)))
    (f := f) (fun F => prod_nonneg fun x _ => pow_nonneg (hp x) _))
  rw [sum_image code_unique.injOn,Fintype.sum_sigma]
  exact (Fin.sum_univ_eq_sum_range (fun k => ∑ m : Fock L k, prodW p m) (N+1)).symm.le

theorem geom_exp {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) (N : ℕ) :
    ∑ i : Fin (N+1), x^i.val ≤ Real.exp (2*x) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => x^i)]
  apply le_trans _ (Real.add_one_le_exp _)
  apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith)
  rw [geom_sum_mul_neg]
  nlinarith only [mul_nonneg hx (sub_nonneg.mpr hu),pow_nonneg hx (N+1)]

theorem grand_hsq {R : Orb L} (hr : contraction R) (N : ℕ)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    ∑ k ∈ range (N+1), z^k * hsq (induced k R) ≤ Real.exp (2*z * hsq R) := by
  obtain ⟨U,a,hu,he⟩ := split_real (A := Rᵀ * R) (by rw [transpose_mul,transpose_transpose])
  have hp := square_mode_bounds hr hu he
  calc
    _ = ∑ k ∈ range (N+1), ∑ m : Fock L k, prodW (fun x => z*a x) m := by
      refine sum_congr rfl fun k _ => ?_
      rw [hsq_modes (induced_ortho k hu) (induced_square he k),mul_sum]
      exact sum_congr rfl fun m _ => (prodW_scale a z m).symm
    _ ≤ _ := by
      apply (grand_product N (fun x => mul_nonneg hz (hp x).1)).trans
      rw [hsq_modes hu he,mul_sum,Real.exp_sum]
      refine prod_le_prod₀ (fun x _ => sum_nonneg fun i _ => pow_nonneg
        (mul_nonneg hz (hp x).1) _) fun x _ => ?_
      rw [mul_assoc]
      exact geom_exp (mul_nonneg hz (hp x).1) ((mul_le_of_le_one_right hz (hp x).2).trans hz') N

end BH

end

/-!
## Comparison of a time slab with two endpoint tests and a reverse trace
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

theorem scalar_slab {β r : ℝ} (hr : 0 ≤ r) (hr' : 2*r ≤ β) (e d x y : ℝ) :
    2*(weight e (β-r)*(x*(weight d r * y))) ≤
      weight e β * (x*x) + weight e β * (y*y) + weight d β * (y*y) := by
  let a := weight e β
  let b := weight d β
  let c := weight e (β-r) * weight d r
  have ha : 0 < a := weight_pos _ _
  have hb : 0 < b := weight_pos _ _
  have hh : c^2 ≤ a*(a+b) := by
    rw [sq,mul_add]
    rcases le_total e d with he|he
    · apply le_add_of_le_of_nonneg _ (mul_nonneg ha.le hb.le)
      simp only [c,a,weight,← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left he hr]
    · apply le_add_of_nonneg_of_le (mul_nonneg ha.le ha.le) _
      simp only [c,a,b,weight,← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr he)]
  apply le_of_mul_le_mul_left _ ha
  have hx := sq_nonneg (a*x-c*y)
  have hy := mul_le_mul_of_nonneg_right hh (sq_nonneg y)
  unfold c a b at *
  linarith only [hx,hy]

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem slab_cross {A U : SqR ι} {E : ι → ℝ} (hu : Uᵀ * U = 1)
    (ha : A = U * diagonal E * Uᵀ) {D R : SqR κ} {F : κ → ℝ} (hr : Rᵀ * R = 1)
    (hd : D = R * diagonal F * Rᵀ) (β r : ℝ) (C S : Matrix κ ι ℝ) :
    (thermal A (β-r) * (Cᵀ * (thermal D r * S))).trace =
      ∑ i, ∑ j, weight (E i) (β-r)*((Rᵀ*C*U) j i * (weight (F j) r * (Rᵀ*S*U) j i)) := by
  rw [thermal_contract hu ha _ hr,thermal_form hr hd]
  have hh : Rᵀ * (R * diagonal (fun j => weight (F j) r) * Rᵀ * S) * U =
      diagonal (fun j => weight (F j) r) * (Rᵀ*S*U) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,hr,Matrix.one_mul,
      Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  simp only [hh,diagonal_mul]

theorem slab_interpolate {A : SqR ι} {D : SqR κ} (ha : Aᵀ = A) (hd : Dᵀ = D)
    {β r : ℝ} (hr : 0 ≤ r) (hr' : 2*r ≤ β) (C S : Matrix κ ι ℝ) :
    2 * (thermal A (β-r) * (Cᵀ * (thermal D r * S))).trace ≤
      (thermal A β * (Cᵀ*C)).trace + (thermal A β * (Sᵀ*S)).trace +
      (thermal D β * (S*Sᵀ)).trace := by
  obtain ⟨U,E,hu,he⟩ := split_real ha
  obtain ⟨R,F,hR,hf⟩ := split_real hd
  have hh := thermal_contract hR hf β hu Sᵀ Sᵀ
  have he' : Uᵀ * Sᵀ * R = (Rᵀ * S * U)ᵀ := by
    rw [transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  rw [transpose_transpose,he',sum_comm] at hh
  rw [slab_cross hu he hR hf,thermal_contract hu he β hR,thermal_contract hu he β hR,hh]
  simp only [transpose_apply,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => scalar_slab hr hr' _ _ _ _

end

section

open scoped Kronecker

variable {ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] in
theorem kron_trans (A : Matrix ι κ ℝ) (D : Matrix ν ν ℝ) :
    (A ⊗ₖ D)ᵀ = Aᵀ ⊗ₖ Dᵀ := rfl

theorem thermal_kron {D : SqR κ} (hd : Dᵀ = D) (ι : Type) [Fintype ι] [DecidableEq ι]
    (r a : ℝ) :
    thermal ((1 : SqR ι) ⊗ₖ D + a • 1) r =
      Real.exp (-(r*a)) • ((1 : SqR ι) ⊗ₖ thermal D r) := by
  have hs : thermal ((1 : SqR ι) ⊗ₖ D + a • 1) r =
      Real.exp (-(r*a)) • thermal ((1 : SqR ι) ⊗ₖ D) r := by
    rw [thermal,thermal,smul_add,smul_smul,neg_mul,scalar_shift]
  rw [hs]
  congr 1
  obtain ⟨U,E,hu,he⟩ := split_real hd
  have ht : ((1 : SqR ι) ⊗ₖ U)ᵀ * ((1 : SqR ι) ⊗ₖ U) = 1 := by
    rw [kron_trans,transpose_one,← mul_kronecker_mul,hu,Matrix.one_mul,one_kronecker_one]
  have hm : (1 : SqR ι) ⊗ₖ D =
      ((1 : SqR ι) ⊗ₖ U) * diagonal (fun z : ι × κ => E z.2) * ((1 : SqR ι) ⊗ₖ U)ᵀ := by
    have he' : diagonal (fun z : ι × κ => E z.2) = (1 : SqR ι) ⊗ₖ diagonal E := by
      simpa using (diagonal_kronecker_diagonal (fun _ : ι => (1:ℝ)) E).symm
    rw [he',kron_trans,transpose_one,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,
      Matrix.one_mul,← he]
  rw [thermal_form ht hm,thermal_form hu he]
  have he' : diagonal (fun z : ι × κ => weight (E z.2) r) =
      (1 : SqR ι) ⊗ₖ diagonal (fun i => weight (E i) r) := by
    simpa using (diagonal_kronecker_diagonal (fun _ : ι => (1:ℝ)) (fun i => weight (E i) r)).symm
  rw [he',kron_trans,transpose_one,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,
    Matrix.one_mul]

omit [DecidableEq ι] in
theorem contraction_kron {R : SqR ι} (hr : contraction R) (κ : Type) [Fintype κ]
    [DecidableEq κ] : contraction (R ⊗ₖ (1 : SqR κ)) := by
  intro v
  have hx (i : ι) (j : κ) : ((R ⊗ₖ (1 : SqR κ)) *ᵥ v) (i,j) =
      (R *ᵥ (fun i => v (i,j))) i := by
    simp [mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (f := fun i j => v (i,j)^2)]
  simp only [hx]
  exact sum_le_sum fun j _ => hr (fun i => v (i,j))

end

section

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

def short (A : Matrix ι κ ℝ) : Prop :=
  ∀ v : κ → ℝ, ∑ i, (A *ᵥ v) i ^ 2 ≤ ∑ i, v i ^ 2

theorem short_transpose {A : Matrix ι κ ℝ} (h : short A) : short Aᵀ := by
  intro v
  let u := Aᵀ *ᵥ v
  have he : v ⬝ᵥ (A *ᵥ u) = ∑ i, u i ^ 2 := by
    rw [dotProduct_mulVec,← mulVec_transpose]
    simp only [u,dotProduct,sq]
  have hx : 2 * (v ⬝ᵥ (A *ᵥ u)) ≤ (∑ i, v i ^ 2) + ∑ i, (A *ᵥ u) i ^ 2 := by
    rw [dotProduct,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith only [sq_nonneg (v i - (A *ᵥ u) i)]
  change ∑ i, u i ^ 2 ≤ _
  linarith only [hx,he,h u]

variable [DecidableEq ι]

theorem thermal_short {A : SqR ι} (ha : Aᵀ = A) (β : ℝ) {T : Matrix ν κ ℝ} (ht : short T)
    (F : Matrix κ ι ℝ) :
    (thermal A β * ((T*F)ᵀ*(T*F))).trace ≤ (thermal A β * (Fᵀ*F)).trace := by
  classical
  obtain ⟨U,E,hu,he⟩ := split_real ha
  rw [thermal_contract hu he β (R := 1) (by simp),thermal_contract hu he β (R := 1) (by simp)]
  simp only [transpose_one,Matrix.one_mul,← sq,← mul_sum]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _).le
  rw [Matrix.mul_assoc]
  exact ht ((F*U).col i)

end

section

open scoped Kronecker

variable {ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν]

theorem slab_reverse {D : SqR κ} (hd : Dᵀ = D) (β a : ℝ) (R : SqR ι) (H : SqR κ)
    (Q : Matrix (ι × κ) ν ℝ) (hq : short Q) :
    (thermal ((1 : SqR ι) ⊗ₖ D + a • 1) β *
      (((R ⊗ₖ H)*Q) * ((R ⊗ₖ H)*Q)ᵀ)).trace ≤
        Real.exp (-(β*a))*hsq R * (thermal D β * (H*Hᵀ)).trace := by
  have ht : ((1 : SqR ι) ⊗ₖ D + a • 1)ᵀ = (1 : SqR ι) ⊗ₖ D + a • 1 := by
    rw [transpose_add,kron_trans,hd,transpose_one,transpose_smul,transpose_one]
  have hh := thermal_short ht β (short_transpose hq) (R ⊗ₖ H)ᵀ
  rw [← transpose_mul,transpose_transpose,transpose_transpose] at hh
  apply hh.trans
  rw [thermal_kron hd,Matrix.smul_mul,trace_smul,smul_eq_mul,kron_trans,← mul_kronecker_mul,
    ← mul_kronecker_mul,Matrix.one_mul,trace_kronecker,trace_mul_comm R,hsq,mul_assoc]

theorem slab_step {A : SqR ν} [DecidableEq ν] {D : SqR κ} (ha : Aᵀ = A) (hd : Dᵀ = D)
    {β r : ℝ} (hr : 0 ≤ r) (hr' : 2*r ≤ β) (a : ℝ) (R : SqR ι) (hR : contraction R)
    (C F : Matrix (ι × κ) ν ℝ) (H : SqR κ) (Q : Matrix (ι × κ) ν ℝ)
    (hq : short Q) (he : F = ((1 : SqR ι) ⊗ₖ H) * Q) :
    2 * (Real.exp (-(r*a)) * (thermal A (β-r) *
        (Cᵀ * ((R ⊗ₖ thermal D r) * F))).trace) ≤
      (thermal A β * (Cᵀ*C)).trace + (thermal A β * (Fᵀ*F)).trace +
        Real.exp (-(β*a))*hsq R * (thermal D β * (H*Hᵀ)).trace := by
  have ht : ((1 : SqR ι) ⊗ₖ D + a • 1)ᵀ = (1 : SqR ι) ⊗ₖ D + a • 1 := by
    rw [transpose_add,kron_trans,hd,transpose_one,transpose_smul,transpose_one]
  have hd' := slab_interpolate ha ht hr hr' C ((R ⊗ₖ (1 : SqR κ)) * F)
  rw [thermal_kron hd,Matrix.smul_mul,← Matrix.mul_assoc _ (R ⊗ₖ _),← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_smul,trace_smul,smul_eq_mul] at hd'
  apply hd'.trans
  apply add_le_add (add_le_add le_rfl (thermal_short ha β (contraction_kron hR κ) F))
  rw [he,← Matrix.mul_assoc (R ⊗ₖ _),← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  exact slab_reverse hd β a R H Q hq

end

end BH

end

/-!
## Splitting the canonical symmetric power by a labelled subset
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

open scoped Kronecker

variable {L N : ℕ}

abbrev Slots (N k : ℕ) := Fin k ⊕ Fin (N-k) ≃ Fin N

variable {k : ℕ}

def firstSlots (hk : k ≤ N) : Slots N k :=
  finSumFinEquiv.trans (finCongr (by omega : k+(N-k) = N))

def assemble (L : ℕ) (e : Slots N k) :
    Labels L k × Labels L (N-k) ≃ Labels L N :=
  (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (N-k)) (Site L)).symm.trans
    (Equiv.arrowCongr e (Equiv.refl (Site L)))

theorem assemble_apply (e : Slots N k) (X : Labels L k × Labels L (N-k)) (i) :
    assemble L e X (e i) = Sum.elim X.1 X.2 i := by
  unfold assemble
  rw [Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,Function.comp_apply,
    e.symm_apply_apply]
  rfl

theorem assemble_pack (e d : Slots N k) (X : Labels L k × Labels L (N-k))
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin (N-k))) :
    pack (assemble L d (X.1 ∘ σ,X.2 ∘ τ)) = pack (assemble L e X) := by
  let f := (d.symm.trans (Equiv.sumCongr σ τ)).trans e
  have he : assemble L d (X.1 ∘ σ,X.2 ∘ τ) = assemble L e X ∘ f := by
    ext i : 1
    obtain ⟨i,rfl⟩ := d.surjective i
    rw [Function.comp_apply,show f (d i) = e (Equiv.sumCongr σ τ i) from by simp [f],
      assemble_apply,assemble_apply]
    cases i <;> rfl
  rw [he,pack_perm]

theorem assemble_same (e d : Slots N k) (X : Labels L k × Labels L (N-k)) :
    pack (assemble L d X) = pack (assemble L e X) :=
  assemble_pack e d X (Equiv.refl _) (Equiv.refl _)

theorem slot_partition (I : Finset (Fin N)) (hi : I.card = k) :
    ∃ e : Slots N k, ∀ f g : Fin N → ℝ,
      (∏ i ∈ I, f i)*(∏ i ∈ univ \ I, g i) =
      (∏ i, f (e (Sum.inl i)))*(∏ i, g (e (Sum.inr i))) := by
  let s := fun i => i ∈ I
  let a : Fin k ≃ { i // s i } :=
    (Fintype.equivFinOfCardEq (by simpa [s] using hi)).symm
  let b : Fin (N-k) ≃ { i // ¬s i } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl]; simp [s,hi])).symm
  refine ⟨(Equiv.sumCongr a b).trans (Equiv.sumCompl s),fun f g => ?_⟩
  change _ = (∏ i, f (a i).val) * (∏ i, g (b i).val)
  rw [Equiv.prod_comp a (fun x => f x.val),Equiv.prod_comp b (fun x => g x.val),
    ← prod_coe_sort I f]
  congr 1
  exact prod_subtype (p := fun i => ¬s i) _ (by intro i; simp [s]) g

abbrev Extractor (L N k : ℕ) :=
  Matrix (Fock L k × Fock L (N-k)) (Fock L N) ℝ

def rep (m : Fock L N) : Labels L N := Classical.choose (pack_surjective L N m)

theorem pack_rep (m : Fock L N) : pack (rep m) = m :=
  Classical.choose_spec (pack_surjective L N m)

def extract (L N k : ℕ) : Extractor L N k :=
  Matrix.of fun m n => if hk : k ≤ N then
    Real.sqrt (N.choose k) * (Real.sqrt (copies m.1) * Real.sqrt (copies m.2)) *
      B L N (assemble L (firstSlots hk) (rep m.1,rep m.2)) n
    else 0

abbrev Duo (L N k : ℕ) := Labels L k × Labels L (N-k)
theorem extract_expand (e : Slots N k) (hk : k ≤ N) (X : Duo L N k) (n : Fock L N) :
    ((B L k ⊗ₖ B L (N-k)) * extract L N k) X n =
      Real.sqrt (N.choose k) * B L N (assemble L e X) n := by
  have he : B L N (assemble L (firstSlots hk) (rep (pack X.1),rep (pack X.2))) n =
      B L N (assemble L e X) n := by
    obtain ⟨σ,hσ⟩ := (pack_eq_iff X.1 (rep (pack X.1))).mp (pack_rep _).symm
    obtain ⟨τ,hτ⟩ := (pack_eq_iff X.2 (rep (pack X.2))).mp (pack_rep _).symm
    rw [hσ,hτ,B,of_apply,of_apply,assemble_pack e _ X σ τ]
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rcases X with ⟨X,Y⟩
  simp only [kronecker_apply,B,of_apply,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_ite_eq,mem_univ,ite_true]
  rw [extract,of_apply,dite_eq_left hk,he]
  have h₁ := Real.sqrt_pos.mpr (copies_pos (pack X))
  have h₂ := Real.sqrt_pos.mpr (copies_pos (pack Y))
  rw [B,of_apply]
  split_ifs <;> field_simp
  simp

theorem extract_matrix (e : Slots N k) (hk : k ≤ N) :
    (B L k ⊗ₖ B L (N-k)) * extract L N k =
      Real.sqrt (N.choose k) • (B L N).submatrix (assemble L e) id := by
  ext X n
  exact extract_expand e hk X n

def twoTens (I : Finset (Fin N)) (P Q : Orb L) : Raw L N :=
  Matrix.of fun X Y => (∏ i ∈ I, P (X i) (Y i)) * ∏ i ∈ univ \ I, Q (X i) (Y i)

theorem lift_add (N : ℕ) (P Q : Orb L) :
    liftAll N (P+Q) = ∑ I ∈ (univ : Finset (Fin N)).powerset, twoTens I P Q := by
  ext X Y
  simp only [Matrix.sum_apply,liftAll,tens,twoTens,of_apply,Matrix.add_apply,prod_add]

theorem twoTens_reindex (I : Finset (Fin N)) (hi : I.card = k) (P Q : Orb L) :
    ∃ e : Slots N k, (twoTens I P Q).submatrix (assemble L e) (assemble L e) =
      liftAll k P ⊗ₖ liftAll (N-k) Q := by
  obtain ⟨e,he⟩ := slot_partition I hi
  refine ⟨e,?_⟩
  ext ⟨X,U⟩ ⟨Y,V⟩
  rw [submatrix_apply,twoTens,of_apply,he,kronecker_apply]
  simp only [assemble_apply,Sum.elim_inl,Sum.elim_inr,liftAll,tens,of_apply]

def onSplit (N k : ℕ) (C : Op L k) (D : Op L (N-k)) :=
  (extract L N k)ᵀ * (C ⊗ₖ D) * extract L N k

theorem extract_lift (P Q : Orb L) (N k : ℕ) :
    onSplit N k (induced k P) (induced (N-k) Q) =
    ((B L k ⊗ₖ B L (N-k))*extract L N k)ᵀ *
      (liftAll k P ⊗ₖ liftAll (N-k) Q) * ((B L k ⊗ₖ B L (N-k))*extract L N k) := by
  simp only [onSplit,induced,mul_kronecker_mul,transpose_mul,← kroneckerMap_transpose,
    Matrix.mul_assoc]

theorem extract_two (I : Finset (Fin N)) (hi : I.card = k) (P Q : Orb L) :
    onSplit N k (induced k P) (induced (N-k) Q) =
      (N.choose k:ℝ) • ((B L N)ᵀ * twoTens I P Q * B L N) := by
  have hk : k ≤ N := hi ▸ (by simpa using card_le_univ I : I.card ≤ N)
  obtain ⟨e,he⟩ := twoTens_reindex I hi P Q
  rw [extract_lift,← he,extract_matrix e hk,transpose_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,Real.sq_sqrt (Nat.cast_nonneg _),
    transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id]

theorem group_powerset {V : Type} [AddCommGroup V] [Module ℝ V] (n : ℕ)
    (f : Finset (Fin n) → V) (g : ℕ → V)
    (h : ∀ k, ∀ I : Finset (Fin n), I.card = k → g k = (n.choose k : ℝ) • f I) :
    ∑ I ∈ univ.powerset, f I = ∑ k ∈ range (n+1), g k := by
  rw [sum_powerset,card_univ,Fintype.card_fin]
  apply sum_congr rfl
  intro k hk
  have hp : (n.choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by have := mem_range.mp hk; omega)).ne'
  apply smul_right_injective V hp
  simp only [smul_sum]
  calc
    _ = ∑ _I ∈ powersetCard k (univ : Finset (Fin n)), g k :=
      sum_congr rfl fun I hI => (h k I (mem_powersetCard.mp hI).2).symm
    _ = _ := by rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

theorem induced_binomial (N : ℕ) (P Q : Orb L) :
    induced N (P+Q) =
      ∑ k ∈ range (N+1), onSplit N k (induced k P) (induced (N-k) Q) := by
  change (B L N)ᵀ * liftAll N (P+Q) * B L N = _
  rw [lift_add,Matrix.mul_sum,Matrix.sum_mul]
  exact group_powerset N _ _ (fun k I hi => extract_two I hi P Q)

theorem binomial_diagonal (N : ℕ) (p q : Landscape L) :
    diagonal (prodW (N := N) (fun x => p x + q x)) =
      ∑ k ∈ range (N+1), onSplit N k (diagonal (prodW p)) (diagonal (prodW q)) := by
  simpa only [diagonal_add,induced_diagonal] using induced_binomial N (diagonal p) (diagonal q)

end BH

end

/-!
## Exponential tilt of the extraction operators
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

open scoped Kronecker

def baseMap (N : ℕ) (p : Landscape L) : Op L N := induced N (diagonal (fun x => Real.sqrt (p x)))

theorem baseMap_symm (N : ℕ) (p : Landscape L) : (baseMap N p)ᵀ = baseMap N p := by
  rw [baseMap,induced_transpose,diagonal_transpose]

theorem baseMap_sq (N : ℕ) {p : Landscape L} (hp : ∀ x, 0 ≤ p x) :
    (baseMap N p)ᵀ * baseMap N p = diagonal (prodW p) := by
  rw [baseMap_symm,baseMap,← induced_mul,diagonal_mul_diagonal]
  simp only [← sq,Real.sq_sqrt (hp _),induced_diagonal]

def weightedExtract (N k : ℕ) (p q : Landscape L) : Extractor L N k :=
  (baseMap k p ⊗ₖ baseMap (N-k) q) * extract L N k

theorem weighted_square (N : ℕ) {p q : Landscape L} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    ∑ k ∈ range (N+1), (weightedExtract N k p q)ᵀ * weightedExtract N k p q =
      diagonal (prodW (N := N) (fun x => p x + q x)) := by
  rw [binomial_diagonal]
  apply sum_congr rfl
  intro k _
  rw [weightedExtract,transpose_mul,← kroneckerMap_transpose,
    ← Matrix.mul_assoc,Matrix.mul_assoc (extract _ _ _)ᵀ,
    ← mul_kronecker_mul,baseMap_sq _ hp,baseMap_sq _ hq,onSplit]

theorem weighted_short (N k : ℕ) (hk : k ≤ N) {p q : Landscape L}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hu : ∀ x, p x + q x ≤ 1) :
    short (weightedExtract N k p q) := by
  intro v
  let E := fun k => weightedExtract N k p q
  have hh (k) : v ⬝ᵥ ((E k)ᵀ * E k) *ᵥ v = ∑ i, (E k *ᵥ v) i ^ 2 := by
    rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
    simp [dotProduct,sq]
  apply le_trans (single_le_sum (s := range (N+1)) (f := fun k => ∑ i, (E k *ᵥ v) i ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hk)))
  simp only [← hh,← dotProduct_sum,← Matrix.sum_mulVec,E,weighted_square N hp hq]
  simp only [dotProduct,mulVec_diagonal]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm,← sq]
  exact mul_le_of_le_one_left (sq_nonneg _) (prodW_le (fun x => add_nonneg (hp x) (hq x)) hu i)

def tip (N k : ℕ) (p : Landscape L) : Extractor L N k :=
  (baseMap k p ⊗ₖ (1 : Op L (N-k))) * extract L N k

def relief (p : Landscape L) (x : Site L) := Real.exp (101/100*p x)

theorem baseMap_one (L N : ℕ) : baseMap N (1 : Landscape L) = 1 := by
  rw [baseMap,induced_diagonal]
  unfold prodW
  simp only [Pi.one_apply,Real.sqrt_one,one_pow,prod_const_one,
    diagonal_one]

theorem baseMap_cancel (N : ℕ) (p : Landscape L) :
    baseMap N (relief p) * baseMap N (relief (-p)) = 1 := by
  rw [baseMap,baseMap,← induced_mul,diagonal_mul_diagonal]
  have hh : (fun x => Real.sqrt (relief p x) * Real.sqrt (relief (-p) x)) =
      (fun x => Real.sqrt ((1 : Landscape L) x)) := by
    ext x
    rw [← Real.sqrt_mul (by unfold relief; positivity),relief,relief,Pi.neg_apply,
      ← Real.exp_add,mul_neg,add_neg_cancel,Real.exp_zero,Pi.one_apply]
  rw [hh]
  exact baseMap_one L N

theorem relief_small {p : Landscape L} (hp : ∀ x, 0 ≤ p x) (hs : ∀ x, p x ≤ 1/1000)
    (x : Site L) : p x + relief (-p) x ≤ 1 := by
  rw [relief,Pi.neg_apply,mul_neg,Real.exp_neg,← le_sub_iff_add_le',
    inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have ht : 0 ≤ 1-p x := by linarith only [hs x]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ht)
  nlinarith only [hp x,mul_le_mul_of_nonneg_left (hs x) (hp x)]

theorem tip_factor (N k : ℕ) (p : Landscape L) :
    tip N k p = ((1 : Op L k) ⊗ₖ baseMap (N-k) (relief p)) *
      weightedExtract N k p (relief (-p)) := by
  rw [tip,weightedExtract,← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,baseMap_cancel]

theorem relief_W (p : Landscape L) (m : Fock L N) :
    prodW (relief p) m = Real.exp (101/100 * countW p m) := by
  unfold relief
  rw [prodW_exp,countW,countW,mul_sum]
  simp only [mul_assoc]

variable {β g : ℝ} {p : Landscape L}

def bare (L N : ℕ) (g β : ℝ) := thermal (extH N g (0 : Landscape L)) β

theorem trace_relief (N : ℕ) (g β : ℝ) (p : Landscape L) :
    (bare L N g β * diagonal (prodW (relief p))).trace =
      sectorZ L N g β * tiltCost N g β p := by
  rw [tiltCost,testAvg_diag,Gibbs]
  simp only [Matrix.trace,diag_apply,mul_diagonal,Matrix.smul_apply,smul_eq_mul,relief_W,
    mul_sum,bare]
  apply sum_congr rfl
  intro m _
  rw [← mul_assoc,← mul_assoc,← sectorZ,mul_inv_cancel₀ (sector_pos _ _ _ _).ne',one_mul]

theorem trace_reverse (N : ℕ) (g β : ℝ) (p : Landscape L) :
    (bare L N g β * (baseMap N (relief p) * (baseMap N (relief p))ᵀ)).trace =
      sectorZ L N g β * tiltCost N g β p := by
  have ht := baseMap_sq N (p := relief p) (fun x => (Real.exp_pos _).le)
  rw [baseMap_symm] at ht
  rw [baseMap_symm,ht,trace_relief]

theorem tip_sum (N : ℕ) (g : ℝ) (hb : 0 ≤ β) (hp : ∀ x, 0 ≤ p x) :
    ∑ k ∈ range (N+1), (bare L N g β * ((tip N k p)ᵀ * tip N k p)).trace ≤
        sectorZ L N g β * tiltCost N g β p := by
  have hs := weighted_square N hp (q := 1) (fun _ => zero_le_one)
  simp only [weightedExtract,baseMap_one] at hs
  unfold tip
  rw [← trace_relief,← trace_sum,← Matrix.mul_sum,hs]
  simp only [Matrix.trace,diag_apply,mul_diagonal]
  apply sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_left _ (thermal_ext_nonneg g _ hb _ _)
  unfold prodW
  apply prod_le_prod₀ (fun x _ => pow_nonneg (add_nonneg (hp x) zero_le_one) _)
  intro x _
  apply pow_le_pow_left₀ (add_nonneg (hp x) zero_le_one)
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [hp x]

end BH

end

/-!
## A finite path-test bound by endpoint compression and canonical extraction
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

open scoped Kronecker

def slotTherm (N k : ℕ) (g β r : ℝ) (C : Orb L) :=
  (bare L N g (β-r) * onSplit N k (induced k C) (bare L (N-k) g r)).trace

def pathTest (N : ℕ) (g β r : ℝ) (C : Orb L) :=
  ∑ k ∈ range (N+1), slotTherm N k g β r C

def scaledKernel (p q : Landscape L) (R : Orb L) (r a : ℝ) : Orb L :=
  Real.exp (-(r*a)) • (diagonal (fun x => Real.sqrt (p x)) * R * diagonal (fun x => Real.sqrt (q x)))

theorem induced_scale (k : ℕ) (C : Orb L) (a : ℝ) : induced k (a • C) = a^k • induced k C := by
  have he : liftAll k (a • C) = a^k • liftAll k C := by
    ext X Y
    simp [liftAll,tens,prod_mul_distrib]
  rw [induced,induced,he,Matrix.mul_smul,Matrix.smul_mul]

theorem slotTherm_eq (N k : ℕ) (g β r a : ℝ) (p q : Landscape L) (R : Orb L) :
    slotTherm N k g β r (scaledKernel p q R r a) =
      Real.exp (-(r*(a*k))) * (bare L N g (β-r) *
        ((tip N k p)ᵀ * ((induced k R ⊗ₖ bare L (N-k) g r) * tip N k q))).trace := by
  rw [slotTherm,onSplit,scaledKernel,induced_scale,← Real.exp_nat_mul,smul_kronecker,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul]
  rw [show (k:ℝ)* -(r*a) = -(r*(a*k)) by ring,induced_mul,induced_mul]
  let B' := bare L (N-k) g r
  have he : ((baseMap k p * induced k R * baseMap k q) ⊗ₖ B') =
      (baseMap k p ⊗ₖ (1 : Op L (N-k))) *
        ((induced k R ⊗ₖ B') * (baseMap k q ⊗ₖ (1 : Op L (N-k)))) := by
    rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  rw [tip,tip,transpose_mul,← kroneckerMap_transpose,baseMap_symm,transpose_one]
  simp only [B',baseMap] at he
  rw [he]
  simp only [baseMap,Matrix.mul_assoc]

variable {g β h r d : ℝ} {k : ℕ} {p q : Landscape L} {R : Orb L}

def priceTip (N k : ℕ) (g β : ℝ) (p : Landscape L) :=
  (bare L N g β * ((tip N k p)ᵀ * tip N k p)).trace

theorem Scale.test_step (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (hr : 0 ≤ r) (hr' : 2*r ≤ β) (p : Landscape L)
    (hq : Mild N g q d) (hd : 1000 ≤ β*d) (hR : contraction R) (hk : k ≤ N) :
    2 * slotTherm N k g β r (scaledKernel p q R r (slabEnergy L N g)) ≤
      priceTip N k g β p + priceTip N k g β q +
        (Real.exp (-2000:ℝ)^k * hsq (induced k R)) * (sectorZ L N g β * slabCost N q) := by
  have hs := weighted_short N k hk hq.lo (fun x => (Real.exp_pos _).le)
    (relief_small hq.lo hq.hi)
  rw [slotTherm_eq]
  apply (slab_step (ext_symm N g (0 : Landscape L)) (ext_symm (N-k) g (0 : Landscape L))
    hr hr' (slabEnergy L N g*k) (induced k R) (induced_contraction hR k)
    (tip N k p) (tip N k q) (baseMap (N-k) (relief q)) _ hs (tip_factor _ _ _)).trans
  apply add_le_add le_rfl
  rw [show thermal (extH (N-k) g (0 : Landscape L)) β = bare L (N-k) g β from rfl,
    trace_reverse]
  have hx := mul_le_mul_of_nonneg_right (s.slab_discount hl hb (Nat.sub_add_cancel hk) hq hd)
    (hsq_nn (induced k R))
  linarith only [hx]

theorem Scale.price_total (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (hp : Mild N g p d) (hd : 1000 ≤ β*d) :
    ∑ k ∈ range (N+1), priceTip N k g β p ≤ sectorZ L N g β * slabCost N p := by
  have hh := s.pos
  have hx := s.tilt_le hl hb (j := N) (by omega) le_rfl hp hd
  exact (tip_sum N g (le_trans (by positivity) hb) hp.lo).trans
    (mul_le_mul_of_nonneg_left hx (sector_pos _ _ _ _).le)

theorem Scale.path_bound (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (hr : 0 ≤ r) (hr' : 2*r ≤ β) (hp : Mild N g p d) (hq : Mild N g q d)
    (hd : 1000 ≤ β*d) (hR : contraction R)
    {S : ℝ} (h₁ : ∑ x, p x ≤ S) (h₂ : ∑ x, q x ≤ S) :
    pathTest N g β r (scaledKernel p q R r (slabEnergy L N g)) ≤
      sectorZ L N g β * Real.exp (1031/1000 * (rho L N * S) + 4 + 2*Real.exp (-2000)*hsq R) := by
  have hx := sum_le_sum (s := range (N+1)) fun k hk =>
    s.test_step hl hb hr hr' p hq hd hR (Nat.le_of_lt_succ (mem_range.mp hk))
  simp only [← mul_sum,sum_add_distrib,← sum_mul] at hx
  have hz : Real.exp (-2000) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 2000])
  have hs := grand_hsq hR N (Real.exp_pos _).le hz
  let A := Real.exp (1031/1000 * (rho L N * S) + 3)
  let B' := Real.exp (2*Real.exp (-2000)*hsq R)
  have hu : 0 < sectorZ L N g β := sector_pos _ _ _ _
  have ha : 0 < A := Real.exp_pos _
  have hb' : 1 ≤ B' := Real.one_le_exp_iff.mpr
    (mul_nonneg (by positivity) (hsq_nn _))
  have hl' : slabCost N p ≤ A :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h₁ s.ρ.le])
  have hm : slabCost N q ≤ A :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h₂ s.ρ.le])
  have ht := hx.trans (add_le_add (add_le_add
    ((s.price_total hl hb hp hd).trans (mul_le_mul_of_nonneg_left hl' hu.le))
    ((s.price_total hl hb hq hd).trans (mul_le_mul_of_nonneg_left hm hu.le)))
    (mul_le_mul hs (mul_le_mul_of_nonneg_left hm hu.le)
      (mul_nonneg hu.le (slabCost_pos _ _).le) (Real.exp_pos _).le))
  rw [show 1031/1000 * (rho L N * S) + 4 + 2*Real.exp (-2000)*hsq R =
      1031/1000 * (rho L N * S) + 3 + 1 + 2*Real.exp (-2000)*hsq R by ring,
    Real.exp_add,Real.exp_add _ 1]
  change _ ≤ sectorZ L N g β * (A * Real.exp 1 * B')
  change 2 * pathTest N g β r _ ≤ _ + B' * _ at ht
  linarith only [ht,mul_pos hu ha,mul_le_mul_of_nonneg_left hb' (mul_pos hu ha).le,
    mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9])
      (mul_nonneg (mul_pos hu ha).le (zero_le_one.trans hb'))]

end BH

end

/-!
## Schur normalization and a spatial majorant for the auxiliary trace
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def schur (A : Orb L) (p q : Landscape L) : Orb L :=
  Matrix.of fun x y => A x y / (Real.sqrt (p x) * Real.sqrt (q y))

variable {A : Orb L} {p q : Landscape L}

theorem schur_entry (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y) (x y : Site L) :
    schur A p q x y ^ 2 = A x y ^ 2 / (p x * q y) := by
  rw [schur,of_apply,div_pow,mul_pow,Real.sq_sqrt (hp x).le,Real.sq_sqrt (hq y).le]

theorem schur_row (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y) (ha : ∀ x y, 0 ≤ A x y)
    (hr : ∀ x, ∑ y, A x y ≤ p x) (v : Landscape L) (x : Site L) :
    (schur A p q *ᵥ v) x ^ 2 ≤ ∑ y, A x y * (v y ^ 2 / q y) := by
  let f := fun y => Real.sqrt (A x y)
  let g := fun y => f y * (v y / Real.sqrt (q y))
  have he : (schur A p q *ᵥ v) x = (∑ y, f y * g y) / Real.sqrt (p x) := by
    rw [sum_div,mulVec,dotProduct]
    apply sum_congr rfl
    intro y _
    rw [schur,of_apply]
    unfold g f
    rw [← mul_assoc (Real.sqrt (A x y)),Real.mul_self_sqrt (ha x y)]
    ring
  rw [he,div_pow,Real.sq_sqrt (hp x).le,div_le_iff₀ (hp x),mul_comm _ (p x)]
  apply (sum_mul_sq_le_sq_mul_sq _ f g).trans
  have ht y : f y ^ 2 = A x y := Real.sq_sqrt (ha x y)
  have hu y : g y ^ 2 = A x y * (v y ^ 2 / q y) := by
    rw [show g y = _ from rfl,mul_pow,ht,div_pow,Real.sq_sqrt (hq y).le]
  simp_rw [ht,hu]
  exact mul_le_mul_of_nonneg_right (hr x)
    (sum_nonneg fun y _ => mul_nonneg (ha _ _) (div_nonneg (sq_nonneg _) (hq _).le))

theorem schur_short (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y) (ha : ∀ x y, 0 ≤ A x y)
    (hr : ∀ x, ∑ y, A x y ≤ p x) (hc : ∀ y, ∑ x, A x y ≤ q y) :
    contraction (schur A p q) := by
  intro v
  apply (sum_le_sum (s := univ) fun x _ => schur_row hp hq ha hr v x).trans
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (hc y) (div_nonneg (sq_nonneg _) (hq _).le)).trans_eq
    (mul_div_cancel₀ _ (hq y).ne')

theorem schur_hsq (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y) (ha : ∀ x y, 0 ≤ A x y)
    (hr : ∀ x, ∑ y, A x y ≤ p x) (f : Landscape L)
    (hf : ∀ x, 0 ≤ f x) (he : ∀ x y, A x y ≤ f x * q y) :
    hsq (schur A p q) ≤ ∑ x, f x := by
  rw [hsq_sum,sum_comm]
  apply sum_le_sum
  intro x _
  calc
    _ ≤ ∑ y, A x y * (f x / p x) := by
      apply sum_le_sum
      intro y _
      rw [schur_entry hp hq,div_le_iff₀ (mul_pos (hp _) (hq _)),sq]
      apply (mul_le_mul_of_nonneg_left (he x y) (ha x y)).trans
      apply le_of_eq
      have := hp x
      field_simp
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (hr x) (div_nonneg (hf x) (hp x).le)).trans_eq
        (mul_div_cancel₀ _ (hp x).ne')

theorem schur_scale (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (r a : ℝ) (C : Orb L) :
    scaledKernel p q (schur (Real.exp (r*a) • C) p q) r a = C := by
  ext x y
  rw [scaledKernel,Matrix.smul_apply,smul_eq_mul,mul_diagonal,diagonal_mul,schur,of_apply,
    Matrix.smul_apply,smul_eq_mul,Real.exp_neg]
  have ht := Real.sqrt_pos.mpr (hp x)
  have hu := Real.sqrt_pos.mpr (hq y)
  field_simp

theorem Scale.slab_bound {g β h r d : ℝ} (s : Scale L N g h)
    (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β) (hr : 0 ≤ r) (hr' : 2*r ≤ β)
    (hp : Mild N g p d) (hq : Mild N g q d) (hd : 1000 ≤ β*d)
    (hp' : ∀ x, 0 < p x) (hq' : ∀ y, 0 < q y) (C : Orb L)
    (ha : ∀ x y, 0 ≤ C x y)
    (hrow : ∀ x, Real.exp (r * slabEnergy L N g) * ∑ y, C x y ≤ p x)
    (hcol : ∀ y, Real.exp (r * slabEnergy L N g) * ∑ x, C x y ≤ q y)
    (f : Landscape L) (hf : ∀ x, 0 ≤ f x)
    (he : ∀ x y, Real.exp (r * slabEnergy L N g) * C x y ≤ f x * q y)
    {S : ℝ} (h₁ : ∑ x, p x ≤ S) (h₂ : ∑ x, q x ≤ S) :
    pathTest N g β r C ≤ sectorZ L N g β *
      Real.exp (1031/1000 * (rho L N * S) + 4 + 2*Real.exp (-2000)*∑ x, f x) := by
  let M := Real.exp (r * slabEnergy L N g) • C
  have hm x y : 0 ≤ M x y := mul_nonneg (Real.exp_pos _).le (ha _ _)
  have hm₁ x : ∑ y, M x y ≤ p x := by simpa [M,← mul_sum] using hrow x
  have hm₂ y : ∑ x, M x y ≤ q y := by simpa [M,← mul_sum] using hcol y
  have ht := s.path_bound hl hb hr hr' hp hq hd (schur_short hp' hq' hm hm₁ hm₂) h₁ h₂
  unfold M at ht
  rw [schur_scale hp' hq'] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (sector_pos _ _ _ _).le
  exact Real.exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_left
    (schur_hsq hp' hq' hm hm₁ f hf he) (by positivity)) _)

end BH

end

/-!
## Lie product limit of independent random walks with the on-site contact
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def pathGen (L N : ℕ) (g : ℝ) := externalRaw N g (0 : Landscape L)

def paths (L N : ℕ) (g t : ℝ) := thermal (pathGen L N g) t

theorem pathGen_symm (L N : ℕ) (g : ℝ) : (pathGen L N g)ᵀ = pathGen L N g := by
  rw [pathGen,externalRaw,transpose_sub,diagonal_transpose,tier_transpose]
  rw [show (neighbors L)ᵀ = neighbors L from Matrix.ext fun x y => neighbors_symm y x]

theorem pathGen_off (g : ℝ) (X Y : Labels L N) (h : X ≠ Y) :
    pathGen L N g X Y ≤ 0 := by
  rw [pathGen,externalRaw,Matrix.sub_apply,diagonal_apply_ne _ h,zero_sub,neg_nonpos,
    tier,Matrix.sum_apply]
  exact sum_nonneg fun i _ => by rw [slot_entry]; split; exact neighbors_nonneg _ _; exact le_rfl

theorem pathGen_total (g : ℝ) (X : Labels L N) :
    ∑ Y, pathGen L N g X Y = g*pairs (pack X) := by
  have hx : (pathGen L N g *ᵥ (fun _ => 1)) X = g*pairs (pack X) := by
    rw [pathGen,externalRaw,sub_mulVec,Pi.sub_apply,mulVec_diagonal,jump_tier]
    simp [onsite,jump,Axis]
    ring
  simpa [mulVec,dotProduct] using hx

theorem paths_sub {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) :
    Subkernel (paths L N g t) :=
  thermal_kill (pathGen_symm L N g) (pathGen_off g)
    (fun X => by rw [pathGen_total]; exact mul_nonneg hg (pairs_nonneg _)) ht

theorem paths_symm (L N : ℕ) (g t : ℝ) : (paths L N g t)ᵀ = paths L N g t :=
  thermal_symm (pathGen_symm _ _ _) t

theorem paths_acts (L N : ℕ) (g t : ℝ) : Acts (paths L N g t) (bare L N g t) :=
  evolution_intertwine (pathGen_symm _ _ _) (ext_symm _ _ _) (B L N)
    (external_acts N g _) t

theorem pathGen_tier (L N : ℕ) (g : ℝ) :
    pathGen L N g = diagonal (fun X => g*pairs (pack X)) + tier N (lap L) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  let f : Field L N := Pi.single i 1
  funext X
  change (pathGen L N g *ᵥ f) X = _
  rw [pathGen,externalRaw,sub_mulVec,add_mulVec,Pi.sub_apply,Pi.add_apply,mulVec_diagonal,
    mulVec_diagonal,tier_vec,tier_vec]
  simp only [lap,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    sub_mul,sum_sub_distrib,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,onsite,Pi.zero_apply,
    sum_const_zero,sum_ite_eq,mem_univ,ite_true,Function.update_eq_self,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  unfold f
  ring

def micro (L N : ℕ) (g t : ℝ) : Raw L N :=
  Matrix.of fun X Y => weight (g*(pairs (pack X)+pairs (pack Y))/2) t * liftAll N (walk L t) X Y

theorem micro_symm (L N : ℕ) (g t : ℝ) : (micro L N g t)ᵀ = micro L N g t := by
  ext X Y
  rw [transpose_apply,micro,of_apply,of_apply,add_comm (pairs (pack Y))]
  congr 1
  simp only [liftAll,tens,of_apply]
  exact prod_congr rfl fun i _ => walk_symm t (Y i) (X i)

theorem micro_zero (L N : ℕ) (g : ℝ) : micro L N g 0 = 1 := by
  ext X Y
  simp only [micro,of_apply,weight,neg_zero,zero_mul,Real.exp_zero,one_mul,walk_zero]
  exact congrArg (fun A : Raw L N => A X Y) (tens_one _ _)

theorem free_row (N : ℕ) (t : ℝ) (X : Labels L N) : ∑ Y, liftAll N (walk L t) X Y = 1 := by
  simp only [liftAll,tens,of_apply]
  simpa only [walk_row,prod_const_one] using
    (Fintype.prod_sum (κ := fun _ : Fin N => Site L) (fun i y => walk L t (X i) y)).symm

theorem lift_walk_nonneg {t : ℝ} (ht : 0 ≤ t) (X Y : Labels L N) :
    0 ≤ liftAll N (walk L t) X Y := by
  simp only [liftAll,tens,of_apply]
  exact prod_nonneg fun _ _ => walk_nonneg ht _ _

theorem micro_sub {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) :
    Subkernel (micro L N g t) where
  pos X Y := mul_nonneg (weight_pos _ _).le (lift_walk_nonneg ht X Y)
  row X := by
    rw [← free_row N t X]
    apply sum_le_sum
    intro Y _
    rw [micro,of_apply]
    apply mul_le_of_le_one_left (lift_walk_nonneg ht X Y)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
      (div_nonneg (mul_nonneg hg (add_nonneg (pairs_nonneg _) (pairs_nonneg _))) (by norm_num)))

theorem lift_deriv_zero (L N : ℕ) :
    MatrixDeriv (fun t => liftAll N (walk L t)) (-(tier N (lap L))) 0 := by
  intro X Y
  have ht := walk_deriv L 0
  rw [walk_zero,Matrix.one_mul] at ht
  have hd := HasDerivAt.fun_finsetProd (u := univ) (f := fun i : Fin N => fun t => walk L t (X i) (Y i))
    (fun i _ => ht (X i) (Y i))
  simp only [smul_eq_mul,walk_zero,Matrix.neg_apply,mul_neg,sum_neg_distrib] at hd
  simp only [liftAll,tens,of_apply]
  convert hd using 1
  rw [Matrix.neg_apply,tier,Matrix.sum_apply]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [slot,tens,of_apply,← prod_erase_mul _ _ (mem_univ i),ite_eq_left rfl]
  congr 1
  exact prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]

theorem micro_deriv (L N : ℕ) (g : ℝ) :
    MatrixDeriv (micro L N g) (-(pathGen L N g)) 0 := by
  intro X Y
  have ht := (weight_deriv (g*(pairs (pack X)+pairs (pack Y))/2) 0).mul
    (lift_deriv_zero L N X Y)
  simp only [walk_zero,show liftAll N (1 : Orb L) = 1 from tens_one _ _] at ht
  rw [pathGen_tier,Matrix.neg_apply,Matrix.add_apply]
  simp only [micro,of_apply]
  convert ht using 1
  simp only [weight,neg_zero,zero_mul,Real.exp_zero,Matrix.neg_apply,Matrix.one_apply,
    diagonal_apply]
  split_ifs with he
  · subst Y
    ring
  ring

def mesh (L N : ℕ) (g t : ℝ) (n : ℕ) := micro L N g (t/n) ^ n

theorem mesh_limit {g t : ℝ} (hg : 0 ≤ g) (ht : 0 < t) (X Y : Labels L N) :
    Tendsto (fun n => mesh L N g t n X Y) atTop (𝓝 (paths L N g t X Y)) :=
  tangent_limit (fun _ hr => micro_sub hg hr) (micro_zero L N g) (pathGen_symm _ _ _)
    (fun _ hr => by rw [thermal_symm (pathGen_symm _ _ _)]; exact paths_sub hg hr)
    (micro_deriv L N g) ht X Y

theorem mesh_symm (L N : ℕ) (g t : ℝ) (n : ℕ) : (mesh L N g t n)ᵀ = mesh L N g t n := by
  rw [mesh,transpose_pow,micro_symm]

theorem mesh_sub {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) :
    Subkernel (mesh L N g t n) :=
  (micro_sub hg (div_nonneg ht (Nat.cast_nonneg _))).pow n

theorem mesh_zero (L N : ℕ) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    mesh L N 0 t n = liftAll N (walk L t) := by
  have hm (r : ℝ) : micro L N 0 r = liftAll N (walk L r) := by
    ext X Y
    simp [micro,weight]
  have hh (r : ℝ) (k : ℕ) : liftAll N (walk L r) ^ k = liftAll N (walk L (k*r)) := by
    induction k with
    | zero =>
      rw [pow_zero,Nat.cast_zero,zero_mul,walk_zero]
      exact (tens_one _ _).symm
    | succ k ih =>
      rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,walk_add]
      exact tens_mul _ _
  rw [mesh,hm,hh,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem paths_free {t : ℝ} (ht : 0 < t) (N : ℕ) :
    paths L N 0 t = liftAll N (walk L t) := by
  ext X Y
  apply tendsto_nhds_unique (mesh_limit le_rfl ht X Y)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mesh_zero L N t hn]

end BH

end

/-!
## Finite trajectory ensembles with pairwise repulsion
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

/-- A finite ensemble of single-particle trajectories with pairwise killing. -/
structure Segment (L : ℕ) (Ω : Type) where
  src : Ω → Site L
  dst : Ω → Site L
  w : Ω → ℝ
  cost : Ω → Ω → ℝ
  nonneg : ∀ a, 0 ≤ w a
  repels : ∀ a b, 0 ≤ cost a b

variable {Ω T : Type}
abbrev Family (Ω : Type) (N : ℕ) := Fin N → Ω

def pairSum (c : Ω → Ω → ℝ) (a : Family Ω N) :=
  (∑ i, ∑ j, if i = j then 0 else c (a i) (a j))/2

theorem pairSum_nn {c : Ω → Ω → ℝ} (hc : ∀ a b, 0 ≤ c a b) (a : Family Ω N) :
    0 ≤ pairSum c a :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; exact le_rfl; exact hc _ _)
    (by norm_num)

theorem pairSum_add (c d : Ω → Ω → ℝ) (a : Family Ω N) :
    pairSum (fun x y => c x y + d x y) a = pairSum c a + pairSum d a := by
  simp only [pairSum,ite_zero_add, sum_add_distrib,add_div]

namespace Segment

variable (S : Segment L Ω)

def value (a : Family Ω N) := (∏ i, S.w (a i)) * Real.exp (-pairSum S.cost a)

theorem value_nn (a : Family Ω N) : 0 ≤ S.value a :=
  mul_nonneg (prod_nonneg fun _ _ => S.nonneg _) (Real.exp_pos _).le

def start (a : Family Ω N) : Labels L N := S.src ∘ a
def finish (a : Family Ω N) : Labels L N := S.dst ∘ a

def fixed (a : Family Ω N) (X Y : Labels L N) :=
  if X = S.start a ∧ Y = S.finish a then S.value a else 0

theorem fixed_nn (a : Family Ω N) (X Y : Labels L N) : 0 ≤ S.fixed a X Y := by
  rw [fixed]
  split
  · exact S.value_nn a
  · exact le_rfl

def trialPath (f : Ω → ℝ) (x y : Site L) (a : Ω) : ℝ :=
  if x = S.src a ∧ y = S.dst a then f a * S.w a else 0

variable [Fintype Ω]

def matrix (N : ℕ) : Raw L N := Matrix.of fun X Y => ∑ a, S.fixed a X Y
def single (f : Ω → ℝ) : Orb L := Matrix.of fun x y => ∑ a, S.trialPath f x y a

theorem matrix_nn (X Y : Labels L N) : 0 ≤ S.matrix N X Y := by
  rw [matrix,of_apply]
  exact sum_nonneg fun a _ => S.fixed_nn a X Y

theorem single_nn {f : Ω → ℝ} (hf : ∀ a, 0 ≤ f a) (x y : Site L) :
    0 ≤ S.single f x y := by
  rw [single,of_apply]
  apply sum_nonneg
  intro a _
  rw [trialPath]
  split
  · exact mul_nonneg (hf a) (S.nonneg a)
  · exact le_rfl

end Segment

namespace Segment

variable (S : Segment L Ω) (D : Segment L T)

def link : Segment L (Ω × T) where
  src z := S.src z.1
  dst z := D.dst z.2
  w z := if S.dst z.1 = D.src z.2 then S.w z.1 * D.w z.2 else 0
  cost z z' := S.cost z.1 z'.1 + D.cost z.2 z'.2
  nonneg _ := by split; exact mul_nonneg (S.nonneg _) (D.nonneg _); exact le_rfl
  repels _ _ := add_nonneg (S.repels _ _) (D.repels _ _)

theorem link_value (a : Family Ω N) (b : Family T N) :
    (S.link D).value (fun i => (a i,b i)) =
      if S.finish a = D.start b then S.value a * D.value b else 0 := by
  have h : pairSum (S.link D).cost (fun i => (a i,b i)) =
      pairSum S.cost a + pairSum D.cost b :=
    pairSum_add (Ω := Ω × T) (fun z z' => S.cost z.1 z'.1) (fun z z' => D.cost z.2 z'.2) (fun i => (a i,b i))
  rw [value,h]
  simp only [link,prod_ite_zero,mem_univ,forall_const,prod_mul_distrib,ite_mul,zero_mul,
    finish,start,Function.comp_def,funext_iff,neg_add,Real.exp_add,value]
  split <;> ring

theorem link_fixed (a : Family Ω N) (b : Family T N) (X Y : Labels L N) :
    (S.link D).fixed (fun i => (a i,b i)) X Y =
      ∑ Z, S.fixed a X Z * D.fixed b Z Y := by
  rw [fixed,link_value]
  have he z : S.fixed a X z * D.fixed b z Y =
      if z = S.finish a then
       (if X = S.start a ∧ Y = D.finish b then
         (if S.finish a = D.start b then S.value a * D.value b else 0)
        else 0) else 0 := by
    rw [fixed,fixed]
    by_cases h : z = S.finish a
    · subst z; split_ifs <;> simp_all
    · simp [h]
  simp only [he,sum_ite_eq',mem_univ,ite_true]
  rfl

variable [Fintype Ω] [Fintype T]

theorem link_matrix (N : ℕ) :
    (S.link D).matrix N = S.matrix N * D.matrix N := by
  ext X Y
  rw [matrix,Matrix.of_apply,
    ← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Ω) (fun _ => T)).symm,
    Fintype.sum_prod_type]
  change (∑ a : Family Ω N, ∑ b : Family T N, (S.link D).fixed
    (fun i => (a i,b i)) X Y) = _
  simp only [link_fixed,Matrix.mul_apply,matrix,of_apply,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Family Ω N))) (t := (univ : Finset (Labels L N)))]
  rw [sum_comm (s := (univ : Finset (Family T N))) (t := (univ : Finset (Labels L N)))]

end Segment

namespace Segment

variable (S : Segment L Ω) (D : Segment L T)

theorem link_trial (f : Ω → ℝ) (u : T → ℝ) (x y : Site L) (a : Ω) (b : T) :
    (S.link D).trialPath (fun z => f z.1 * u z.2) x y (a,b) =
      ∑ z, S.trialPath f x z a * D.trialPath u z y b := by
  have he z : S.trialPath f x z a * D.trialPath u z y b =
      if z = S.dst a then (S.link D).trialPath (fun z => f z.1 * u z.2) x y (a,b) else 0 := by
    by_cases h : z = S.dst a
    · subst z
      simp only [trialPath,link,and_true,ite_true]
      by_cases h₁ : x = S.src a
      · by_cases h₂ : y = D.dst b
        · by_cases h₃ : S.dst a = D.src b <;> simp [h₁,h₂,h₃]
          ring
        · simp [h₂]
      · simp [h₁]
    simp [trialPath,h]
  simp only [he,sum_ite_eq',mem_univ,ite_true]

variable [Fintype Ω] [Fintype T]

theorem link_single (f : Ω → ℝ) (u : T → ℝ) :
    (S.link D).single (fun z => f z.1 * u z.2) = S.single f * D.single u := by
  ext x y
  simp only [single,of_apply,Fintype.sum_prod_type,link_trial,Matrix.mul_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset (Site L)))]
  rw [sum_comm (s := (univ : Finset T)) (t := (univ : Finset (Site L)))]

theorem link_single_free :
    (S.link D).single (fun _ => 1) = S.single (fun _ => 1) * D.single (fun _ => 1) := by
  simpa using S.link_single D (fun _ => 1) (fun _ => 1)

end Segment

end BH

end

/-!
## Extracting marked paths under repulsive contacts
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

variable {k : ℕ} {Ω : Type}

def mergeFamily (e : Slots N k) :
    Family Ω k × Family Ω (N-k) ≃ Family Ω N :=
  (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (N-k)) Ω).symm.trans
    (Equiv.arrowCongr e (Equiv.refl Ω))

theorem merge_apply (e : Slots N k) (a : Family Ω k) (b : Family Ω (N-k)) (i) :
    mergeFamily e (a,b) (e i) = Sum.elim a b i := by
  unfold mergeFamily
  rw [Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,Function.comp_apply,
    e.symm_apply_apply]
  rfl

theorem merge_prod (e : Slots N k) (a : Family Ω k) (b : Family Ω (N-k)) (f : Ω → ℝ) :
    ∏ i, f (mergeFamily e (a,b) i) = (∏ i, f (a i)) * ∏ i, f (b i) := by
  rw [← e.prod_comp (fun i => f (mergeFamily e (a,b) i)),Fintype.prod_sum_type]
  simp [merge_apply]

theorem merge_pair (e : Slots N k) (a : Family Ω k) (b : Family Ω (N-k))
    (c : Ω → Ω → ℝ) (hc : ∀ x y, 0 ≤ c x y) :
    pairSum c b ≤ pairSum c (mergeFamily e (a,b)) := by
  let f := fun i j => if i = j then (0:ℝ) else c (mergeFamily e (a,b) i) (mergeFamily e (a,b) j)
  have hp (i j) : 0 ≤ f i j := by unfold f; split; exact le_rfl; exact hc _ _
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  change _ ≤ ∑ i, ∑ j, f i j
  rw [← e.sum_comp (fun i => ∑ j, f i j),Fintype.sum_sum_type]
  apply le_add_of_nonneg_of_le (sum_nonneg fun i _ => sum_nonneg fun j _ => hp _ _)
  apply sum_le_sum
  intro i _
  rw [← e.sum_comp (fun j => f (e (Sum.inr i)) j),Fintype.sum_sum_type]
  apply le_add_of_nonneg_of_le (sum_nonneg fun j _ => hp _ _)
  simp only [f,e.injective.eq_iff,Sum.inr.injEq,merge_apply,Sum.elim_inr,le_refl]

namespace Segment

variable (S : Segment L Ω)

theorem merge_value (e : Slots N k) (a : Family Ω k) (b : Family Ω (N-k)) :
    S.value (mergeFamily e (a,b)) ≤ (∏ i, S.w (a i)) * S.value b := by
  rw [value,value,merge_prod,← mul_assoc]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (merge_pair e a b S.cost S.repels)))
  exact mul_nonneg (prod_nonneg fun _ _ => S.nonneg _) (prod_nonneg fun _ _ => S.nonneg _)

theorem split_gate (e : Slots N k) (a : Family Ω k) (b : Family Ω (N-k))
    (c : Ω → Site L) (X : Labels L k) (U : Labels L (N-k)) :
    assemble L e (X,U) = c ∘ mergeFamily e (a,b) ↔ X = c ∘ a ∧ U = c ∘ b := by
  constructor
  · intro h
    exact ⟨funext (fun i => by simpa only [assemble_apply,Function.comp_apply,merge_apply,
      Sum.elim_inl] using congrFun h (e (Sum.inl i))),
      funext (fun i => by simpa only [assemble_apply,Function.comp_apply,merge_apply,
        Sum.elim_inr] using congrFun h (e (Sum.inr i)))⟩
  rintro ⟨rfl,rfl⟩
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [assemble_apply,Function.comp_apply,merge_apply]
  cases i <;> rfl

end Segment

namespace Segment

variable (S : Segment L Ω)

theorem trial_prod (f : Ω → ℝ) (a : Family Ω k) (X Y : Labels L k) :
    (∏ i, S.trialPath f (X i) (Y i) (a i)) =
      if X = S.start a ∧ Y = S.finish a then (∏ i, f (a i))*(∏ i, S.w (a i)) else 0 := by
  simp only [trialPath,prod_ite_zero,mem_univ,forall_const,prod_mul_distrib,forall_and,
    start,finish,Function.comp_def,funext_iff]

theorem split_bound {f : Ω → ℝ} (hf : ∀ a, 0 ≤ f a)
    (e : Slots N k) (a : Family Ω k) (b : Family Ω (N-k))
    (X Y : Labels L k) (U V : Labels L (N-k)) :
    (∏ i, f (a i)) * S.fixed (mergeFamily e (a,b)) (assemble L e (X,U)) (assemble L e (Y,V)) ≤
      (∏ i, S.trialPath f (X i) (Y i) (a i)) * S.fixed b U V := by
  simp only [trial_prod,fixed,start,finish,split_gate]
  have hx : ((X = S.src ∘ a ∧ U = S.src ∘ b) ∧ Y = S.dst ∘ a ∧ V = S.dst ∘ b) ↔
      ((X = S.src ∘ a ∧ Y = S.dst ∘ a) ∧ U = S.src ∘ b ∧ V = S.dst ∘ b) :=
    and_and_and_comm
  simp only [hx]
  by_cases h : X = S.src ∘ a ∧ Y = S.dst ∘ a
  · by_cases h' : U = S.src ∘ b ∧ V = S.dst ∘ b
    · simp only [h,h',true_and,ite_true,mul_assoc]
      exact mul_le_mul_of_nonneg_left (S.merge_value e a b) (prod_nonneg fun _ _ => hf _)
    · simp [h']
  · simp [h]

variable [Fintype Ω]

def marked (I : Finset (Fin N)) (f : Ω → ℝ) : Raw L N :=
  Matrix.of fun X Y => ∑ a : Family Ω N, (∏ i ∈ I, f (a i)) * S.fixed a X Y

def allTests (N : ℕ) (f : Ω → ℝ) : Raw L N :=
  Matrix.of fun X Y => ∑ a : Family Ω N, (∏ i, (1+f (a i))) * S.fixed a X Y

theorem allTests_sum (N : ℕ) (f : Ω → ℝ) :
    S.allTests N f = ∑ I ∈ (univ : Finset (Fin N)).powerset, S.marked I f := by
  ext X Y
  simp only [allTests,marked,of_apply,Matrix.sum_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← Finset.sum_mul]
  congr 1
  simpa only [add_comm (f _) 1,prod_const_one,mul_one] using
    (prod_add (fun i => f (a i)) (fun _ => (1:ℝ)) univ)

end Segment

open scoped Kronecker

namespace Segment

variable [Fintype Ω] (S : Segment L Ω)

theorem marked_bound {f : Ω → ℝ} (hf : ∀ a, 0 ≤ f a)
    (I : Finset (Fin N)) (hi : I.card = k) :
    ∃ e : Slots N k, ∀ x y : Duo L N k, S.marked I f (assemble L e x) (assemble L e y) ≤
      (liftAll k (S.single f) ⊗ₖ S.matrix (N-k)) x y := by
  obtain ⟨e,he⟩ := slot_partition I hi
  refine ⟨e,?_⟩
  rintro ⟨X,U⟩ ⟨Y,V⟩
  rw [marked,of_apply,← Equiv.sum_comp (mergeFamily (Ω := Ω) e),Fintype.sum_prod_type,
    kronecker_apply]
  have hz (a : Family Ω k) (b : Family Ω (N-k)) :
      ∏ i ∈ I, f (mergeFamily e (a,b) i) = ∏ i, f (a i) := by
    simpa only [prod_const_one,mul_one,merge_apply,Sum.elim_inl] using
      he (fun i => f (mergeFamily e (a,b) i)) (fun _ => 1)
  have hh : liftAll k (S.single f) X Y =
      ∑ a : Family Ω k, ∏ i, S.trialPath f (X i) (Y i) (a i) := by
    simp only [liftAll,tens,of_apply,single]
    exact Fintype.prod_sum (κ := fun _ : Fin k => Ω)
      (fun i a => S.trialPath f (X i) (Y i) a)
  rw [hh,matrix,of_apply,Finset.sum_mul]
  apply sum_le_sum
  intro a _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro b _
  rw [hz]
  exact S.split_bound hf e a b X Y U V

end Segment

theorem stamp_mono {C D : Raw L N} (h : ∀ i j, C i j ≤ D i j) (i j : Fock L N) :
    stamped C i j ≤ stamped D i j := by
  simp only [stamped,Matrix.mul_apply,transpose_apply]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y x) (B_nonneg _ _)) (B_nonneg _ _)

def unfolded (L N k : ℕ) (e : Slots N k) := (B L N).submatrix (assemble L e) id

theorem unpacked (e : Slots N k) (M : Raw L N) :
    (unfolded L N k e)ᵀ * M.submatrix (assemble L e) (assemble L e) * unfolded L N k e =
      stamped M := by
  rw [unfolded,transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id]
  rfl

theorem extract_stamp (hk : k ≤ N) (e : Slots N k) (P : Orb L) (Q : Raw L (N-k)) :
    onSplit N k (induced k P) (stamped Q) =
    (N.choose k:ℝ) • ((unfolded L N k e)ᵀ * (liftAll k P ⊗ₖ Q) * unfolded L N k e) := by
  have he : onSplit N k (induced k P) (stamped Q) =
      ((B L k ⊗ₖ B L (N-k))*extract L N k)ᵀ *
        (liftAll k P ⊗ₖ Q) * ((B L k ⊗ₖ B L (N-k))*extract L N k) := by
    simp only [onSplit,induced,stamped,mul_kronecker_mul,transpose_mul,
      ← kroneckerMap_transpose,Matrix.mul_assoc]
  rw [he,extract_matrix e hk,transpose_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  rfl

theorem extract_domination (hk : k ≤ N) (e : Slots N k) (P : Orb L) (Q : Raw L (N-k))
    (M : Raw L N) (h : ∀ x y : Duo L N k, M (assemble L e x) (assemble L e y) ≤
      (liftAll k P ⊗ₖ Q) x y) (i j : Fock L N) :
    (N.choose k:ℝ) * stamped M i j ≤ onSplit N k (induced k P) (stamped Q) i j := by
  rw [extract_stamp hk e,Matrix.smul_apply,smul_eq_mul,← unpacked e M]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [Matrix.mul_apply,transpose_apply,unfolded,submatrix_apply]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y x) (B_nonneg _ _)) (B_nonneg _ _)

theorem Segment.all_bound {Ω : Type} [Fintype Ω] (S : Segment L Ω)
    {f : Ω → ℝ} (hf : ∀ a, 0 ≤ f a) (i j : Fock L N) :
    stamped (S.allTests N f) i j ≤
      ∑ k ∈ range (N+1), onSplit N k (induced k (S.single f)) (stamped (S.matrix (N-k))) i j := by
  rw [S.allTests_sum,sum_powerset,card_univ,Fintype.card_fin,stamped,Matrix.mul_sum,
    Matrix.sum_mul,Matrix.sum_apply]
  apply sum_le_sum
  intro k hk
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  have hp : (0:ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hkn
  apply le_of_mul_le_mul_left _ hp
  rw [Finset.mul_sum]
  have h (I : Finset (Fin N)) (hi : I ∈ powersetCard k univ) :
      (N.choose k:ℝ) * stamped (S.marked I f) i j ≤
      onSplit N k (induced k (S.single f)) (stamped (S.matrix (N-k))) i j := by
    obtain ⟨e,he⟩ := S.marked_bound hf I (mem_powersetCard.mp hi).2
    exact extract_domination hkn e _ _ _ he i j
  apply (sum_le_sum h).trans
  rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem test_trace_le (L N : ℕ) (g : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {A D : Op L N} (h : ∀ i j, A i j ≤ D i j) :
    (bare L N g t * A).trace ≤ (bare L N g t * D).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (h _ _) (thermal_ext_nonneg g _ ht _ _)

end BH

end

/-!
## A finite representation on every equally spaced time partition
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def tickHits (z z' : Site L × Site L) :=
  sameSite z.1 z'.1 + sameSite z.2 z'.2

theorem pair_tickHits (X Y : Labels L N) (α : ℝ) :
    pairSum (fun z z' => α * tickHits z z') (fun i => (X i,Y i)) =
      α*(pairs (pack X)+pairs (pack Y)) := by
  have hh : (∑ i, ∑ j, if i=j then (0:ℝ) else α * tickHits (X i,Y i) (X j,Y j)) =
      α * ((∑ i, partners X i (X i)) + ∑ i, partners Y i (Y i)) := by
    simp only [partners,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : i=j <;> simp [h,tickHits]
  simp only [pairSum,hh,partners_sum]
  ring

def tick (L : ℕ) {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) : Segment L (Site L × Site L) where
  src z := z.1
  dst z := z.2
  w z := walk L t z.1 z.2
  cost z z' := (g*t/2) * tickHits z z'
  nonneg _ := walk_nonneg ht _ _
  repels _ _ := by
    apply mul_nonneg (by positivity)
    unfold tickHits sameSite
    split_ifs <;> norm_num

variable {g t : ℝ}

theorem tick_family (hg : 0 ≤ g) (ht : 0 ≤ t) (X Y : Labels L N) :
    (tick L hg ht).value (fun i => (X i,Y i)) = micro L N g t X Y := by
  rw [Segment.value,micro,of_apply,weight]
  change _ * Real.exp (-pairSum (fun z z' => g*t/2 * tickHits z z') (fun i => (X i,Y i))) = _
  rw [pair_tickHits,mul_comm,show -(g*t/2 * (pairs (pack X)+pairs (pack Y))) =
    -t*(g*(pairs (pack X)+pairs (pack Y))/2) by ring]
  rfl

theorem tick_matrix (L N : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) :
    (tick L hg ht).matrix N = micro L N g t := by
  ext X Y
  rw [Segment.matrix,of_apply,← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow
    (Fin N) (fun _ => Site L) (fun _ => Site L)).symm,Fintype.sum_prod_type]
  change (∑ A : Labels L N, ∑ D : Labels L N, if X = A ∧ Y = D then
    (tick L hg ht).value (fun i => (A i,D i)) else 0) = _
  simp [ite_and,tick_family]

theorem tick_single (L : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) :
    (tick L hg ht).single (fun _ => 1) = walk L t := by
  ext x y
  simp [Segment.single,Fintype.sum_prod_type,Segment.trialPath,tick,ite_and]

def still (L : ℕ) : Segment L (Site L) where
  src := id
  dst := id
  w _ := 1
  cost _ _ := 0
  nonneg _ := zero_le_one
  repels _ _ := le_rfl

theorem still_matrix (L N : ℕ) : (still L).matrix N = 1 := by
  ext X Y
  simp [Segment.matrix,Segment.fixed,Segment.start,Segment.finish,Segment.value,pairSum,
    still,ite_and,Matrix.one_apply,eq_comm]

theorem still_single (L : ℕ) : (still L).single (fun _ => 1) = 1 := by
  ext x y
  simp [Segment.single,Segment.trialPath,still,ite_and,Matrix.one_apply,eq_comm]

def Film (L : ℕ) : ℕ → Type :=
  Nat.rec (motive := fun _ => Type) (Site L) (fun _ A => (Site L × Site L) × A)

instance filmFinite (L : ℕ) : ∀ n, Fintype (Film L n) :=
  Nat.rec (motive := fun n => Fintype (Film L n))
    (inferInstanceAs (Fintype (Site L)))
    (fun n h => @instFintypeProd (Site L × Site L) (Film L n) _ h)

def slice (L : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) : (n : ℕ) → Segment L (Film L n) :=
  Nat.rec (motive := fun n => Segment L (Film L n)) (still L)
    (fun _ prev => (tick L hg ht).link prev)

theorem slice_zero (L : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) : slice L hg ht 0 = still L := rfl

theorem slice_matrix (L N : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) :
    (slice L hg ht n).matrix N = micro L N g t ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact still_matrix L N
  | succ n ih =>
    change ((tick L hg ht).link (slice L hg ht n)).matrix N = _
    rw [Segment.link_matrix,tick_matrix,ih,pow_succ']

theorem slice_single (L : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) :
    (slice L hg ht n).single (fun _ => 1) = walk L (n*t) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,walk_zero]
    exact still_single L
  | succ n ih =>
    change ((tick L hg ht).link (slice L hg ht n)).single (fun _ => 1) = _
    rw [Segment.link_single_free,tick_single,ih,← walk_add,Nat.cast_succ,add_mul,one_mul,add_comm t]

def runFilm (L : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) :=
  slice L hg (div_nonneg ht (Nat.cast_nonneg (α := ℝ) n)) n

theorem runFilm_matrix (L N : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) :
    (runFilm L hg ht n).matrix N = mesh L N g t n :=
  slice_matrix _ _ _ _ _

theorem runFilm_single (L : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    (runFilm L hg ht n).single (fun _ => 1) = walk L t := by
  rw [runFilm,slice_single,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

end BH

end

/-!
## Trajectory observables and the contact measure on a time mesh
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

namespace Segment

variable {Ω T : Type} (S : Segment L Ω) (D : Segment L T)
  [Fintype Ω] [Fintype T]

def measure (N : ℕ) : (Family Ω N → ℝ) →ₗ[ℝ] Raw L N where
  toFun F := Matrix.of fun X Y => ∑ a, F a * S.fixed a X Y
  map_add' F G := by
    ext X Y
    simp [add_mul,sum_add_distrib]
  map_smul' c F := by
    ext X Y
    simp [mul_assoc,mul_sum]

theorem measure_apply (F : Family Ω N → ℝ) (X Y : Labels L N) :
    S.measure N F X Y = ∑ a, F a * S.fixed a X Y := rfl

theorem measure_base (N : ℕ) : S.measure N (fun _ => 1) = S.matrix N := by
  ext X Y
  simp [measure_apply,matrix]

theorem measure_tests (N : ℕ) (f : Ω → ℝ) :
    S.measure N (fun a => ∏ i, (1+f (a i))) = S.allTests N f := rfl

theorem measure_start (f : Field L N) :
    S.measure N (fun a => f (S.start a)) = diagonal f * S.matrix N := by
  ext X Y
  rw [measure_apply,diagonal_mul,matrix,of_apply,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [fixed]
  split_ifs with h
  · rw [h.1]
  · simp

theorem measure_finish (f : Field L N) :
    S.measure N (fun a => f (S.finish a)) = S.matrix N * diagonal f := by
  ext X Y
  rw [measure_apply,mul_diagonal,matrix,of_apply,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [fixed]
  split_ifs with h
  · rw [h.2,mul_comm]
  · simp

theorem measure_link (F : Family Ω N → ℝ) (G : Family T N → ℝ) :
    (S.link D).measure N (fun a => F (Prod.fst ∘ a) * G (Prod.snd ∘ a)) =
      S.measure N F * D.measure N G := by
  ext X Y
  rw [measure_apply,← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow
    (Fin N) (fun _ => Ω) (fun _ => T)).symm,Fintype.sum_prod_type]
  change (∑ a : Family Ω N, ∑ b : Family T N,
    F a * G b * (S.link D).fixed (fun i => (a i,b i)) X Y) = _
  simp only [link_fixed,Matrix.mul_apply,measure_apply,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Family Ω N))) (t := (univ : Finset (Labels L N)))]
  rw [sum_comm (s := (univ : Finset (Family T N))) (t := (univ : Finset (Labels L N)))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem measure_first (F : Family Ω N → ℝ) :
    (S.link D).measure N (fun a => F (Prod.fst ∘ a)) =
      S.measure N F * D.matrix N := by
  simpa only [mul_one,measure_base] using S.measure_link D F (fun _ => 1)

theorem measure_second (G : Family T N → ℝ) :
    (S.link D).measure N (fun a => G (Prod.snd ∘ a)) =
      S.matrix N * D.measure N G := by
  simpa only [one_mul,measure_base] using S.measure_link D (fun _ => 1) G

end Segment

def tickAt (L : ℕ) {n : ℕ} : Fin n → Film L n → (Site L × Site L) :=
  Nat.rec (motive := fun m => Fin m → Film L m → (Site L × Site L))
    (fun i => Fin.elim0 i)
    (fun m prev i => Fin.cases (motive := fun _ => Film L (m+1) → Site L × Site L)
      (fun z => Prod.fst z) (fun j z => prev j (Prod.snd z)) i) n

abbrev MomentPair (n : ℕ) := Fin n × Bool

def readAt {n : ℕ} (L : ℕ) (i : MomentPair n) (a : Film L n) : Site L :=
  if i.2 then (tickAt L i.1 a).2 else (tickAt L i.1 a).1

def instant {n : ℕ} (i : MomentPair n) : ℕ := i.1.val + if i.2 then 1 else 0

theorem instant_le {n : ℕ} (i : MomentPair n) : instant i ≤ n := by
  rw [instant]
  split <;> omega

theorem fee_tick {n : ℕ} (L : ℕ) {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (a b : Film L n) :
    (slice L hg ht n).cost a b =
      ∑ i : Fin n, g*t/2 * tickHits (tickAt L i a) (tickAt L i b) := by
  induction n with
  | zero => simp [slice_zero,still]
  | succ n ih =>
    change g*t/2 * tickHits (Prod.fst a) (Prod.fst b) +
      (slice L hg ht n).cost (Prod.snd a) (Prod.snd b) = _
    rw [ih,Fin.sum_univ_succ]
    rfl

theorem fee_sum {n : ℕ} (L : ℕ) {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (a b : Film L n) :
    (slice L hg ht n).cost a b =
      ∑ i : MomentPair n, g*t/2 * sameSite (readAt L i a) (readAt L i b) := by
  rw [fee_tick,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [readAt,tickHits,mul_add,add_comm]

end BH

end

/-!
## Integrable three-dimensional return kernels on the discrete time grid
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

def transient (v : ℝ) := 1/((1+v)*Real.sqrt (1+v))

theorem transient_pos {v : ℝ} (hv : 0 ≤ v) : 0 < transient v := by
  unfold transient
  positivity

theorem transient_anti {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : transient v ≤ transient u := by
  have hh : 1+u ≤ 1+v := by linarith
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul hh (Real.sqrt_le_sqrt hh)
    (Real.sqrt_nonneg _) (by linarith))

theorem transient_double {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    transient v ≤ 3*transient (u+v) := by
  have h₁ : 1+(u+v) ≤ 2*(1+v) := by linarith
  have h₂ : Real.sqrt (1+(u+v)) ≤ 3/2 * Real.sqrt (1+v) := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by linarith)]
    constructor
    · positivity
    · linarith
  have hs := mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by linarith)
  rw [transient,transient]
  have h₀ : 0 ≤ v := hu.trans hv
  field_simp
  linarith only [hs]

theorem transient_piece {δ v : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ δ) (hd' : δ ≤ 1/4) :
    δ * transient v ≤ 3 * (1/Real.sqrt (1+v) - 1/Real.sqrt (1+(v+δ))) := by
  let a := Real.sqrt (1+v)
  let b := Real.sqrt (1+(v+δ))
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have he : a^2 = 1+v := Real.sq_sqrt (by positivity)
  have hf : b^2 = 1+(v+δ) := Real.sq_sqrt (by positivity)
  have hx : b ≤ 6/5*a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,he,hf]
    linarith
  have hh : (b+a)*b ≤ 3*a^2 := by
    linarith only [mul_le_mul_of_nonneg_right hx hb.le,mul_le_mul_of_nonneg_right hx ha.le,
      sq_nonneg a]
  change δ*(1/((1+v)*a)) ≤ 3*(1/a-1/b)
  rw [← he]
  field_simp
  have hy : (b-a)*(b+a) = δ := by linarith only [he,hf]
  have hz : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hz),
    congrArg (fun x => x*b) hy]

theorem transient_grid {δ u : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ δ) (hd' : δ ≤ 1/4) (n : ℕ) :
    ∑ i : Fin n, δ * transient (u+i.val*δ) ≤ 3/Real.sqrt (1+u) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => δ * transient (u+i*δ))]
  let f (i : ℕ) := 3/Real.sqrt (1+(u+i*δ))
  have h (i : ℕ) : δ * transient (u+i*δ) ≤ f i - f (i+1) := by
    unfold f
    rw [Nat.cast_add_one,add_mul,one_mul,← add_assoc u _ δ]
    apply (transient_piece (by positivity : 0 ≤ u+i*δ) hd hd').trans
    exact le_of_eq (by ring)
  apply (sum_le_sum (s := range n) fun i _ => h i).trans
  rw [Finset.sum_range_sub']
  simp only [f,Nat.cast_zero,zero_mul,add_zero]
  exact sub_le_self _ (by positivity)

def early (u : ℝ) (v : ℝ) : ℝ := if v ≤ u then 1 else 0

theorem early_grid {δ u : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ δ) (n : ℕ) :
    ∑ i : Fin n, δ * early u (i.val*δ) ≤ u+δ := by
  rw [Fin.sum_univ_eq_sum_range (fun i => δ * early u (i*δ))]
  let f (i : ℕ) := min (i*δ) (u+δ)
  have h (i : ℕ) : δ * early u (i*δ) ≤ f (i+1) - f i := by
    unfold f early
    rw [Nat.cast_add_one,add_mul,one_mul]
    split_ifs with h
    · rw [min_eq_left (by linarith),min_eq_left (by linarith),mul_one]
      linarith
    · rw [mul_zero]
      exact sub_nonneg.mpr (min_le_min_right _ (by linarith))
  apply (sum_le_sum (s := range n) fun i _ => h i).trans
  rw [Finset.sum_range_sub]
  exact (sub_le_self _ (show 0 ≤ f 0 by unfold f; positivity)).trans (min_le_right _ _)

theorem mesh_quadrature {n : ℕ} (f : ℕ → ℝ) (hf : Antitone f) :
    ∑ i : MomentPair n, f (instant i) ≤ 2 * ∑ i : Fin n, f i := by
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro i _
  simp only [Fintype.sum_bool,instant,ite_true,Bool.false_eq_true,ite_false,add_zero]
  linarith only [hf (Nat.le_succ i.val)]

theorem reflected_quadrature {n : ℕ} (f : ℕ → ℝ) :
    ∑ i : MomentPair n, f (n-instant i) = ∑ i : MomentPair n, f (instant i) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,
    ← Equiv.sum_comp Fin.revPerm (fun i => ∑ b, f (instant (i,b)))]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,instant,ite_true,Bool.false_eq_true,ite_false,add_zero,
    Fin.revPerm_apply,Fin.val_rev]
  rw [show n-(i.val+1)+1=n-i.val by omega,add_comm]

end BH

end

/-!
## Hereditary pools of marked labels and one-coordinate replacements
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {N : ℕ}

section

variable {Ω : Type}

/-- A pool of labels, with a budget on pair interactions in every subfamily. -/
structure Pool (Ω : Type) where
  ready : Ω → Prop
  score : Ω → Ω → ℝ
  nonneg : ∀ a b, 0 ≤ score a b
  bound : ℝ

namespace Pool

variable (P : Pool Ω)

def charge (A : Family Ω N) (I : Finset (Fin N)) :=
  ∑ i ∈ I, ∑ j ∈ I, P.score (A i) (A j)

def Valid (A : Family Ω N) (I : Finset (Fin N)) :=
  (∀ i ∈ I, P.ready (A i)) ∧ ∀ J ⊆ I, P.charge A J ≤ P.bound * J.card

theorem restrict {P : Pool Ω} {A : Family Ω N} {I J : Finset (Fin N)}
    (hI : P.Valid A I) (hJ : J ⊆ I) : P.Valid A J :=
  ⟨fun i hi => hI.1 i (hJ hi),fun K hK => hI.2 K (hK.trans hJ)⟩

theorem valid_replace {A B : Family Ω N} {I : Finset (Fin N)}
    (hI : P.Valid A I) (he : ∀ i ∈ I, A i = B i) : P.Valid B I := by
  refine ⟨fun i hi => he i hi ▸ hI.1 i hi,fun J hj => le_trans (le_of_eq ?_) (hI.2 J hj)⟩
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj' =>
    congrArg₂ _ (he i (hj hi)).symm (he j (hj hj')).symm

theorem maximum_exists (A : Family Ω N) : ∃ I, P.Valid A I ∧
    ∀ J, P.Valid A J → J.card ≤ I.card := by
  have h₀ : P.Valid A ∅ := by
    constructor
    · simp
    intro J hj
    simp [subset_empty.mp hj,charge]
  obtain ⟨I,hI,h⟩ := (univ.filter (P.Valid A)).exists_max_image card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  exact ⟨I,(mem_filter.mp hI).2,fun J hj => h J (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

def pick (A : Family Ω N) := Classical.choose (P.maximum_exists A)

def rank (A : Family Ω N) := (P.pick A).card

theorem pick_valid (A : Family Ω N) : P.Valid A (P.pick A) :=
  (Classical.choose_spec (P.maximum_exists A)).1

theorem rank_le (A : Family Ω N) {I : Finset (Fin N)} (hI : P.Valid A I) : I.card ≤ P.rank A :=
  (Classical.choose_spec (P.maximum_exists A)).2 I hI

theorem rank_change (A : Family Ω N) (i : Fin N) (b : Ω) :
    P.rank (Function.update A i b) ≤ P.rank A + 1 := by
  let I := P.pick (Function.update A i b)
  have h₁ := P.valid_replace (B := A) (restrict (P.pick_valid (Function.update A i b))
    (erase_subset i I)) (fun _ h => Function.update_of_ne (mem_erase.mp h).1 _ _)
  have h₂ := P.rank_le A h₁
  change I.card ≤ _
  by_cases hi : i ∈ I
  · rw [card_erase_of_mem hi] at h₂
    omega
  rw [erase_eq_of_notMem hi] at h₂
  omega

theorem no_rank_gain (A : Family Ω N) (i : Fin N) (b : Ω)
    (h : ¬P.ready b) : P.rank (Function.update A i b) ≤ P.rank A := by
  apply P.rank_le A
  apply P.valid_replace (P.pick_valid _)
  intro j hj
  have he : j ≠ i := by
    rintro rfl
    exact h (by simpa using (P.pick_valid _).1 _ hj)
  exact Function.update_of_ne he _ _

end Pool

end

section

variable {Ω : Type}

namespace Pool
variable (P : Pool Ω)

def increment (A : Family Ω N) (I : Finset (Fin N)) (b : Ω) :=
  P.score b b + ∑ j ∈ I, (P.score b (A j) + P.score (A j) b)

theorem increment_le (A : Family Ω N) {I J : Finset (Fin N)} (hJ : J ⊆ I) (b : Ω) :
    P.increment A J b ≤ P.increment A I b :=
  add_le_add_right (sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ =>
    add_nonneg (P.nonneg _ _) (P.nonneg _ _))) _

theorem charge_add (A : Family Ω N) (i : Fin N) (b : Ω)
    {J : Finset (Fin N)} (hi : i ∉ J) :
    P.charge (Function.update A i b) (insert i J) =
      P.increment A J b + P.charge A J := by
  simp only [charge,sum_insert hi,Function.update_self,sum_add_distrib,increment]
  have he (j) (hj : j ∈ J) : Function.update A i b j = A j :=
    Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
  rw [add_assoc (P.score b b),add_assoc (P.score b b)]
  congr 1
  rw [← add_assoc]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [he j hj]
  congr 1
  exact sum_congr rfl fun k hk => by rw [he k hk]

theorem increase (A : Family Ω N) (i : Fin N) (b : Ω)
    (hi : i ∉ P.pick A) (hb : P.ready b) (hc : P.increment A (P.pick A) b ≤ P.bound) :
    P.rank (Function.update A i b) = P.rank A + 1 ∧ i ∈ P.pick (Function.update A i b) := by
  let I := P.pick A
  let B := Function.update A i b
  have hI := P.pick_valid A
  have he : P.Valid B I := P.valid_replace hI
    (fun _ h => (Function.update_of_ne (ne_of_mem_of_not_mem h hi) _ _).symm)
  have ht : P.Valid B (insert i I) := by
    constructor
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa [B]
      exact he.1 j hj
    intro J hj
    by_cases h : i ∈ J
    · have hu : J.erase i ⊆ I := by
        intro j hm
        exact (mem_insert.mp (hj (mem_of_mem_erase hm))).resolve_left (mem_erase.mp hm).1
      have hq := add_le_add ((P.increment_le A hu b).trans hc) (hI.2 _ hu)
      rw [← P.charge_add A i b (notMem_erase i J),insert_erase h] at hq
      have hw : (J.card:ℝ) = (J.erase i).card + (1:ℝ) := by
        exact_mod_cast (card_erase_add_one h).symm
      rw [hw]
      exact hq.trans_eq (by ring)
    exact he.2 J (fun j hj' => (mem_insert.mp (hj hj')).resolve_left
      (ne_of_mem_of_not_mem hj' h))
  have hf := P.rank_le B ht
  rw [card_insert_of_notMem hi] at hf
  have ha := le_antisymm (P.rank_change A i b) hf
  refine ⟨ha,?_⟩
  by_contra h
  have hh := P.rank_le A (P.valid_replace (P.pick_valid B)
    (fun _ hj => Function.update_of_ne (ne_of_mem_of_not_mem hj h) _ _))
  change P.rank (Function.update A i b) ≤ _ at hh
  omega

end Pool

end

section

variable {Ω : Type}

variable [Fintype Ω]

theorem updates_sum (F : Family Ω N → ℝ) (i : Fin N) :
    (∑ A : Family Ω N, ∑ b : Ω, F (Function.update A i b)) =
      Fintype.card Ω * (∑ A, F A) := by
  let f : Family Ω N × Ω → Family Ω N × Ω := fun x =>
    (Function.update x.1 i x.2,x.1 i)
  have hf : Function.Involutive f := fun x => by simp [f]
  have h := Equiv.sum_comp hf.toPerm (fun x => F x.1)
  simpa only [Fintype.sum_prod_type,Function.Involutive.coe_toPerm,f,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum] using h

theorem updates_le (F G : Family Ω N → ℝ) (i : Fin N)
    (h : ∀ A : Family Ω N, (∑ b : Ω, F (Function.update A i b)) ≤
      ∑ b : Ω, G (Function.update A i b)) :
    ∑ A, F A ≤ ∑ A, G A := by
  rcases isEmpty_or_nonempty Ω with he|he
  · let _ : IsEmpty (Family Ω N) := ⟨fun A => isEmptyElim (A i)⟩
    simp
  have h' := sum_le_sum (s := univ) fun A _ => h A
  rw [updates_sum,updates_sum] at h'
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp h'

theorem sum_over_key {X : Type} [Fintype X] (k : Ω → X) (F : Ω → ℝ) :
    (∑ z, ∑ a : Ω, if z = k a then F a else 0) = ∑ a, F a := by
  rw [sum_comm];simp

def chance (p : Ω → ℝ) (E : Ω → Prop) := ∑ a, if E a then p a else 0

theorem chance_nn {p : Ω → ℝ} (hp : ∀ a, 0 ≤ p a) (E : Ω → Prop) :
    0 ≤ chance p E := sum_nonneg fun a _ => by split;exact hp a;exact le_rfl

theorem chance_mono {p : Ω → ℝ} (hp : ∀ a, 0 ≤ p a) {E F : Ω → Prop}
    (he : ∀ a, E a → F a) : chance p E ≤ chance p F := by
  apply sum_le_sum
  intro a _
  split_ifs <;> first | exact le_rfl | exact hp a | solve_by_elim

theorem chance_union {ι : Type} {p : Ω → ℝ} (hp : ∀ a, 0 ≤ p a)
    (I : Finset ι) {E : Ω → Prop} {F : ι → Ω → Prop}
    (he : ∀ a, E a → ∃ i ∈ I, F i a) :
    chance p E ≤ ∑ i ∈ I, chance p (F i) := by
  unfold chance
  rw [sum_comm (s := I)]
  refine sum_le_sum fun a _ => ?_
  have hf (i) (_ : i ∈ I) : 0 ≤ if F i a then p a else 0 := by split; exact hp _;exact le_rfl
  split
  · next ha =>
    obtain ⟨i,hi,h⟩ := he a ha
    simpa only [ite_eq_left h] using single_le_sum hf hi
  exact sum_nonneg hf

end

end BH

end

/-!
## One-coordinate comparison under a rank constraint
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {N : ℕ}

section

variable {Ω : Type}

namespace Pool

variable (P : Pool Ω)

def gives (d : Ω → ℝ) (p : Family Ω N → ℝ) (E : Family Ω N → Prop)
    (i : Fin N) (A : Family Ω N) :=
  if E A ∧ i ∉ P.pick A then d (A i) * p A else 0

def takes (p : Family Ω N → ℝ) (F : Family Ω N → Prop)
    (i : Fin N) (A : Family Ω N) :=
  if F A ∧ i ∈ P.pick A then p A else 0

theorem gives_sum {d : Ω → ℝ} {p : Family Ω N → ℝ} (E : Family Ω N → Prop)
    (hd : ∀ a, d a ≤ 1) (hp : ∀ A, 0 ≤ p A) (A : Family Ω N) {D : ℝ}
    (he : E A → D ≤ ∑ i, d (A i)) :
    (if E A then D-P.rank A else 0)*p A ≤ ∑ i, P.gives d p E i A := by
  by_cases ha : E A
  · simp only [gives,ha,true_and,ite_true]
    have h (i : Fin N) : d (A i) ≤ (if i ∈ P.pick A then 1 else 0) +
       (if i ∉ P.pick A then d (A i) else 0) := by
      by_cases hi : i ∈ P.pick A <;> simp [hi,hd]
    have h' := sum_le_sum (s := univ) fun i _ => h i
    rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter] at h'
    have h₁ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr ((he ha).trans h')) (hp A)
    simpa only [sum_mul,ite_mul,zero_mul,rank] using h₁
  simp [gives,ha]

theorem takes_sum {p : Family Ω N → ℝ} (F : Family Ω N → Prop) (A : Family Ω N) :
    (∑ i, P.takes p F i A) = if F A then (P.rank A:ℝ) * p A else 0 := by
  by_cases hf : F A
  · simp only [takes,hf,true_and,ite_true]
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
    rfl
  simp [takes,hf]

end Pool

end

section

variable {Ω : Type}

namespace Pool

variable [Fintype Ω] {X : Type}
  {P : Pool Ω} {key : Ω → X} {d : Ω → ℝ} {η : ℝ} {p : Family Ω N → ℝ}
  {E F : Family Ω N → Prop}

def CanAdd (P : Pool Ω) (A : Family Ω N) (b : Ω) :=
  P.ready b ∧ P.increment A (P.pick A) b ≤ P.bound

def Exchange (P : Pool Ω) (key : Ω → X) (d : Ω → ℝ) (η : ℝ) (p : Family Ω N → ℝ)
    (E F : Family Ω N → Prop) := ∀ A, E A → ∀ i, i ∉ P.pick A → 0 < d (A i) →
    η * (∑ b, if key (A i) = key b then d b * p (Function.update A i b) else 0) ≤
      ∑ b, if key (A i) = key b ∧ P.CanAdd A b ∧ F (Function.update A i b)
        then p (Function.update A i b) else 0

theorem Exchange.fiber (h : P.Exchange key d η p E F)
    (hp : ∀ A, 0 ≤ p A) (hd : ∀ a, 0 ≤ d a) (hη : 0 ≤ η)
    (i : Fin N) (A : Family Ω N) (x : X) :
    (∑ b, if x = key b then η*P.gives d p E i (Function.update A i b) else 0) ≤
      ∑ b, if x = key b then P.takes p F i (Function.update A i b) else 0 := by
  by_cases hs : ∃ a, x = key a ∧ E (Function.update A i a) ∧
      i ∉ P.pick (Function.update A i a) ∧ 0 < d a
  · obtain ⟨a,rfl,ha,hi,hd'⟩ := hs
    have he := h _ ha i hi (by simpa using hd')
    simp only [Function.update_self,Function.update_idem] at he
    refine le_trans ?_ (he.trans ?_)
    · rw [Finset.mul_sum]
      refine sum_le_sum fun b _ => ?_
      simp only [gives,Function.update_self]
      split_ifs <;> simp
      exact mul_nonneg hη (mul_nonneg (hd _) (hp _))
    refine sum_le_sum fun b _ => ?_
    rw [takes]
    split
    · next hb =>
      have h₁ := (P.increase _ i b hi hb.2.1.1 hb.2.1.2).2
      rw [Function.update_idem] at h₁
      rw [ite_eq_left hb.1,ite_eq_left ⟨hb.2.2,h₁⟩]
    split_ifs <;> first | exact hp _ | exact le_rfl
  refine sum_le_sum fun b _ => ?_
  rw [takes,gives,Function.update_self]
  by_cases he : x = key b ∧ E (Function.update A i b) ∧ i ∉ P.pick (Function.update A i b)
  · have h₁ := le_of_not_gt fun hb => hs ⟨b,he.1,he.2.1,he.2.2,hb⟩
    rw [le_antisymm h₁ (hd b)]
    split_ifs <;> simp [hp]
  split_ifs <;> first | exact le_rfl | simp [hp] | tauto

end Pool

end

section

variable {Ω : Type}

namespace Pool

variable [Fintype Ω] {X : Type} [Fintype X]
  {P : Pool Ω} {key : Ω → X} {d : Ω → ℝ} {η : ℝ} {p : Family Ω N → ℝ}
  {E F : Family Ω N → Prop}

theorem Exchange.total (h : P.Exchange key d η p E F)
    (hp : ∀ A, 0 ≤ p A) (hd : ∀ a, 0 ≤ d a) (hη : 0 ≤ η)
    (i : Fin N) :
    (∑ A, η*P.gives d p E i A) ≤ ∑ A, P.takes p F i A := by
  apply updates_le _ _ i
  intro A
  have he := sum_le_sum (s := univ) fun x _ => h.fiber hp hd hη i A x
  rwa [sum_over_key,sum_over_key] at he

theorem Exchange.bound (h : P.Exchange key d η p E F)
    (hp : ∀ A, 0 ≤ p A) (hd : ∀ a, 0 ≤ d a) (hd' : ∀ a, d a ≤ 1) (hη : 0 ≤ η)
    {D R : ℝ} (he : ∀ A, E A → D ≤ ∑ i, d (A i))
    (hr : ∀ A, E A → (P.rank A:ℝ) ≤ R) (hr' : ∀ A, F A → (P.rank A:ℝ) ≤ R) :
    η * (D-R) * chance p E ≤ R * chance p F := by
  have hv := sum_le_sum (s := univ) fun i _ => h.total hp hd hη i
  rw [sum_comm,sum_comm (f := fun i A => P.takes p F i A)] at hv
  unfold chance
  rw [Finset.mul_sum,Finset.mul_sum]
  apply le_trans _ (hv.trans _)
  · refine sum_le_sum fun A _ => ?_
    rw [← Finset.mul_sum,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hη
    apply le_trans _ (P.gives_sum E hd' hp A (he A))
    split_ifs with ha
    · exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hr A ha) _) (hp A)
    simp
  refine sum_le_sum fun A _ => ?_
  rw [takes_sum]
  split_ifs with ha
  · exact mul_le_mul_of_nonneg_right (hr' A ha) (hp A)
  simp

end Pool

end

end BH

end

/-!
## Single-time insertions at arbitrary mesh points
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

namespace Segment

variable {Ω : Type} [Fintype Ω] (S : Segment L Ω)

theorem single_src (f : Landscape L) :
    S.single (fun a => f (S.src a)) = diagonal f * S.single (fun _ => 1) := by
  ext x y
  rw [diagonal_mul]
  simp only [single,of_apply,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [trialPath,trialPath]
  split_ifs with h
  · rw [h.1,one_mul]
  · simp

theorem single_dst (f : Landscape L) :
    S.single (fun a => f (S.dst a)) = S.single (fun _ => 1) * diagonal f := by
  ext x y
  rw [mul_diagonal]
  simp only [single,of_apply,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [trialPath,trialPath]
  split_ifs with h
  · rw [h.2,one_mul,mul_comm]
  · simp

end Segment

variable {g t : ℝ} {n : ℕ}

def seen (L : ℕ) (i : MomentPair n) (a : Family (Film L n) N) : Labels L N := readAt L i ∘ a

theorem read_test (hg : 0 ≤ g) (ht : 0 ≤ t) (i : MomentPair n) (F : Field L N) :
    (slice L hg ht n).measure N (fun a => F (seen L i a)) =
      micro L N g t ^ instant i * diagonal F * micro L N g t ^ (n-instant i) := by
  induction n with
  | zero => exact Fin.elim0 i.1
  | succ n ih =>
    rcases i with ⟨i,b⟩
    cases i using Fin.cases with
    | zero =>
      cases b
      · change ((tick L hg ht).link (slice L hg ht n)).measure N (fun a =>
          F ((tick L hg ht).start (Prod.fst ∘ a))) =
          micro L N g t ^ 0 * diagonal F * micro L N g t ^ (n+1)
        rw [Segment.measure_first _ _ (fun a => F ((tick L hg ht).start a)),
          Segment.measure_start,tick_matrix,slice_matrix,pow_zero,Matrix.one_mul,pow_succ',
          Matrix.mul_assoc]
      · change ((tick L hg ht).link (slice L hg ht n)).measure N (fun a =>
          F ((tick L hg ht).finish (Prod.fst ∘ a))) =
          micro L N g t ^ 1 * diagonal F * micro L N g t ^ n
        rw [Segment.measure_first _ _ (fun a => F ((tick L hg ht).finish a)),
          Segment.measure_finish,tick_matrix,slice_matrix,pow_one]
    | succ j =>
      change ((tick L hg ht).link (slice L hg ht n)).measure N (fun a =>
        F (seen L (j,b) (Prod.snd ∘ a))) = _
      rw [Segment.measure_second _ _ (fun a => F (seen L (j,b) a)),
        tick_matrix,ih,show instant (j.succ,b) = instant (j,b)+1 from by
          simp [instant,Nat.add_right_comm],Nat.add_sub_add_right,pow_succ',
        Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

theorem tip_read (hg : 0 ≤ g) (ht : 0 ≤ t) (i : MomentPair n) (f : Landscape L) :
    (slice L hg ht n).single (fun a => f (readAt L i a)) =
      walk L (instant i*t) * diagonal f * walk L (((n-instant i:ℕ):ℝ)*t) := by
  induction n with
  | zero => exact Fin.elim0 i.1
  | succ n ih =>
    rcases i with ⟨i,b⟩
    cases i using Fin.cases with
    | zero =>
      have he : (slice L hg ht (n+1)).single (fun a => f (readAt L (0,b) a)) =
          (tick L hg ht).single (fun z => f (if b then z.2 else z.1)) *
          (slice L hg ht n).single (fun _ => 1) := by
        rw [← Segment.link_single]
        simp only [mul_one]
        rfl
      rw [he,slice_single]
      cases b
      · have ha : (tick L hg ht).single (fun z => f z.1) = diagonal f * walk L t := by
          rw [← tick_single L hg ht]
          exact Segment.single_src _ _
        simp only [Bool.false_eq_true,ite_false,ha,instant,Fin.val_zero,add_zero,Nat.sub_zero,
          Nat.cast_zero,zero_mul,walk_zero,Nat.cast_add_one,add_mul,one_mul]
        rw [Matrix.mul_assoc,add_comm _ t,walk_add]
      · have ha : (tick L hg ht).single (fun z => f z.2) = walk L t * diagonal f := by
          rw [← tick_single L hg ht]
          exact Segment.single_dst _ _
        simp [ha,instant]
    | succ j =>
      have he : (slice L hg ht (n+1)).single (fun a => f (readAt L (j.succ,b) a)) =
          (tick L hg ht).single (fun _ => 1) *
          (slice L hg ht n).single (fun a => f (readAt L (j,b) a)) := by
        rw [← Segment.link_single]
        simp only [one_mul]
        rfl
      rw [he,tick_single,ih,show instant (j.succ,b) = instant (j,b)+1 from by
          simp [instant,Nat.add_right_comm],Nat.add_sub_add_right,Nat.cast_add_one,add_mul,
        one_mul,add_comm _ t,walk_add,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

end BH

end

/-!
## Closing trajectories in the canonical ensemble
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def closure (A : Op L N) : Raw L N := B L N * A * (B L N)ᵀ

theorem closure_entry (A : Op L N) (X Y : Labels L N) :
    closure A X Y = A (pack X) (pack Y) / (Real.sqrt (copies (pack X))*Real.sqrt (copies (pack Y))) := by
  simp [closure,Matrix.mul_apply,B,ite_mul,mul_ite]
  ring

theorem bare_pos (g : ℝ) {t : ℝ} (ht : 0 < t) (m n : Fock L N) : 0 < bare L N g t m n := by
  rw [bare,ext_thermal,Matrix.smul_apply,smul_eq_mul]
  exact mul_pos (Real.exp_pos _) (heat_pos g ht m n)

theorem closure_pos (g : ℝ) {t : ℝ} (ht : 0 < t) (X Y : Labels L N) :
    0 < closure (bare L N g t) X Y := by
  rw [closure_entry]
  exact div_pos (bare_pos _ ht _ _) (mul_pos (Real.sqrt_pos.mpr (copies_pos _))
    (Real.sqrt_pos.mpr (copies_pos _)))

theorem closure_trace (A : Op L N) (D : Raw L N) :
    (closure A * D).trace = (A * stamped D).trace := by
  rw [closure,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm,stamped]
  simp only [Matrix.mul_assoc]

namespace Segment

variable {Ω : Type} [Fintype Ω] (S : Segment L Ω)

def massAt (A : Op L N) (a : Family Ω N) :=
  S.value a * closure A (S.finish a) (S.start a)

def closed (A : Op L N) (F : Family Ω N → ℝ) := ∑ a, F a * S.massAt A a

theorem closed_trace (A : Op L N) (F : Family Ω N → ℝ) :
    S.closed A F = (A * stamped (S.measure N F)).trace := by
  rw [← closure_trace,Matrix.trace]
  simp only [closed,massAt,diag_apply,Matrix.mul_apply,measure_apply,mul_sum]
  simp_rw [sum_comm (s := (univ : Finset (Labels L N))) (t := (univ : Finset (Family Ω N)))]
  apply sum_congr rfl
  intro a _
  simp [fixed,ite_and,mul_ite]
  ring

end Segment

open scoped Kronecker

theorem extract_nn (k : ℕ) (x : Fock L k × Fock L (N-k)) (m : Fock L N) :
    0 ≤ extract L N k x m := by
  rw [extract,of_apply]
  split
  · exact mul_nonneg (by positivity) (B_nonneg _ _)
  · exact le_rfl

theorem induced_nn (k : ℕ) {P : Orb L} (hp : ∀ x y, 0 ≤ P x y) (m n : Fock L k) :
    0 ≤ induced k P m n := by
  simp only [induced,Matrix.mul_apply,transpose_apply,liftAll,tens,of_apply]
  exact sum_nonneg fun _ _ => mul_nonneg (sum_nonneg fun _ _ =>
    mul_nonneg (B_nonneg _ _) (prod_nonneg fun _ _ => hp _ _)) (B_nonneg _ _)

theorem split_le (k : ℕ) {P : Orb L} (hp : ∀ x y, 0 ≤ P x y)
    {A D : Op L (N-k)} {c : ℝ} (hb : ∀ x y, A x y ≤ c * D x y) (m n : Fock L N) :
    onSplit N k (induced k P) A m n ≤ c * onSplit N k (induced k P) D m n := by
  simp only [onSplit,Matrix.mul_apply,transpose_apply,Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (extract_nn _ _ _)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro y _
  rw [kronecker_apply,kronecker_apply,mul_left_comm c,mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _ _) (induced_nn _ hp _ _))
    (extract_nn _ _ _)

namespace Segment

variable {Ω : Type} [Fintype Ω] (S : Segment L Ω)

def controlled (N : ℕ) (g r c : ℝ) :=
  ∀ k ≤ N, ∀ x y, stamped (S.matrix k) x y ≤ c * bare L k g r x y

theorem moment_le {g β r c : ℝ} (hc : S.controlled N g r c) (hr : r ≤ β)
    {f : Ω → ℝ} (hf : ∀ a, 0 ≤ f a) :
    S.closed (bare L N g (β-r)) (fun a => ∏ i, (1+f (a i))) ≤
      c * pathTest N g β r (S.single f) := by
  rw [closed_trace,measure_tests,pathTest,Finset.mul_sum]
  simp only [slotTherm,← smul_eq_mul (a := c),← Matrix.trace_smul,← Matrix.mul_smul,
    ← Matrix.trace_sum,← Matrix.mul_sum]
  apply test_trace_le _ _ _ (sub_nonneg.mpr hr)
  intro x y
  rw [Matrix.sum_apply]
  apply (S.all_bound hf x y).trans
  apply sum_le_sum
  intro k _
  rw [Matrix.smul_apply,smul_eq_mul]
  exact split_le k (S.single_nn hf) (hc _ (Nat.sub_le _ _)) _ _

end Segment

def MatLimit {ι κ : Type} (A : ℕ → Matrix ι κ ℝ) (B : Matrix ι κ ℝ) :=
  ∀ x y, Tendsto (fun n => A n x y) atTop (𝓝 (B x y))

namespace MatLimit

variable {ι κ γ : Type} {A : ℕ → Matrix ι κ ℝ} {B : Matrix ι κ ℝ}

theorem const (D : Matrix ι κ ℝ) : MatLimit (fun _ => D) D :=
  fun _ _ => tendsto_const_nhds

theorem mul [Fintype κ] (h : MatLimit A B) {C : ℕ → Matrix κ γ ℝ} {D : Matrix κ γ ℝ}
    (k : MatLimit C D) : MatLimit (fun n => A n * C n) (B*D) := by
  intro x y
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum univ fun z _ => (h x z).mul (k z y)

theorem tr [Fintype ι] {C : ℕ → SqR ι} {D : SqR ι} (h : MatLimit C D) :
    Tendsto (fun n => (C n).trace) atTop (𝓝 D.trace) := by
  simp only [Matrix.trace,diag_apply]
  exact tendsto_finsetSum univ fun i _ => h i i

theorem stamp {C : ℕ → Raw L N} {D : Raw L N} (h : MatLimit C D) :
    MatLimit (fun n => stamped (C n)) (stamped D) :=
  ((const _).mul h).mul (const _)

end MatLimit

def Approaches {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (S : (n : ℕ) → Segment L (Ω n)) (g r : ℝ) :=
  ∀ k, MatLimit (fun n => (S n).matrix k) (paths L k g r)

theorem paths_add (L N : ℕ) (g r t : ℝ) :
    paths L N g (r+t) = paths L N g r * paths L N g t :=
  thermal_add (pathGen_symm _ _ _) _ _

theorem bare_add (L N : ℕ) (g r t : ℝ) :
    bare L N g (r+t) = bare L N g r * bare L N g t :=
  thermal_add (ext_symm _ _ _) _ _

theorem film_limit (L : ℕ) {g r : ℝ} (hg : 0 ≤ g) (hr : 0 < r) :
    Approaches (runFilm L hg hr.le) g r := by
  intro k X Y
  simp only [runFilm_matrix]
  exact mesh_limit hg hr X Y

namespace Approaches

variable {Ω T : ℕ → Type} [∀ n, Fintype (Ω n)] [∀ n, Fintype (T n)]
  {S : (n : ℕ) → Segment L (Ω n)} {D : (n : ℕ) → Segment L (T n)}
  {g r t c : ℝ}

theorem link (hs : Approaches S g r) (hd : Approaches D g t) :
    Approaches (fun n => (S n).link (D n)) g (r+t) := by
  intro k
  simp only [Segment.link_matrix,paths_add]
  exact (hs k).mul (hd k)

theorem controls (hs : Approaches S g r) (hr : 0 < r) (N : ℕ) (hc : 1 < c) :
    ∀ᶠ n in atTop, (S n).controlled N g r c := by
  unfold Segment.controlled
  apply (Filter.eventually_all_finite (Set.finite_Iic N)).mpr
  intro k _
  rw [Filter.eventually_all]
  intro x
  rw [Filter.eventually_all]
  intro y
  have he := (hs k).stamp x y
  rw [(paths_acts L k g r).stamp] at he
  exact he.eventually (eventually_le_nhds (lt_mul_of_one_lt_left (bare_pos g hr _ _) hc))

end Approaches

end BH

end

/-!
## The equilibrium law at an interior cut and its product moments
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem stamp_diag (F : Fock L N → ℝ) :
    Acts (diagonal (F ∘ pack)) (diagonal F) := by
  ext X m
  rw [diagonal_mul,mul_diagonal,Function.comp_apply,B,of_apply]
  split_ifs with h <;> simp [h,mul_comm]

theorem trace_avg (g β : ℝ) (F : Fock L N → ℝ) :
    (bare L N g β * diagonal F).trace = sectorZ L N g β * testAvg g β 0 F := by
  rw [testAvg,Gibbs,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  exact (mul_inv_cancel_left₀ (sector_pos L N g β).ne' _).symm

theorem pin_trace (g β r t : ℝ) (F : Fock L N → ℝ) :
    (bare L N g (β-(r+t)) *
      stamped (paths L N g r * diagonal (F ∘ pack) * paths L N g t)).trace =
      sectorZ L N g β * testAvg g β 0 F := by
  rw [(((paths_acts L N g r).product (stamp_diag F)).product (paths_acts L N g t)).stamp,
    ← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← bare_add,← bare_add,show t + (β-(r+t)) + r = β by ring,trace_avg]

namespace Segment

variable {Ω T : Type} [Fintype Ω] [Fintype T]
  (S : Segment L Ω) (D : Segment L T)

def joint (a : Family (Ω × T) N) := S.finish (Prod.fst ∘ a)

theorem pin (F : Field L N) :
    (S.link D).measure N (fun a => F (S.joint a)) = S.matrix N * diagonal F * D.matrix N := by
  unfold joint
  rw [measure_first _ _ (fun a => F (S.finish a)),measure_finish]

theorem pin_single (f : Landscape L) :
    (S.link D).single (fun a => f (S.dst a.1)) =
      S.single (fun _ => 1) * diagonal f * D.single (fun _ => 1) := by
  rw [← single_dst,← link_single]
  simp only [mul_one]

end Segment

theorem pin_limit {Ω T : ℕ → Type} [∀ n, Fintype (Ω n)] [∀ n, Fintype (T n)]
    {S : (n : ℕ) → Segment L (Ω n)} {D : (n : ℕ) → Segment L (T n)}
    {g r t : ℝ} (hs : Approaches S g r) (hd : Approaches D g t)
    (β : ℝ) (F : Fock L N → ℝ) :
    Tendsto (fun n => ((S n).link (D n)).closed (bare L N g (β-(r+t)))
      (fun a => (F ∘ pack) ((S n).joint a))) atTop (𝓝 (sectorZ L N g β * testAvg g β 0 F)) := by
  simp only [Segment.closed_trace,Segment.pin]
  rw [← pin_trace g β r t F]
  exact ((MatLimit.const (bare L N g (β-(r+t)))).mul (((hs N).mul (MatLimit.const (diagonal (F ∘ pack)))).mul (hd N)).stamp).tr

def dressed (r t : ℝ) (f : Landscape L) := walk L r * diagonal f * walk L t

theorem pin_moment (N : ℕ) {g β r t : ℝ} (hg : 0 ≤ g) (hr : 0 < r) (ht : 0 < t)
    (hb : r+t ≤ β) {f : Landscape L} (hf : ∀ x, 0 ≤ f x) :
    sectorZ L N g β * testAvg (N := N) g β 0 (prodW (fun x => 1 + f x)) ≤
      pathTest N g β (r+t) (dressed r t f) := by
  let A := runFilm L hg hr.le
  let D := runFilm L hg ht.le
  have hs := film_limit L hg hr
  have hd := film_limit L hg ht
  let w := pathTest N g β (r+t) (dressed r t f)
  have hu : Tendsto (fun c : ℝ => c*w) (𝓝[>] 1) (𝓝 w) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (α := ℝ) (x := 𝓝 1)) (s := Set.Ioi 1)).mul_const w
  apply ge_of_tendsto hu
  filter_upwards [self_mem_nhdsWithin] with c hc
  apply le_of_tendsto (pin_limit hs hd β (prodW (N := N) (fun x => 1+f x)))
  filter_upwards [(hs.link hd).controls (add_pos hr ht) N (c := c) hc,eventually_gt_atTop 0] with n hn hn'
  have h := ((A n).link (D n)).moment_le hn hb (f := fun z => f ((A n).dst z.1))
    (fun _ => hf _)
  unfold A D at h
  rw [Segment.pin_single,runFilm_single _ _ _ hn',runFilm_single _ _ _ hn'] at h
  simp only [Function.comp_apply,prodW_labels,Segment.joint,Segment.finish]
  exact h

end BH

end

/-!
## Uniform Gibbs domination at every contact point of the mesh
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem closure_symm {A : Op L N} (ha : Aᵀ = A) :
    (closure A)ᵀ = closure A := by
  rw [closure,transpose_mul,transpose_mul,transpose_transpose,ha,Matrix.mul_assoc]

theorem bare_symm (L N : ℕ) (g t : ℝ) : (bare L N g t)ᵀ = bare L N g t :=
  thermal_symm (ext_symm _ _ _) _

theorem paths_closure (L N : ℕ) (g r t : ℝ) :
    paths L N g r * closure (bare L N g t) = closure (bare L N g (r+t)) := by
  have h := paths_acts L N g r
  rw [closure,closure,← Matrix.mul_assoc,← Matrix.mul_assoc,show paths L N g r * B L N =
    B L N * bare L N g r from h,Matrix.mul_assoc (B L N),← bare_add]

theorem closure_paths (L N : ℕ) (g r t : ℝ) :
    closure (bare L N g t) * paths L N g r = closure (bare L N g (t+r)) := by
  apply transpose_injective
  rw [transpose_mul,paths_symm,closure_symm (bare_symm _ _ _ _),closure_symm (bare_symm _ _ _ _),
    paths_closure,add_comm]

theorem closure_sub {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) :
    Subkernel (closure (bare L N g t)) := by
  have hp : Subkernel (B L N * (B L N)ᵀ) := by
    constructor
    · intro i j
      rw [Matrix.mul_apply]
      exact sum_nonneg fun k _ => mul_nonneg (B_nonneg _ _) (B_nonneg _ _)
    intro i
    have h := congrFun (projection_fixes (f := fun _ : Labels L N => (1:ℝ)) (fun _ _ => rfl)) i
    rw [mulVec_mulVec] at h
    simpa [mulVec,dotProduct] using h.le
  have hh := (paths_sub hg ht).mul hp
  rw [← Matrix.mul_assoc,show paths L N g t * B L N = B L N * bare L N g t from
    paths_acts L N g t] at hh
  exact hh

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cut_diff {A D C : SqR ι} (ha : Subkernel A) (hd : Subkernel Dᵀ) (hc : Subkernel C)
    (ha' : Aᵀ = A) (hd' : Dᵀ = D) (hc' : Cᵀ = C) {a : ℝ} (hp : 0 ≤ a) (he : ∀ i j, |A i j - D i j| ≤ a)
    (m n : ℕ) (i j : ι) : |(A^m*C*A^n) i j - (D^m*C*D^n) i j| ≤ (m+n:ℝ)*a := by
  have h (k : ℕ) (x y) : |(A^k-D^k) x y| ≤ k*a := subkernel_diff ha hd hp he k x y
  have ht : Subkernel (C*A^n)ᵀ := by
    rw [transpose_mul,hc',transpose_pow,ha']
    exact (ha.pow _).mul hc
  have hu : Subkernel (D^m*C) := by
    rw [hd'] at hd
    exact (hd.pow m).mul hc
  have heq : A^m*C*A^n-D^m*C*D^n = (A^m-D^m)*(C*A^n) + D^m*C*(A^n-D^n) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  rw [← Matrix.sub_apply,heq,Matrix.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ht.right (by positivity) (h m) i j)
    (hu.left (by positivity) (h n) i j))

end

variable {g β r : ℝ}

theorem micro_accurate (L N : ℕ) (g : ℝ) (hr : 0 < r) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ X Y,
      |micro L N g (r/n) X Y - paths L N g (r/n) X Y| ≤ a/n := by
  rw [Filter.eventually_all]
  intro X
  rw [Filter.eventually_all]
  intro Y
  have hf := thermal_left (pathGen_symm L N g) 0
  rw [evolution_zero,Matrix.mul_one] at hf
  have hh := (tangent_mesh (micro_deriv L N g X Y) (hf X Y)
    (by rw [micro_zero,evolution_zero]) hr).abs
  rw [abs_zero] at hh
  filter_upwards [hh.eventually (eventually_le_nhds ha),eventually_gt_atTop 0] with n hn hn'
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  rw [le_div_iff₀ hp,mul_comm,← abs_of_pos hp,← abs_mul,abs_of_pos hp]
  exact hn

def cutAt (L N : ℕ) (g β r : ℝ) (n i : ℕ) :=
  micro L N g (r/n) ^ (n-i) * closure (bare L N g (β-r)) * micro L N g (r/n) ^ i

theorem cut_sandwich (L N : ℕ) (hg : 0 ≤ g) (hr : 0 < r) (hb : r ≤ β)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ X Y, ∀ i ≤ n,
      (1-c)*closure (bare L N g β) X Y ≤ cutAt L N g β r n i X Y ∧
      cutAt L N g β r n i X Y ≤ (1+c) * closure (bare L N g β) X Y := by
  rw [Filter.eventually_all]
  intro X
  rw [Filter.eventually_all]
  intro Y
  let a := c*closure (bare L N g β) X Y
  have ha : 0 < a := mul_pos hc (closure_pos _ (hr.trans_le hb) _ _)
  filter_upwards [micro_accurate L N g hr ha,eventually_gt_atTop 0] with n hn hn'
  intro i hi
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  have ht : 0 ≤ r/n := by positivity
  have hd : Subkernel (paths L N g (r/n))ᵀ := by rw [paths_symm]; exact paths_sub hg ht
  have he := cut_diff (micro_sub hg ht) hd (closure_sub hg (sub_nonneg.mpr hb))
    (micro_symm _ _ _ _) (paths_symm _ _ _ _) (closure_symm (bare_symm _ _ _ _))
    (div_nonneg ha.le hp.le) hn (n-i) i X Y
  have huv (k : ℕ) : paths L N g (r/n) ^ k = paths L N g (k*(r/n)) :=
    thermal_pow (pathGen_symm _ _ _) _ _
  rw [huv,huv,paths_closure,closure_paths,Nat.cast_sub hi,sub_add_cancel,mul_div_cancel₀ _ hp.ne'] at he
  rw [show ((n:ℝ)-i)*(r/n)+(β-r)+i*(r/n)=β by field_simp;ring] at he
  unfold cutAt
  unfold a at he
  exact ⟨by linarith only [(abs_le.mp he).1],by linarith only [(abs_le.mp he).2]⟩

theorem cut_control (L N : ℕ) (hg : 0 ≤ g) (hr : 0 < r) (hb : r ≤ β)
    {c : ℝ} (hc : 1 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ X Y, ∀ i ≤ n,
      cutAt L N g β r n i X Y ≤ c * closure (bare L N g β) X Y := by
  filter_upwards [cut_sandwich L N hg hr hb (sub_pos.mpr hc)] with n hn
  intro X Y i hi
  simpa only [show 1+(c-1) = c by ring] using (hn X Y i hi).2

variable {g β r : ℝ}

theorem read_mass {n : ℕ} (hg : 0 ≤ g) (hr : 0 ≤ r) (β : ℝ) (i : MomentPair n)
    (F : Fock L N → ℝ) :
    (runFilm L hg hr n).closed (bare L N g (β-r)) (fun a => F (pack (seen L i a))) =
      (cutAt L N g β r n (instant i) * diagonal (F ∘ pack)).trace := by
  rw [Segment.closed_trace,← closure_trace,runFilm]
  have h := read_test hg (div_nonneg hr (Nat.cast_nonneg n)) i (F ∘ pack)
  change (closure (bare L N g (β-r)) * ((slice L hg _ n).measure N
    (fun a => (F ∘ pack) (seen L i a)))).trace = _
  rw [h,← Matrix.mul_assoc,Matrix.trace_mul_comm,cutAt]
  simp only [Matrix.mul_assoc]

theorem read_control (L N : ℕ) (hg : 0 ≤ g) (hr : 0 < r) (hb : r ≤ β)
    {c : ℝ} (hc : 1 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ i : MomentPair n, ∀ F : Fock L N → ℝ, (∀ m, 0 ≤ F m) →
      (runFilm L hg hr.le n).closed (bare L N g (β-r)) (fun a => F (pack (seen L i a))) ≤
        c * (sectorZ L N g β * testAvg g β 0 F) := by
  filter_upwards [cut_control L N hg hr hb hc] with n hn
  intro i F hF
  rw [read_mass,← trace_avg,← (stamp_diag F).stamp,← closure_trace]
  simp only [Matrix.trace,diag_apply,mul_diagonal,Finset.mul_sum]
  apply sum_le_sum
  intro X _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hn X X _ (instant_le i)) (hF _)

end BH

end
