module

public import Mott.Mono

/-! Finite Hölder estimates for the two endpoints. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Kernel

variable {ι κ η : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
  [Fintype ι] [Fintype κ] [Fintype η]

/-- A weighted geometric mean, with the endpoint convention 0^0 = 1. -/
structure Pair where
  p : ℝ
  q : ℝ
  hp : 0 ≤ p
  hq : 0 ≤ q
  sum : p + q = 1

namespace Pair

variable (t : Pair)

def geo (a b : ℝ) : ℝ := a ^ t.p * b ^ t.q
def mix (a b : ℝ) : ℝ := t.p*a + t.q*b

theorem nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ t.geo a b :=
  mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)

theorem amgm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : t.geo a b ≤ t.mix a b :=
  Real.geom_mean_le_arith_mean2_weighted t.hp t.hq ha hb t.sum

theorem mono {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ c) (k : b ≤ d) :
    t.geo a b ≤ t.geo c d :=
  mul_le_mul (Real.rpow_le_rpow ha h t.hp) (Real.rpow_le_rpow hb k t.hq)
    (Real.rpow_nonneg hb _) (Real.rpow_nonneg (ha.trans h) _)

theorem diag {a : ℝ} (ha : 0 ≤ a) : t.geo a a = a := by
  rw [geo,← Real.rpow_add_of_nonneg ha t.hp t.hq,t.sum,Real.rpow_one]

theorem times {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    t.geo (a*c) (b*d) = t.geo a b * t.geo c d := by
  simp only [geo,Real.mul_rpow ha hc,Real.mul_rpow hb hd]
  ring

theorem div {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    t.geo (a/c) (b/d) = t.geo a b / t.geo c d := by
  simp only [geo,Real.div_rpow ha hc,Real.div_rpow hb hd]
  ring

omit [DecidableEq ι] [Fintype ι] in
theorem holder (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, t.geo (a i) (b i) ≤ t.geo (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  by_cases hp : t.p = 0
  · have hq : t.q = 1 := by simpa [hp] using t.sum
    simp [geo,hp,hq]
  by_cases hq : t.q = 0
  · have he : t.p = 1 := by simpa [hq] using t.sum
    simp [geo,he,hq]
  rcases (sum_nonneg ha).eq_or_lt with h|h
  · have he := (sum_eq_zero_iff_of_nonneg ha).mp h.symm
    rw [← h]
    simp only [geo,Real.zero_rpow hp,zero_mul]
    exact sum_nonpos fun i hi => by rw [he i hi,Real.zero_rpow hp,zero_mul]
  rcases (sum_nonneg hb).eq_or_lt with k|k
  · have he := (sum_eq_zero_iff_of_nonneg hb).mp k.symm
    rw [← k]
    simp only [geo,Real.zero_rpow hq,mul_zero]
    exact sum_nonpos fun i hi => by rw [he i hi,Real.zero_rpow hq,mul_zero]
  let A := ∑ i ∈ s, a i
  let B := ∑ i ∈ s, b i
  have ht : 0 < t.geo A B := mul_pos (Real.rpow_pos_of_pos h _) (Real.rpow_pos_of_pos k _)
  rw [← div_le_one ht,Finset.sum_div]
  refine le_trans (b := ∑ i ∈ s, t.mix (a i / A) (b i / B)) (sum_le_sum fun i hi => ?_) ?_
  · rw [← t.div (ha i hi) (hb i hi) h.le k.le]
    exact t.amgm (div_nonneg (ha i hi) h.le) (div_nonneg (hb i hi) k.le)
  simp only [mix,sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
  rw [show (∑ i ∈ s, a i)/A = 1 from div_self h.ne',
    show (∑ i ∈ s, b i)/B = 1 from div_self k.ne',mul_one,mul_one,t.sum]

omit [DecidableEq ι] [Fintype ι] in
theorem product (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∏ i ∈ s, t.geo (a i) (b i) = t.geo (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simp [geo]
  | @insert i s hi ih =>
    simp only [prod_insert hi,ih]
    rw [t.times (ha _) (hb _) (prod_nonneg fun _ _ => ha _) (prod_nonneg fun _ _ => hb _)]

end Pair

namespace Clock

variable {A B C : Clock ι} (t : Pair)

theorem holder_past (hr : ∀ S, t.mix (A.rate S) (B.rate S) ≤ C.rate S)
    (he : ∀ S i, i ∉ S → C.edge S i ≤ t.geo (A.edge S i) (B.edge S i))
    (S : Finset ι) : C.past S ≤ t.geo (A.past S) (B.past S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h,Pair.geo]
    have hp : t.geo (A.price S) (B.price S) ≤ C.price S := by
      simp only [price]
      split
      · exact (t.diag zero_le_one).le
      exact (t.amgm (A.rate_nn S) (B.rate_nn S)).trans (hr S)
    have hv : C.incoming C.past S ≤ t.geo (A.incoming A.past S) (B.incoming B.past S) := by
      unfold incoming
      apply le_trans _ (t.holder S _ _
        (fun i _ => mul_nonneg (A.nonneg _ _) (A.past_nn _))
        (fun i _ => mul_nonneg (B.nonneg _ _) (B.past_nn _)))
      apply sum_le_sum
      intro i hi
      rw [t.times (A.nonneg _ _) (B.nonneg _ _) (A.past_nn _) (B.past_nn _)]
      exact mul_le_mul (he _ _ (notMem_erase _ _)) (ih _ (erase_ssubset hi)) (C.past_nn _)
        (t.nonneg (A.nonneg _ _) (B.nonneg _ _))
    rw [A.forward h,B.forward h,C.forward h,
      t.times (A.price_pos h).le (B.price_pos h).le (A.past_nn _) (B.past_nn _)] at hv
    exact (mul_le_mul_iff_right₀ (C.price_pos h)).mp
      (hv.trans (mul_le_mul_of_nonneg_right hp (t.nonneg (A.past_nn _) (B.past_nn _))))

theorem holder (hr : ∀ S, t.mix (A.rate S) (B.rate S) ≤ C.rate S)
    (he : ∀ S i, i ∉ S → C.edge S i ≤ t.geo (A.edge S i) (B.edge S i)) :
    C.value ≤ t.geo A.value B.value := holder_past t hr he univ

end Clock

end Mott.Kernel
