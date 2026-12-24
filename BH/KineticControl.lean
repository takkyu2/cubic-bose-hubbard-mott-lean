module

public import BH.TwoTime

/-!
# Local contact energy, entropy bounds and the conductance dual
-/

@[expose] public section
noncomputable section

/-!
## Contact projection and pair counting after a local orthogonal transformation
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def fill (X : Labels L N) (i j : Fin N) (x : Site L) : Labels L N :=
  Function.update (Function.update X i x) j x

def cap (Q : Finset (Site L)) (i j : Fin N) (f : Field L N) : Field L N :=
  fun X => ∑ x ∈ Q, f (fill X i j x)

def fixAt (i : Fin N) (x : Site L) : Raw L N :=
  slot i (Matrix.of fun _ y => if x = y then (1:ℝ) else 0)

theorem fixAt_apply (i : Fin N) (x : Site L) (f : Field L N) (X : Labels L N) :
    (fixAt i x *ᵥ f) X = f (Function.update X i x) := by
  simp [fixAt, slot_apply]

theorem cap_eq (Q : Finset (Site L)) (i j : Fin N) (f : Field L N) :
    cap Q i j f = ∑ x ∈ Q, (fixAt i x * fixAt j x) *ᵥ f := by
  funext X
  simp only [cap, Finset.sum_apply, ← mulVec_mulVec, fixAt_apply, fill]

theorem tens_slot_comm (A : Fin N → Orb L) (i : Fin N) (hi : A i = 1) (R : Orb L) :
    tens A * slot i R = slot i R * tens A := by
  rw [slot, tens_mul, tens_mul]
  congr 1
  funext k
  by_cases h : k = i <;> simp [h,hi]

theorem tens_cap (Q : Finset (Site L)) (A : Fin N → Orb L) (i j : Fin N)
    (hi : A i = 1) (hj : A j = 1) (f : Field L N) :
    cap Q i j (tens A *ᵥ f) = tens A *ᵥ cap Q i j f := by
  rw [cap_eq, cap_eq, mulVec_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mulVec_mulVec, mulVec_mulVec, fixAt, fixAt, Matrix.mul_assoc, ← tens_slot_comm A j hj,
    ← Matrix.mul_assoc, ← tens_slot_comm A i hi, Matrix.mul_assoc]

def remSlots (i j : Fin N) (R : Orb L) : Fin N → Orb L :=
  fun k => if k = i ∨ k = j then 1 else R

theorem split_slots {i j : Fin N} (hij : i ≠ j) (R : Orb L) :
    liftAll N R = slot i R * slot j R * tens (remSlots i j R) := by
  rw [liftAll, slot, slot, tens_mul, tens_mul]
  congr 1
  funext k
  by_cases hi : k = i
  · simp [remSlots,hi,hij]
  by_cases hj : k = j <;> simp [remSlots,hi,hj,hij.symm]

def respects (Q : Finset (Site L)) (R : Orb L) : Prop :=
  ∀ x y, R x y ≠ 0 → (x ∈ Q ↔ y ∈ Q)

theorem respects_symm {Q : Finset (Site L)} {R : Orb L} (h : respects Q R) :
    respects Q Rᵀ := fun x y hn => (h y x hn).symm

theorem block_ortho {Q : Finset (Site L)} {R : Orb L} (h : respects Q R) (hr : Rᵀ * R = 1)
    (x y : Site L) :
    ∑ z ∈ Q, R z x * R z y = if x ∈ Q then (if x = y then 1 else 0) else 0 := by
  by_cases hx : x ∈ Q
  · rw [ite_eq_left hx, ← Matrix.one_apply, ← hr, Matrix.mul_apply]
    refine sum_subset (subset_univ _) fun z _ hz => ?_
    rw [show R z x = 0 from by_contra fun hn => hz ((h z x hn).mpr hx), zero_mul]
  rw [ite_eq_right hx]
  exact sum_eq_zero fun z hz => by
    rw [show R z x = 0 from by_contra fun hn => hx ((h z x hn).mp hz), zero_mul]

theorem two_slots (R : Orb L) {i j : Fin N} (hij : i ≠ j) (f : Field L N)
    (X : Labels L N) (z : Site L) :
    (slot i R *ᵥ slot j R *ᵥ f) (fill X i j z) =
      ∑ x, ∑ y, R z x * R z y * f (Function.update (Function.update X i x) j y) := by
  simp only [slot_apply, fill, Function.update_of_ne hij, Function.update_of_ne hij.symm,
    Function.update_self, mul_sum, mul_assoc]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Function.update_comm (β := fun _ => Site L) hij.symm z x, Function.update_idem,
    Function.update_idem]

theorem cap_rot {Q : Finset (Site L)} {R : Orb L} (h : respects Q R) (hr : Rᵀ * R = 1)
    {i j : Fin N} (hij : i ≠ j) (f : Field L N) :
    cap Q i j (slot i R *ᵥ slot j R *ᵥ f) = cap Q i j f := by
  funext X
  rw [cap, cap]
  simp_rw [two_slots R hij]
  rw [sum_comm]
  conv_lhs => enter [2, x]; rw [sum_comm]
  simp_rw [← sum_mul, block_ortho h hr, ite_mul, zero_mul, one_mul]
  simp [sum_ite_irrel, fill]

theorem cap_invariant {Q : Finset (Site L)} {R : Orb L} (h : respects Q R) (hr : Rᵀ * R = 1)
    {i j : Fin N} (hij : i ≠ j) (f : Field L N) :
    ∑ X, cap Q i j (liftAll N R *ᵥ f) X ^ 2 = ∑ X, cap Q i j f X ^ 2 := by
  rw [split_slots hij, ← mulVec_mulVec, ← mulVec_mulVec, cap_rot h hr hij,
    tens_cap Q _ i j (by simp [remSlots]) (by simp [remSlots])]
  refine sum_sq_isometry _ (tens_ortho _ ?_) _
  intro k
  unfold remSlots
  split <;> simp [hr]

def localN (Q : Finset (Site L)) (X : Labels L N) : ℝ := ∑ x ∈ Q, pop X x

def localPairs (Q : Finset (Site L)) (X : Labels L N) : ℝ :=
  ∑ x ∈ Q, pop X x * (pop X x - 1)

theorem localN_sum (Q : Finset (Site L)) (X : Labels L N) :
    localN Q X = ∑ i, if X i ∈ Q then (1:ℝ) else 0 := by
  simp only [localN, pop, occ_sum]
  rw [sum_comm]
  simp

theorem localN_nonneg (Q : Finset (Site L)) (X : Labels L N) :
    0 ≤ localN Q X := sum_nonneg fun _ _ => pop_nonneg _ _

theorem localN_rot {Q : Finset (Site L)} {R : Orb L} (h : respects Q R) (hr : Rᵀ * R = 1)
    (f : Field L N) :
    ∑ X, localN Q X * (liftAll N R *ᵥ f) X ^ 2 = ∑ X, localN Q X * f X ^ 2 := by
  let a := fun x => if x ∈ Q then (1:ℝ) else 0
  have hq : Rᵀ * diagonal a * R = diagonal a := by
    have he : diagonal a * R = R * diagonal a := by
      ext x y
      rw [diagonal_mul, mul_diagonal]
      by_cases hn : R x y = 0
      · simp [hn]
      simp [a, h x y hn, mul_comm]
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, hr, one_mul]
  have hh := second_transform hr (diagonal a) f
  have hn (X : Labels L N) : (∑ x, a x * pop X x) = localN Q X := by rw [pop_sum, localN_sum]
  rw [hq, second_diag, second_diag] at hh
  simp_rw [hn] at hh
  exact hh

theorem localN_fill (Q : Finset (Site L)) (X : Labels L N) (i j : Fin N)
    {x y : Site L} (hx : x ∈ Q) (hy : y ∈ Q) :
    localN Q (fill X i j x) = localN Q (fill X i j y) := by
  rw [localN_sum, localN_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = j
  · simp [fill, hk, hx, hy]
  simp only [fill, Function.update_of_ne hk]
  by_cases hi : k = i <;> simp [hi, hx, hy]

theorem pop_update (X : Labels L N) (i : Fin N) (x z : Site L) :
    pop (Function.update X i x) z =
      pop X z - (if X i = z then (1:ℝ) else 0) + (if x = z then 1 else 0) := by
  simp only [pop, occ_sum]
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun k =>
    if X k = z then (1:ℝ) else 0) (mem_univ i), Function.update_self, add_sub_cancel_right]
  congr 1
  exact sum_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]

theorem pop_fill {i j : Fin N} (hij : i ≠ j) (X : Labels L N) {x y : Site L} (h : x ≠ y) :
    pop (fill X i j y) y = pop (fill X i j x) y + 2 := by
  simp only [fill, pop_update, Function.update_of_ne hij.symm, h, ↓reduceIte]
  ring

theorem sum_fill {i j : Fin N} (hij : i ≠ j) (x : Site L) (f : Field L N) :
    ∑ X, f (fill X i j x) = volume L ^ 2 * ∑ X,
      if X i = x then (if X j = x then f X else 0) else 0 := by
  rw [sq, mul_assoc, sum_saved i x (fun X => if X j = x then f X else 0)]
  simp only [Function.update_of_ne hij.symm]
  rw [sum_saved j x (fun X => f (Function.update X i x))]
  exact sum_congr rfl fun X _ => by
    rw [Function.update_comm (β := fun _ => Site L) hij.symm, fill]

theorem pop_two (X : Labels L N) (x : Site L) :
    (∑ i, ∑ j ∈ univ.erase i, if X i = x then (if X j = x then (1:ℝ) else 0) else 0) =
      pop X x * (pop X x - 1) := by
  have h (i : Fin N) : (∑ j ∈ univ.erase i, if X i = x then
      (if X j = x then (1:ℝ) else 0) else 0) =
      (if X i = x then (1:ℝ) else 0) * (pop X x - 1) := by
    by_cases hi : X i = x
    · rw [pop, occ_sum, ← sum_erase_add _ _ (mem_univ i)]
      simp [hi]
    simp [hi]
  simp_rw [h, ← sum_mul, pop, occ_sum]

theorem two_sum (x : Site L) (f : Field L N) :
    (∑ i, ∑ j ∈ univ.erase i, ∑ X, f (fill X i j x)) =
      volume L ^ 2 * ∑ X, pop X x * (pop X x - 1) * f X := by
  simp_rw [← pop_two]
  simp only [sum_mul, ite_mul, zero_mul, one_mul]
  conv_rhs => rhs; rw [sum_comm]; enter [2, i]; rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [← mul_sum]
  exact sum_fill (mem_erase.mp hj).1.symm x f

def capForm (Q : Finset (Site L)) (f : Field L N) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, ∑ X, cap Q i j f X ^ 2

theorem capForm_rot {Q : Finset (Site L)} {R : Orb L} (h : respects Q R) (hr : Rᵀ * R = 1)
    (f : Field L N) : capForm Q (liftAll N R *ᵥ f) = capForm Q f :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ hj => cap_invariant h hr (mem_erase.mp hj).1.symm f

theorem capForm_le (Q : Finset (Site L)) (f : Field L N) :
    capForm Q f ≤ volume L ^ 2 * ((Q.card : ℝ) * ∑ X, localPairs Q X * f X ^ 2) := by
  have he (X : Labels L N) (i j : Fin N) : cap Q i j f X ^ 2 ≤
      (Q.card : ℝ) * ∑ x ∈ Q, f (fill X i j x)^2 := by
    simpa [cap] using sum_mul_sq_le_sq_mul_sq Q (fun _ => (1:ℝ)) (fun x => f (fill X i j x))
  apply (sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ.erase i)
    (fun j _ => sum_le_sum (s := univ) (fun X _ => he X i j)))).trans
  apply le_of_eq
  simp only [← mul_sum]
  conv_lhs =>
    rhs
    enter [2, i, 2, j]
    rw [sum_comm]
  conv_lhs =>
    rhs
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm]
  simp_rw [two_sum _ (fun X => f X ^ 2), ← mul_sum]
  rw [sum_comm, mul_left_comm]
  simp only [localPairs, sum_mul]

end BH

end

/-!
## Occupancy-dependent cutoff and weighted Young bounds without a local number restriction
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def cut (C n : ℝ) : ℝ := min 1 (C/n)

theorem cut_range {C n : ℝ} (hc : 0 ≤ C) (hn : 0 ≤ n) :
    cut C n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg hc hn), min_le_left _ _⟩

theorem cut_cap {C n : ℝ} (hc : 0 ≤ C) (hn : 0 ≤ n) : cut C n * n ≤ C := by
  rcases hn.eq_or_lt with rfl | hh
  · simpa
  exact (le_div_iff₀ hh).mp (min_le_right 1 _)

theorem cut_tangent {C n : ℝ} (_hc : 0 ≤ C) (hn : 0 ≤ n) :
    C * n - (C/2)^2 ≤ cut C n * n^2 := by
  rcases hn.eq_or_lt with rfl | hh
  · simp [sq_nonneg]
  rcases le_total n C with h | h
  · rw [cut, min_eq_left ((one_le_div hh).mpr h)]
    nlinarith only [sq_nonneg (n - C/2)]
  rw [cut, min_eq_right ((div_le_one hh).mpr h), sq n, ← mul_assoc, div_mul_cancel₀ _ hh.ne']
  exact sub_le_self _ (sq_nonneg _)

def firstCost (C D p : ℝ) := p/C + 1/D
def secondCost (C D p : ℝ) := (C+D)/(p-1)

theorem pair_young {C D p : ℝ} (hc : 0 < C) (hd : 0 < D) (hp : 0 ≤ p) (a b : ℝ) :
    -(firstCost C D p * a^2 + secondCost C D (p+2) * b^2) ≤ 2 * a * b := by
  have h₁ : 0 < firstCost C D p := by unfold firstCost; positivity
  have h₂ : 1 ≤ firstCost C D p * secondCost C D (p+2) := by
    rw [firstCost, secondCost, show p+2-1=p+1 by ring]
    field_simp
    nlinarith [mul_nonneg hp (sq_nonneg D)]
  apply le_of_mul_le_mul_left _ h₁
  linarith only [sq_nonneg (firstCost C D p * a + b), mul_le_mul_of_nonneg_right h₂ (sq_nonneg b)]

theorem sum_pair_young {α : Type} (S : Finset α) (D p b : α → ℝ) {C w : ℝ}
    (hc : 0 < C) (hw : w ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ x ∈ S, 0 < D x) (hp : ∀ x ∈ S, 0 ≤ p x) (a : ℝ) :
    (w - (∑ x ∈ S, firstCost C (D x) (p x)) * w^2) * a^2 -
      (∑ x ∈ S, secondCost C (D x) (p x+2) * (b x)^2) ≤ (a + ∑ x ∈ S, b x)^2 := by
  have h := sum_le_sum fun x hx => pair_young hc (hd x hx) (hp x hx) (w*a) (b x)
  rw [sum_neg_distrib, sum_add_distrib, ← sum_mul, ← mul_sum] at h
  linarith only [h, mul_nonneg hw.1 (sq_nonneg (∑ x ∈ S, b x)),
    mul_le_mul_of_nonneg_right hw.2 (sq_nonneg (a + ∑ x ∈ S, b x))]

def baseTerm (Q : Finset (Site L)) (z : Site L) (C : ℝ) (D : Site L → ℝ)
    (X : Labels L N) : ℝ :=
  let w := cut C (localN Q X)
  w - (∑ x ∈ Q.erase z, firstCost C (D x) (pop X x)) * w^2

def pairLower (Q : Finset (Site L)) (z : Site L) (C : ℝ) (D : Site L → ℝ)
    (X : Labels L N) : ℝ :=
  pop X z * (pop X z - 1) * baseTerm Q z C D X -
  ∑ x ∈ Q.erase z, pop X x * (pop X x - 1) * secondCost C (D x) (pop X x)

theorem cap_single {Q : Finset (Site L)} {z : Site L} (hz : z ∈ Q) {C : ℝ} (hc : 0 < C)
    {D : Site L → ℝ} (hd : ∀ x ∈ Q.erase z, 0 < D x) (f : Field L N)
    {i j : Fin N} (hij : i ≠ j) (X : Labels L N) :
    baseTerm Q z C D (fill X i j z) * f (fill X i j z)^2 -
      ∑ x ∈ Q.erase z, secondCost C (D x) (pop (fill X i j x) x) * (f (fill X i j x))^2 ≤
        cap Q i j f X ^ 2 := by
  rw [cap, ← add_sum_erase Q _ hz]
  have h := sum_pair_young (Q.erase z) D (pop (fill X i j z)) (fun x => f (fill X i j x))
    hc (cut_range hc.le (localN_nonneg Q (fill X i j z))) hd (fun _ _ => pop_nonneg _ _)
    (f (fill X i j z))
  convert h using 2
  congr 1
  exact sum_congr rfl fun x hx => by rw [pop_fill hij X (mem_erase.mp hx).1.symm]

theorem cap_weighted {Q : Finset (Site L)} {z : Site L} (hz : z ∈ Q) {C : ℝ} (hc : 0 < C)
    {D : Site L → ℝ} (hd : ∀ x ∈ Q.erase z, 0 < D x) (f : Field L N) :
    volume L ^ 2 * ∑ X, pairLower Q z C D X * f X ^ 2 ≤ capForm Q f := by
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ.erase i) fun j hj =>
    sum_le_sum (s := univ) fun X _ => cap_single hz hc hd f (mem_erase.mp hj).1.symm X
  apply le_trans _ h
  simp only [sum_sub_distrib, two_sum z (fun X => baseTerm Q z C D X * f X ^ 2)]
  conv_rhs =>
    rhs
    enter [2, i, 2, j]
    rw [sum_comm]
  conv_rhs => rhs; enter [2, i]; rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  simp_rw [fun x => two_sum x (fun X => secondCost C (D x) (pop X x) * f X ^ 2),
    ← mul_sum, ← mul_sub]
  conv_rhs => rhs; rhs; rw [sum_comm]
  apply le_of_eq
  simp only [pairLower, sub_mul, sum_mul, sum_sub_distrib, mul_assoc]

theorem base_cost {n p C S : ℝ} (hc : 0 < C) (hp : 0 ≤ p) (hn : p ≤ n)
    (hs : 0 ≤ S) (hs' : S ≤ 1) :
    (1-S) * (C*n - (C/2)^2) - n - 3*C*(n-p) ≤
    p*(p-1) * (cut C n - ((n-p)/C + S) * cut C n ^ 2) := by
  let w := cut C n
  have hw : w ∈ Set.Icc (0:ℝ) 1 := cut_range hc.le (hp.trans hn)
  have ht : w * n ≤ C := cut_cap hc.le (hp.trans hn)
  have hpn := mul_le_mul_of_nonneg_left hn hw.1
  have h₁ : w * (n^2 - p*(p-1)) ≤ n + 2*C*(n-p) := by
    have h : w * (n+p) ≤ 2*C := by linarith only [ht,hpn]
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hn),
      mul_le_mul_of_nonneg_right hw.2 hp, hn]
  have h₂ : p*(p-1)*w^2 ≤ C^2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hw.1 hp) (hpn.trans ht) 2
    linarith only [h,mul_nonneg hp (sq_nonneg w)]
  have h₃ : p*(p-1)*w^2 ≤ w*n^2 := by
    have h := mul_le_mul (pow_le_pow_left₀ hp hn 2) (show w^2 ≤ w by
      nlinarith [hw.1,hw.2]) (sq_nonneg w) (sq_nonneg n)
    linarith only [h,mul_nonneg hp (sq_nonneg w)]
  have he : C^2*((n-p)/C) = C*(n-p) := by field_simp
  have h₄ := mul_le_mul_of_nonneg_right h₂ (div_nonneg (sub_nonneg.mpr hn) hc.le)
  rw [he] at h₄
  have hh : (1-S) * (C*n - (C/2)^2) ≤ (1-S)*(w*n^2) :=
    mul_le_mul_of_nonneg_left (cut_tangent hc.le (hp.trans hn)) (by linarith only [hs'])
  unfold w at *
  linarith only [h₁,h₄,hh,mul_le_mul_of_nonneg_left h₃ hs]

theorem second_cost {C D p : ℝ} (hc : 0 < C) (hd : 0 < D) (hp : 0 ≤ p) :
    p*(p-1)*secondCost C D p ≤ (C+D)*p := by
  by_cases h : p-1 = 0
  · rw [h, mul_zero, zero_mul]; positivity
  unfold secondCost
  exact le_of_eq (by field_simp)

theorem pair_estimate {Q : Finset (Site L)} {z : Site L} (hz : z ∈ Q) {C : ℝ} (hc : 0 < C)
    {D : Site L → ℝ} (hd : ∀ x ∈ Q.erase z, 0 < D x)
    (hs : ∑ x ∈ Q.erase z, 1 / D x ≤ 1) (X : Labels L N) :
    (1 - ∑ x ∈ Q.erase z, 1 / D x) * (C * localN Q X - (C/2)^2) - localN Q X -
      ∑ x ∈ Q.erase z, (4*C + D x) * pop X x ≤ pairLower Q z C D X := by
  have hn : (∑ x ∈ Q.erase z, pop X x) = localN Q X - pop X z := by
    rw [localN, ← sum_erase_add _ _ hz, add_sub_cancel_right]
  have he : pop X z ≤ localN Q X := single_le_sum (f := pop X) (fun x _ => pop_nonneg X x) hz
  have h₀ := base_cost hc (pop_nonneg X z) he
    (sum_nonneg fun x hx => (one_div_pos.mpr (hd x hx)).le) hs
  have h₁ := sum_le_sum fun x hx => second_cost hc (hd x hx) (pop_nonneg X x)
  simp only [pairLower, baseTerm, firstCost, sum_add_distrib, ← sum_div, hn]
  have h₂ : ∑ x ∈ Q.erase z, (4*C + D x) * pop X x =
      3*C*(localN Q X-pop X z) + ∑ x ∈ Q.erase z, (C+D x) * pop X x := by
    rw [← hn, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h₂]
  linarith only [h₀,h₁]

theorem block_contact {Q : Finset (Site L)} {z : Site L} (hz : z ∈ Q)
    {R : Orb L} (h : respects Q R) (hr : Rᵀ * R = 1) {C : ℝ} (hc : 0 < C)
    {D : Site L → ℝ} (hd : ∀ x ∈ Q.erase z, 0 < D x)
    (hs : ∑ x ∈ Q.erase z, 1 / D x ≤ 1) (f : Field L N) :
    ∑ X, ((1 - ∑ x ∈ Q.erase z, 1 / D x) * (C * localN Q X - (C/2)^2) - localN Q X -
      ∑ x ∈ Q.erase z, (4*C + D x) * pop X x) * f X ^ 2 ≤
    (Q.card : ℝ) * ∑ X, localPairs Q X * (liftAll N R *ᵥ f) X ^ 2 := by
  apply (sum_le_sum fun X _ => mul_le_mul_of_nonneg_right (pair_estimate hz hc hd hs X)
    (sq_nonneg (f X))).trans
  apply le_of_mul_le_mul_left _ (pow_pos (volume_pos L) 2)
  apply (cap_weighted hz hc hd f).trans
  rw [← capForm_rot h hr f]
  exact capForm_le _ _

end BH

end

/-!
## Local mode bound and averaging over all translates
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

/-- Real modes of a Neumann restriction, with zero extension of the generator. -/
structure BoxModes (Q : Finset (Site L)) (A : Orb L) where
  R : Orb L
  z : Site L
  e : Site L → ℝ
  mem : z ∈ Q
  ortho : Rᵀ * R = 1
  support : respects Q R
  spec : Rᵀ * A * R = diagonal e
  constant : e z = 0
  off : ∀ x ∉ Q, e x = 0
  positive : ∀ x ∈ Q.erase z, 0 < e x

variable {Q : Finset (Site L)} {A : Orb L}

def invTrace (b : BoxModes Q A) := ∑ x ∈ Q.erase b.z, 1 / b.e x

theorem BoxModes.card_pos (b : BoxModes Q A) : (0:ℝ) < Q.card :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,b.mem⟩)

theorem BoxModes.energy (b : BoxModes Q A) (f : Field L N) :
    secondForm A (liftAll N b.R *ᵥ f) =
      ∑ X, (∑ x ∈ Q.erase b.z, b.e x * pop X x) * f X ^ 2 := by
  rw [second_transform b.ortho, b.spec, second_diag]
  refine sum_congr rfl fun X _ => ?_
  congr 1
  symm
  refine sum_subset (subset_univ _) fun x _ hx => ?_
  by_cases hi : x = b.z
  · simp [hi, b.constant]
  rw [b.off x (fun h => hx (mem_erase.mpr ⟨hi,h⟩)), zero_mul]

def boxMass (Q : Finset (Site L)) (f : Field L N) := ∑ X, localN Q X * f X^2

def boxPairs (Q : Finset (Site L)) (f : Field L N) := ∑ X, localPairs Q X * f X^2

theorem boxMass_rot (b : BoxModes Q A) (f : Field L N) :
    boxMass Q (liftAll N b.R *ᵥ f) = boxMass Q f :=
  localN_rot b.support b.ortho f

def mass (f : Field L N) : ℝ := ∑ X, f X ^ 2

theorem mass_rot (b : BoxModes Q A) (f : Field L N) :
    mass (liftAll N b.R *ᵥ f) = mass f :=
  sum_sq_isometry _ (lift_ortho N b.ortho) f

theorem tangent_scaled_aux (b : BoxModes Q A) {C g k : ℝ} (hc : 0 < C) (hg : 0 < g)
    (gap : ∀ x ∈ Q.erase b.z, 4*g*C ≤ k * (Q.card * b.e x))
    (ht : g / Q.card * invTrace b ≤ 1) (f : Field L N) :
    g * ((1 - g / Q.card * invTrace b) * (C * boxMass Q f - (C/2)^2 * mass f)
        - boxMass Q f) ≤
      g * Q.card * boxPairs Q (liftAll N b.R *ᵥ f) +
        (1+k) * Q.card * secondForm A (liftAll N b.R *ᵥ f) := by
  have hm := b.card_pos
  let D := fun x => Q.card * b.e x / g
  have hd (x) (hx : x ∈ Q.erase b.z) : 0 < D x := by
    have := b.positive x hx
    unfold D
    positivity
  have he : ∑ x ∈ Q.erase b.z, 1/D x = g / Q.card * invTrace b := by
    rw [invTrace, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have := b.positive x hx
    unfold D
    field_simp
  have h := block_contact b.mem b.support b.ortho hc hd (he.trans_le ht) f
  rw [he] at h
  let cost := fun X : Labels L N => ∑ x ∈ Q.erase b.z, (4*C + D x) * pop X x
  have hcost : g * (∑ X, cost X * f X^2) ≤
      (1+k) * Q.card * secondForm A (liftAll N b.R *ᵥ f) := by
    rw [b.energy, mul_sum, mul_sum]
    refine sum_le_sum fun X _ => ?_
    unfold cost
    rw [← mul_assoc, ← mul_assoc, mul_sum, mul_sum]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine sum_le_sum fun x hx => ?_
    rw [← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pop_nonneg _ _)
    unfold D
    rw [mul_add, mul_div_cancel₀ _ hg.ne']
    linarith only [gap x hx]
  have h' : (1 - g / Q.card * invTrace b) * (C * boxMass Q f - (C/2)^2 * mass f)
        - boxMass Q f - ∑ X, cost X * f X ^ 2 ≤
      Q.card * boxPairs Q (liftAll N b.R *ᵥ f) := by
    simp only [boxMass, mass, boxPairs, cost, mul_sum, ← sum_sub_distrib, sub_mul, mul_assoc] at h ⊢
    exact h
  linarith only [mul_le_mul_of_nonneg_left h' hg.le,hcost]

theorem tangent_scaled (b : BoxModes Q A) {C g k : ℝ} (hc : 0 < C) (hg : 0 < g)
    (gap : ∀ x ∈ Q.erase b.z, 4*g*C ≤ k * (Q.card * b.e x))
    (ht : g / Q.card * invTrace b ≤ 1) (f : Field L N) :
    g * ((1 - g / Q.card * invTrace b) * (C * boxMass Q f - (C/2)^2 * mass f)
        - boxMass Q f) ≤
      g * Q.card * boxPairs Q f + (1+k) * Q.card * secondForm A f := by
  have h := tangent_scaled_aux b hc hg gap ht ((liftAll N b.R)ᵀ *ᵥ f)
  rw [← boxMass_rot b, ← mass_rot b, mulVec_mulVec,
    mul_eq_one_comm.mp (lift_ortho N b.ortho), one_mulVec] at h
  exact h

theorem tangent (b : BoxModes Q A) {C g : ℝ} (hc : 0 < C) (hg : 0 < g)
    (gap : ∀ x ∈ Q.erase b.z, 8*g*C ≤ Q.card * b.e x)
    (ht : g / Q.card * invTrace b ≤ 1) (f : Field L N) :
    g * ((1 - g / Q.card * invTrace b) * (C * boxMass Q f - (C/2)^2 * mass f)
        - boxMass Q f) ≤
      g * Q.card * boxPairs Q f + (3/2) * Q.card * secondForm A f := by
  have hh := tangent_scaled b hc hg (k := 1/2) (fun x hx => by linarith only [gap x hx]) ht f
  rwa [show (1:ℝ)+1/2=3/2 by norm_num] at hh

def moved (f : Field L N) (x : Site L) : Field L N := fun X => f (X + fun _ => x)

theorem moved_sum (f : Field L N) (w : Labels L N → ℝ) (x : Site L) :
    ∑ X, w X * moved f x X ^ 2 = ∑ X, w (X - fun _ => x) * f X ^ 2 := by
  rw [← sum_back (fun X => w X * moved f x X ^ 2) (fun _ => x)]
  exact sum_congr rfl fun _ _ => by simp [moved]

theorem moved_mass (f : Field L N) (x : Site L) : mass (moved f x) = mass f :=
  sum_shift (fun X => f X ^ 2) (fun _ => x)

theorem moved_pop (X : Labels L N) (x y : Site L) :
    pop (X - fun _ => x) y = pop X (y+x) := by
  simp only [pop, occ_sum, Pi.sub_apply, sub_eq_iff_eq_add]

theorem moved_boxMass (Q : Finset (Site L)) (f : Field L N) :
    ∑ x, boxMass Q (moved f x) = Q.card * N * mass f := by
  simp_rw [boxMass, moved_sum]
  rw [sum_comm, mass, mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [← sum_mul]
  congr 1
  simp only [localN, moved_pop]
  rw [sum_comm]
  have he (y : Site L) : ∑ x, pop X (y+x) = N := by
    refine (Equiv.sum_comp (Equiv.addLeft y) (pop X)).trans ?_
    simp only [pop, ← Nat.cast_sum, occupation_sum]
  simp_rw [he]
  simp

theorem moved_boxPairs (Q : Finset (Site L)) (f : Field L N) :
    ∑ x, boxPairs Q (moved f x) = 2 * Q.card * ∑ X, pairs (pack X) * f X ^ 2 := by
  simp_rw [boxPairs, moved_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [← sum_mul, ← mul_assoc]
  congr 1
  simp only [localPairs, moved_pop]
  rw [sum_comm]
  have he (y : Site L) : ∑ x, pop X (y+x) * (pop X (y+x) - 1) = 2 * pairs (pack X) := by
    refine (Equiv.sum_comp (Equiv.addLeft y) (fun x => pop X x * (pop X x - 1))).trans ?_
    rw [pairs,
      mul_div_cancel₀ _ two_ne_zero]
    rfl
  simp_rw [he]
  simp
  ring

def boxKinetic (A : Orb L) (N : ℕ) (m : ℝ) : Prop :=
  ∀ f : Field L N, (∑ x, secondForm A (moved f x)) ≤ m * ∑ j, grad f j

theorem averaged_contact (b : BoxModes Q A) {g : ℝ} (hg : 0 < g) (hN : 0 < N)
    (gap : ∀ x ∈ Q.erase b.z, 16 * g * rho L N ≤ b.e x)
    (ht : g / Q.card * invTrace b ≤ 1) (hk : boxKinetic A N Q.card) (f : Field L N) :
    ((1 - g / Q.card * invTrace b) * g * rho L N * N - g * N / Q.card) * mass f ≤
      2*g * (∑ X, pairs (pack X) * f X ^ 2) + 3/2 * ∑ j, grad f j := by
  let C := 2 * Q.card * rho L N
  have hm := b.card_pos
  have hc : 0 < C := mul_pos (by positivity) (rho_pos _ hN)
  have hx (x) (h : x ∈ Q.erase b.z) : 8*g*C ≤ Q.card * b.e x := by
    unfold C
    linarith only [mul_le_mul_of_nonneg_left (gap x h) hm.le]
  have hh := sum_le_sum (s := univ) fun x _ => tangent b hc hg hx ht (moved f x)
  simp only [moved_mass, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, moved_boxMass, moved_boxPairs] at hh
  have hce : C * (Q.card * (N:ℝ) * mass f) -
      (Fintype.card (Site L) : ℝ) * ((C/2)^2 * mass f) =
        (Q.card : ℝ)^2 * rho L N * N * mass f := by
    change _ - volume L * _ = _
    unfold C
    linear_combination -(Q.card:ℝ)^2 * rho L N * mass f * rho_volume L N
  rw [mul_left_comm ((C/2)^2), hce] at hh
  have hk' := mul_le_mul_of_nonneg_left (hk f) (show (0:ℝ) ≤ 3/2 * Q.card by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  have hdiv : (Q.card:ℝ)^2 * (g * N / Q.card) * mass f = g * Q.card * N * mass f := by
    field_simp
  linarith only [hh,hk',hdiv]

theorem kinetic_modes (L N : ℕ) (g T : ℝ) :
    kinetic L N g T =
      ∑ i, prob (energies L N g) T i * (∑ j, grad (B L N *ᵥ mode g i) j) := by
  simp only [kinetic, avg_eq, dia_form, mode_unit, mul_one, mul_sub, sum_sub_distrib,
    ← sum_mul, prob_sum, one_mul, mul_sum]
  rw [sum_comm (s := (univ : Finset (Fock L N))), sub_sub_cancel]

theorem averaged_thermal (b : BoxModes Q A) {g : ℝ} (hg : 0 < g) (hN : 0 < N)
    (gap : ∀ x ∈ Q.erase b.z, 16 * g * rho L N ≤ b.e x)
    (ht : g / Q.card * invTrace b ≤ 1) (hk : boxKinetic A N Q.card) (T : ℝ) :
    (1 - g / Q.card * invTrace b) * g * rho L N * N / 2 - g * N / (2*Q.card) +
      kinetic L N g T / 4 ≤ avg g T (H L N g) + 6 * N := by
  let u := (1 - g / Q.card * invTrace b) * g * rho L N * N / 2 - g * N / (2*Q.card)
  have he (i : Fock L N) : u + (∑ j, grad (B L N *ᵥ mode g i) j) / 4 ≤
      mode g i ⬝ᵥ H L N g *ᵥ mode g i + 6 * N := by
    have hh := averaged_contact b hg hN gap ht hk (B L N *ᵥ mode g i)
    have hm : mass (B L N *ᵥ mode g i) = 1 := by
      simp only [mass,sq]
      exact (B_pair _ _).trans (mode_unit _ _)
    rw [hm, mul_one] at hh
    have hl := energy_labels g (mode g i)
    rw [mode_unit, mul_one] at hl
    unfold u
    rw [show g * N / (2*Q.card) = g * N / Q.card / 2 by ring]
    linarith only [hh,hl]
  have hh := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (he i)
    (prob_nonneg (energies L N g) T i)
  simp only [mul_add, sum_add_distrib, ← sum_mul, prob_sum, one_mul,
    ← mul_div_assoc, ← sum_div] at hh
  rw [avg_eq, kinetic_modes]
  exact hh

end BH

end

/-!
## The canonical entropy estimate and the excited-mode partition product
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem log_comparison {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * (Real.log b - Real.log a) ≤ b - a := by
  rcases ha.eq_or_lt with rfl | h
  · simpa using hb.le
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb h)) h.le
  rw [Real.log_div hb.ne' h.ne', mul_sub a (b/a), mul_div_cancel₀ _ h.ne', mul_one] at ht
  exact ht

theorem orth_cols {α : Type} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hm : Mᵀ * M = 1) (i : α) : ∑ k, M k i ^ 2 = 1 := by
  have he := congrArg (fun A : Matrix α α ℝ => A i i) hm
  simpa only [sq, Matrix.mul_apply, transpose_apply, one_apply_eq] using he

theorem entropy_cross {α : Type} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hm : Mᵀ * M = 1) {p q : α → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hp' : ∑ i, p i = 1) (hq' : ∑ i, q i = 1) :
    entropy p ≤ ∑ i, p i * (∑ k, M k i ^ 2 * (-Real.log (q k))) := by
  have hrow (k) : ∑ i, M k i ^ 2 = 1 := orth_cols (M := Mᵀ)
    (by rw [transpose_transpose]; exact mul_eq_one_comm.mp hm) k
  have h (i k) : M k i ^ 2 * (p i * (-Real.log (p i))) ≤
      p i * (M k i ^ 2 * -Real.log (q k)) + (q k * M k i ^ 2 - p i * M k i ^ 2) := by
    linarith only [mul_le_mul_of_nonneg_left (log_comparison (hp i) (hq k)) (sq_nonneg (M k i))]
  have ht := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun k _ => h i k
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, orth_cols hm, one_mul, mul_one] at ht
  rw [sum_comm (f := fun i k => q k * M k i ^ 2), hp'] at ht
  simp only [← mul_sum, hrow, mul_one, hq', sub_self, add_zero] at ht
  exact ht

def logPartition {α : Type} [Fintype α] (E : α → ℝ) (a : ℝ) : ℝ :=
  Real.log (∑ i, weight (E i) a)

theorem weight_sum_pos {α : Type} [Fintype α] [Nonempty α] (E : α → ℝ) (a : ℝ) :
    0 < ∑ i, weight (E i) a := sum_pos (fun _ _ => weight_pos _ _) univ_nonempty

theorem entropy_variational {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {M : Matrix α α ℝ} (hm : Mᵀ * M = 1) {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (E : α → ℝ) (a : ℝ) :
    entropy p ≤ a * (∑ i, p i * ∑ k, E k * M k i ^ 2) + logPartition E a := by
  let z := ∑ k, weight (E k) a
  let q := fun k => weight (E k) a / z
  have hz : 0 < z := weight_sum_pos E a
  have hq : ∀ k, 0 < q k := fun k => div_pos (weight_pos _ _) hz
  have hq' : ∑ k, q k = 1 := by unfold q; rw [← sum_div]; exact div_self hz.ne'
  apply (entropy_cross hm hp hq hp' hq').trans
  have he (i : α) : ∑ k, M k i ^ 2 * (-Real.log (q k)) =
      a * (∑ k, E k * M k i ^ 2) + logPartition E a := by
    conv_rhs => rhs; rw [← one_mul (logPartition E a), ← orth_cols hm i]
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold q
    rw [Real.log_div (weight_pos _ _).ne' hz.ne', weight, Real.log_exp]
    change _ = _ + _ * Real.log z
    ring
  simp only [he, mul_add, sum_add_distrib, ← sum_mul, hp', one_mul, mul_left_comm _ a, ← mul_sum, le_refl]

def sumEnergy (N : ℕ) (e : Site L → ℝ) (m : Fock L N) : ℝ :=
  ∑ x, e x * (occ m x : ℝ)

theorem sector_diag (e : Site L → ℝ) (v : Fock L N → ℝ) :
    secondForm (diagonal e) (B L N *ᵥ v) = ∑ m, sumEnergy N e m * v m ^ 2 := by
  have h := B_pair v (diagonal (sumEnergy N e) *ᵥ v)
  simp only [dotProduct, B_diag, mulVec_diagonal] at h
  rw [second_diag]
  change (∑ X, sumEnergy N e (pack X) * _ ^ 2) = _
  convert h using 1 <;> exact sum_congr rfl fun _ _ => by ring

theorem sector_modes {A R : Orb L} (hr : Rᵀ * R = 1) {e : Site L → ℝ}
    (he : Rᵀ * A * R = diagonal e) (v : Fock L N → ℝ) :
    secondForm A (B L N *ᵥ v) = ∑ m, sumEnergy N e m * ((induced N R)ᵀ *ᵥ v) m ^ 2 := by
  rw [← sector_diag, induced_transpose, induced_vec, ← lift_transpose, ← he,
    ← second_transform hr, mulVec_mulVec, mul_eq_one_comm.mp (lift_ortho N hr), one_mulVec]

theorem entropy_energy {A : Orb L} (b : BoxModes (univ : Finset (Site L)) A)
    (hk : ∀ f : Field L N, secondForm A f ≤ ∑ j, grad f j) (g T : ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    entropy (prob (energies L N g) T) ≤ a * kinetic L N g T +
      logPartition (sumEnergy N b.e) a := by
  let M := (induced N b.R)ᵀ * modes L N g
  have hm : Mᵀ * M = 1 := by
    unfold M
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (induced N b.R), mul_eq_one_comm.mp (induced_ortho N b.ortho),
      one_mul, modes_left]
  apply (entropy_variational hm (prob_nonneg _ _) (prob_sum _ _) _ _).trans
  rw [kinetic_modes]
  apply add_le_add (mul_le_mul_of_nonneg_left _ ha) le_rfl
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg _ _ _)
  exact (sector_modes b.ortho b.spec (mode g i)).symm.trans_le (hk _)

def excitations (z : Site L) (m : Fock L N) (x : Site L) : Fin (N+1) :=
  if x = z then 0 else
    ⟨occ m x, Nat.lt_succ_of_le <| (Multiset.count_le_card x _).trans_eq m.property⟩

theorem excitations_inj (z : Site L) :
    Function.Injective (excitations (N := N) z) := by
  intro m n h
  have hh (x : Site L) (hx : x ≠ z) : occ m x = occ n x := by
    have h' := congrArg Fin.val (congrFun h x)
    simpa [excitations, hx] using h'
  refine Sym.ext (Multiset.ext.mpr fun x => ?_)
  by_cases hx : x = z
  · subst x
    have he : ∑ y ∈ univ.erase z, occ m y = ∑ y ∈ univ.erase z, occ n y :=
      sum_congr rfl fun y hy => hh y (mem_erase.mp hy).1
    have ha := occupation_sum m
    have hb := occupation_sum n
    rw [← sum_erase_add _ _ (mem_univ z), he] at ha
    rw [← sum_erase_add _ _ (mem_univ z)] at hb
    exact Nat.add_left_cancel (ha.trans hb.symm)
  exact hh x hx

def fugacity (e : Site L → ℝ) (a : ℝ) (z x : Site L) :=
  if x = z then (0:ℝ) else weight (e x) a

theorem excitation_weight (z : Site L) (e : Site L → ℝ) (hz : e z = 0)
    (a : ℝ) (m : Fock L N) :
    weight (sumEnergy N e m) a = ∏ x, fugacity e a z x ^ (excitations z m x).val := by
  rw [weight, sumEnergy, mul_sum, Real.exp_sum]
  refine prod_congr rfl fun x _ => ?_
  by_cases hx : x = z
  · subst x; simp [hz,excitations]
  simp only [fugacity, hx, ↓reduceIte, weight, excitations, ← Real.exp_nat_mul]
  exact congrArg _ (by ring)

theorem boson_product (N : ℕ) (z : Site L) (e : Site L → ℝ) (hz : e z = 0) (a : ℝ) :
    ∑ m, weight (sumEnergy N e m) a ≤
      ∏ x, ∑ k : Fin (N+1), fugacity e a z x ^ k.val := by
  let f := fun (X : Site L → Fin (N+1)) => ∏ x, fugacity e a z x ^ (X x).val
  rw [Fintype.prod_sum (κ := fun _ : Site L => Fin (N+1))]
  have hn (X : Site L → Fin (N+1)) : 0 ≤ f X :=
    prod_nonneg fun x _ => pow_nonneg (by unfold fugacity; split; exact le_rfl; exact (weight_pos _ _).le) _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image (excitations (N:=N) z)))
    (fun X _ _ => hn X))
  rw [sum_image (excitations_inj z).injOn]
  exact le_of_eq (sum_congr rfl fun m _ => excitation_weight z e hz a m)

def bose (x : ℝ) := 1 / (Real.exp x - 1)

theorem bose_zero : bose 0 = 0 := by simp [bose]

theorem boson_geom {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∑ k : Fin (n+1), Real.exp (-x) ^ k.val ≤ Real.exp (bose x) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => Real.exp (-x) ^ k)]
  apply le_trans _ (Real.add_one_le_exp _)
  have h := Real.one_lt_exp_iff.mpr hx
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)))
  rw [geom_sum_mul_neg]
  apply (sub_le_self 1 (pow_nonneg (Real.exp_pos _).le _)).trans
  rw [Real.exp_neg, bose]
  have hp : 0 < Real.exp x - 1 := sub_pos.mpr h
  exact le_of_eq (by field_simp; ring)

theorem boson_log (N : ℕ) {A : Orb L} (b : BoxModes univ A) {a : ℝ} (ha : 0 < a) :
    logPartition (sumEnergy N b.e) a ≤ ∑ x, bose (a * b.e x) := by
  rw [logPartition, ← Real.log_exp (∑ x, bose (a * b.e x)), Real.exp_sum]
  apply Real.log_le_log (weight_sum_pos _ _)
  apply (boson_product N b.z b.e b.constant a).trans
  refine Finset.prod_le_prod₀ (fun x _ => sum_nonneg fun k _ => pow_nonneg ?_ _) (fun x _ => ?_)
  · unfold fugacity
    split
    · exact le_rfl
    exact (weight_pos _ _).le
  by_cases hx : x = b.z
  · subst x
    simp [b.constant, bose_zero, fugacity, Fin.sum_univ_succ]
  have he := b.positive x (mem_erase.mpr ⟨hx, mem_univ _⟩)
  simpa [fugacity, hx, weight] using boson_geom (mul_pos ha he) N

end BH

end

/-!
## Embedded Neumann boxes and the edge count under translation
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def cube (L n : ℕ) := univ.filter fun x : Site L => ∀ j, (x j).val < n

theorem cube_mem (x : Site L) (n : ℕ) : x ∈ cube L n ↔ ∀ j, (x j).val < n := by
  simp [cube]

theorem cube_zero (L : ℕ) {n : ℕ} (hn : 0 < n) : (0 : Site L) ∈ cube L n := by
  simp [cube_mem,hn]

theorem cube_top (L : ℕ) : cube L (L+3) = univ := by
  exact eq_univ_of_forall fun x => (cube_mem _ _).mpr fun _ => ZMod.val_lt _

theorem cube_mono (L : ℕ) {a b : ℕ} (h : a ≤ b) : cube L a ⊆ cube L b := fun _ hx =>
  (cube_mem _ _).mpr fun j => ((cube_mem _ _).mp hx j).trans_le h

theorem cube_card {n : ℕ} (hn : n ≤ L+3) : (cube L n).card = n^3 := by
  let e : (Axis → Fin n) → Site L := fun x j => (x j).val
  have he (x : Axis → Fin n) (j : Axis) : ((e x) j).val = (x j).val := by
    rw [show e x j = ((x j).val : ZMod (L+3)) from rfl, ZMod.val_natCast_of_lt ((x j).isLt.trans_le hn)]
  have hi : Function.Injective e := by
    intro x y h
    exact funext fun j => Fin.ext (by rw [← he, ← he, h])
  have hq : cube L n = univ.image e := by
    ext x
    rw [cube_mem, mem_image]
    constructor
    · intro h
      exact ⟨fun j => ⟨(x j).val,h j⟩, mem_univ _, funext fun j => ZMod.natCast_zmod_val (x j)⟩
    rintro ⟨y,-,rfl⟩ j
    rw [he]
    exact (y j).isLt
  rw [hq, card_image_of_injective _ hi, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

def internalEdge (n : ℕ) (j : Axis) (x : Site L) : Prop :=
  x ∈ cube L n ∧ (x j).val + 1 < n

theorem step_forward {x : Site L} {n : ℕ} (hn : n ≤ L+3) {j : Axis} (h : internalEdge n j x) :
    x + step L j ∈ cube L n ∧ ((x + step L j) j).val = (x j).val + 1 := by
  have : Fact (1 < L + 3) := ⟨by omega⟩
  have he : ((x + step L j) j).val = (x j).val + 1 := by
    rw [Pi.add_apply, step, Pi.single_eq_same, ZMod.val_add_of_lt, ZMod.val_one]
    rw [ZMod.val_one]
    exact h.2.trans_le hn
  refine ⟨(cube_mem _ _).mpr fun k => ?_, he⟩
  by_cases hk : k = j
  · rw [hk, he]; exact h.2
  simpa [step,hk] using (cube_mem _ _).mp h.1 k

theorem step_back {x : Site L} {n : ℕ} {j : Axis} (h : x ∈ cube L n) (hx : 0 < (x j).val) :
    internalEdge n j (x - step L j) ∧ ((x - step L j) j).val + 1 = (x j).val := by
  have : Fact (1 < L + 3) := ⟨by omega⟩
  have he : ((x - step L j) j).val + 1 = (x j).val := by
    rw [Pi.sub_apply, step, Pi.single_eq_same, ZMod.val_sub, ZMod.val_one, Nat.sub_add_cancel hx]
    rwa [ZMod.val_one]
  refine ⟨⟨(cube_mem _ _).mpr fun k => ?_, he.trans_lt ((cube_mem _ _).mp h j)⟩,he⟩
  by_cases hk : k = j
  · subst k; exact Nat.lt_of_succ_lt (he.trans_lt ((cube_mem _ _).mp h j))
  simpa [step,hk] using (cube_mem _ _).mp h k

theorem back_iff (x : Site L) {n : ℕ} (hn : n ≤ L+3) (j : Axis) :
    internalEdge n j (x - step L j) ↔ x ∈ cube L n ∧ 0 < (x j).val := by
  constructor
  · intro h
    obtain ⟨hx,he⟩ := step_forward hn h
    rw [sub_add_cancel] at hx he
    exact ⟨hx, by rw [he]; omega⟩
  rintro ⟨h,hx⟩
  exact (step_back h hx).1

def axisLap (L n : ℕ) (j : Axis) : Orb L :=
  Matrix.of fun x y =>
    (if internalEdge n j x then ((1 : Orb L) x y - (1 : Orb L) (x + step L j) y) else 0) +
    (if internalEdge n j (x - step L j) then ((1 : Orb L) x y - (1 : Orb L) (x - step L j) y) else 0)

def boxLap (L n : ℕ) : Orb L := ∑ j, axisLap L n j

theorem axis_apply (n : ℕ) (j : Axis) (v : Site L → ℝ) (x : Site L) :
    (axisLap L n j *ᵥ v) x =
      (if internalEdge n j x then v x - v (x + step L j) else 0) +
      (if internalEdge n j (x - step L j) then v x - v (x - step L j) else 0) := by
  simp only [mulVec, dotProduct, axisLap, of_apply, Matrix.one_apply, add_mul,
    ite_mul, sub_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_irrel, sum_const_zero,
    sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte]

theorem axis_form (n : ℕ) (j : Axis) (u v : Site L → ℝ) :
    u ⬝ᵥ axisLap L n j *ᵥ v = ∑ x,
      if internalEdge n j x then (u (x + step L j) - u x) * (v (x + step L j) - v x) else 0 := by
  simp only [dotProduct, axis_apply, mul_add, mul_ite, mul_zero, sum_add_distrib]
  have h := Equiv.sum_comp (Equiv.addRight (step L j)) (fun x => if internalEdge n j (x - step L j)
    then u x * (v x - v (x - step L j)) else 0)
  simp only [Equiv.coe_addRight, add_sub_cancel_right] at h
  rw [← h, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split <;> ring

theorem axis_symm (n : ℕ) (j : Axis) (u v : Site L → ℝ) :
    u ⬝ᵥ axisLap L n j *ᵥ v = v ⬝ᵥ axisLap L n j *ᵥ u := by
  rw [axis_form, axis_form]
  exact sum_congr rfl fun _ _ => by rw [mul_comm]

def localGrad (n : ℕ) (j : Axis) (i : Fin N) (f : Field L N) :=
  ∑ X, if internalEdge n j (X i) then (f (X + delta i j) - f X)^2 else 0

theorem sum_update (i : Fin N) (f : Field L N) :
    volume L * (∑ X, f X) = ∑ X, ∑ x, f (Function.update X i x) := by
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun x _ => sum_saved i x f)
  rw [← mul_sum, sum_comm, sum_comm (f := fun x X => f (Function.update X i x))] at he
  simpa only [sum_ite_eq, mem_univ, ↓reduceIte] using he

theorem slot_form (i : Fin N) (A : Orb L) (f : Field L N) :
    volume L * (f ⬝ᵥ slot i A *ᵥ f) =
      ∑ X, (fun x => f (Function.update X i x)) ⬝ᵥ A *ᵥ (fun x => f (Function.update X i x)) := by
  rw [dotProduct, sum_update i]
  simp only [slot_apply, Function.update_self, Function.update_idem]
  rfl

theorem second_boxLap (n : ℕ) (f : Field L N) :
    secondForm (boxLap L n) f = ∑ j, ∑ i, localGrad n j i f := by
  rw [secondForm, sum_comm (s := (univ : Finset Axis))]
  refine sum_congr rfl fun i _ => ?_
  apply mul_left_cancel₀ (volume_pos L).ne'
  rw [slot_form, mul_sum, boxLap]
  simp only [sum_mulVec, dotProduct_sum, axis_form, localGrad, ← sq]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_update i]
  refine sum_congr rfl fun X _ => sum_congr rfl fun x _ => ?_
  have he := update_add (Function.update X i x) i (step L j)
  rw [Function.update_self, Function.update_idem] at he
  rw [Function.update_self, delta, ← he]

theorem second_box_le (n : ℕ) (f : Field L N) :
    secondForm (boxLap L n) f ≤ ∑ j, grad f j := by
  rw [second_boxLap]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => by
    split <;> first | exact le_rfl | exact sq_nonneg _

theorem localGrad_sum (n : ℕ) (j : Axis) (i : Fin N) (f : Field L N) :
    ∑ x, localGrad n j i (moved f x) ≤ (cube L n).card *
      ∑ Y, (f (Y + delta i j) - f Y)^2 := by
  have he (x : Site L) : localGrad n j i (moved f x) =
      ∑ Y, if internalEdge n j (Y i - x) then (f (Y + delta i j) - f Y)^2 else 0 := by
    rw [localGrad, ← sum_back _ (fun _ => x)]
    refine sum_congr rfl fun Y _ => ?_
    simp only [moved, Pi.sub_apply, sub_add_cancel]
    rw [add_right_comm (Y - fun _ => x) (delta i j), sub_add_cancel]
  simp_rw [he]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun Y _ => ?_
  have h (x : Site L) (a : ℝ) (ha : 0 ≤ a) :
      (if internalEdge n j (Y i - x) then a else 0) ≤
        (if Y i - x ∈ cube L n then a else 0) := by
    split
    · rename_i ht
      rw [ite_eq_left ht.1]
    split <;> first | exact ha | exact le_rfl
  apply (sum_le_sum (s := univ) fun x _ => h x _ (sq_nonneg _)).trans
  have hc (a : ℝ) : (∑ x, if Y i - x ∈ cube L n then a else 0) =
      ∑ x, if x ∈ cube L n then a else 0 :=
    Equiv.sum_comp (Equiv.subLeft (Y i)) (fun x => if x ∈ cube L n then a else 0)
  rw [hc, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

theorem boxKinetic_cube (N n : ℕ) : boxKinetic (boxLap L n) N (cube L n).card := by
  intro f
  simp_rw [second_boxLap]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm, grad, mul_sum]
  exact sum_le_sum fun i _ => localGrad_sum n j i f

end BH

end

/-!
## An orthonormal cosine basis for the Neumann restriction in three dimensions
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def theta (n k : ℕ) : ℝ := k * Real.pi / n

def wave (n k : ℕ) (r : ℝ) : ℝ := Real.cos ((r + 1/2) * theta n k)

def freq (n k : ℕ) : ℝ := 2 * (1 - Real.cos (theta n k))

theorem theta_bounds {k n : ℕ} (hk : k < n) : 0 ≤ theta n k ∧ theta n k < Real.pi := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  rw [theta]
  exact ⟨by positivity, (div_lt_iff₀ hn).mpr
    ((mul_lt_mul_of_pos_right (by exact_mod_cast hk : (k:ℝ) < n) Real.pi_pos).trans_eq
      (mul_comm _ _))⟩

theorem wave_pos {k n : ℕ} (hk : k < n) : 0 < wave n k 0 := by
  obtain ⟨h₁,h₂⟩ := theta_bounds hk
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

theorem freq_zero (n : ℕ) : freq n 0 = 0 := by simp [freq,theta]

theorem freq_nonneg (n k : ℕ) : 0 ≤ freq n k := by
  unfold freq
  linarith only [Real.cos_le_one (theta n k)]

theorem freq_inj {n k r : ℕ} (hk : k < n) (hr : r < n) (he : freq n k = freq n r) : k = r := by
  have hl := theta_bounds hk
  have hq := theta_bounds hr
  unfold freq at he
  have h := Real.strictAntiOn_cos.injOn (show theta n k ∈ Set.Icc (0:ℝ) Real.pi from
    ⟨hl.1,hl.2.le⟩) (show theta n r ∈ Set.Icc (0:ℝ) Real.pi from ⟨hq.1,hq.2.le⟩)
    (by linarith)
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_le k).trans_lt hk |>.ne'
  rw [theta, theta, div_left_inj₀ hn] at h
  exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero h

theorem freq_lower {n k : ℕ} (hk : k < n) :
    4 * (k:ℝ)^2 / (n:ℝ)^2 ≤ freq n k := by
  obtain ⟨hl,hu⟩ := theta_bounds hk
  have h := Real.mul_le_sin (x := theta n k / 2) (by positivity) (by linarith)
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have hp := Real.pi_pos
  have hi : 2 / Real.pi * (theta n k / 2) = (k:ℝ) / n := by unfold theta; field_simp
  rw [hi] at h
  have he := Real.cos_two_mul' (theta n k/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at he
  rw [freq, he, mul_div_assoc, ← div_pow]
  nlinarith only [Real.sin_sq_add_cos_sq (theta n k / 2),
    pow_le_pow_left₀ (by positivity) h 2]

theorem wave_reflect (k : ℕ) {n : ℕ} (hn : 0 < n) :
    wave n k n = wave n k ((n:ℝ)-1) := by
  have he : (n:ℝ) * theta n k = k * Real.pi := by
    unfold theta
    field_simp
  rw [wave, wave, show ((n:ℝ)+1/2)*theta n k =
    k * Real.pi + theta n k/2 by linarith only [he],
    show ((n:ℝ)-1+1/2)*theta n k = k * Real.pi - theta n k/2 by linarith only [he],
    Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi]
  ring

theorem wave_eq (k n : ℕ) (r : ℝ) :
    wave n k r - wave n k (r+1) + (wave n k r - wave n k (r-1)) = freq n k * wave n k r := by
  unfold wave freq
  rw [show (r+1+1/2)*theta n k = (r+1/2)*theta n k + theta n k by ring,
    show (r-1+1/2)*theta n k = (r+1/2)*theta n k - theta n k by ring,
    Real.cos_add, Real.cos_sub]
  ring

theorem wave_left (n k : ℕ) : wave n k 0 = wave n k (0-1) := by
  unfold wave
  rw [show ((0:ℝ)-1+1/2)*theta n k = -((0+1/2)*theta n k) by ring, Real.cos_neg]

def wave3 (n : ℕ) (p x : Site L) : ℝ :=
  ∏ j, wave n (p j).val (x j).val

def freq3 (n : ℕ) (p : Site L) : ℝ := ∑ j, freq n (p j).val

def sectionProd (n : ℕ) (p x : Site L) (j : Axis) : ℝ :=
  ∏ k ∈ univ.erase j, wave n (p k).val (x k).val

theorem wave3_at (n : ℕ) (p x : Site L) (j : Axis) :
    wave3 n p x = sectionProd n p x j * wave n (p j).val (x j).val :=
  (prod_erase_mul _ _ (mem_univ j)).symm

theorem wave3_add {n : ℕ} (hn : n ≤ L+3) (p x : Site L) (j : Axis) (h : internalEdge n j x) :
    wave3 n p (x + step L j) =
      sectionProd n p x j * wave n (p j).val ((x j).val + (1:ℝ)) := by
  rw [wave3_at _ _ _ j, (step_forward hn h).2, Nat.cast_add, Nat.cast_one]
  apply congrArg (· * _)
  exact prod_congr rfl fun k hk => by simp [step,(mem_erase.mp hk).1]

theorem wave3_sub {n : ℕ} (p x : Site L) (j : Axis) (h : x ∈ cube L n) (hj : 0 < (x j).val) :
    wave3 n p (x - step L j) =
      sectionProd n p x j * wave n (p j).val ((x j).val - (1:ℝ)) := by
  have he := (step_back h hj).2
  have he' : (((x-step L j) j).val : ℝ) = (x j).val - (1:ℝ) := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast he
  rw [wave3_at _ _ _ j, he']
  apply congrArg (· * _)
  exact prod_congr rfl fun k hk => by simp [step,(mem_erase.mp hk).1]

def stationary (n : ℕ) (p : Site L) : Site L → ℝ :=
  fun x => if x ∈ cube L n then wave3 n p x else 0

theorem axis_wave {n : ℕ} (hn : n ≤ L+3) (p : Site L) (j : Axis) :
    axisLap L n j *ᵥ stationary n p = freq n (p j).val • stationary n p := by
  funext x
  rw [axis_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ cube L n
  · have hame := (cube_mem _ _).mp hx j
    have h₁ : (if internalEdge n j x then stationary n p x - stationary n p (x + step L j)
        else 0) = sectionProd n p x j *
        (wave n (p j).val (x j).val - wave n (p j).val ((x j).val + (1:ℝ))) := by
      split
      · rename_i h
        simp only [stationary, hx, (step_forward hn h).1, ↓reduceIte, wave3_add hn _ _ _ h,
          wave3_at n p x j, mul_sub]
      rename_i h
      have he : (x j).val + 1 = n := by
        have h' : ¬ (x j).val + 1 < n := fun ht => h ⟨hx,ht⟩
        omega
      have he' : ((x j).val:ℝ) + 1 = n := by exact_mod_cast he
      rw [he', wave_reflect _ (by omega), show (n:ℝ)-1 = (x j).val by linarith,
        sub_self, mul_zero]
    have h₂ : (if internalEdge n j (x - step L j) then
        stationary n p x - stationary n p (x - step L j) else 0) =
        sectionProd n p x j *
        (wave n (p j).val (x j).val - wave n (p j).val ((x j).val - (1:ℝ))) := by
      split
      · rename_i hh
        have h := (back_iff _ hn _).mp hh
        simp only [stationary, hx, hh.1, ↓reduceIte, wave3_sub _ _ _ hx h.2,
          wave3_at n p x j, mul_sub]
      rename_i h
      have hv : ¬ 0 < (x j).val := fun h' => h (step_back hx h').1
      rw [show (x j).val = 0 by omega, Nat.cast_zero, ← wave_left, sub_self, mul_zero]
    rw [h₁, h₂, ← mul_add, wave_eq, stationary, ite_eq_left hx, wave3_at _ _ _ j]
    ring
  rw [ite_eq_right (show ¬internalEdge n j x from fun h => hx h.1),
    ite_eq_right (show ¬internalEdge n j (x-step L j) from fun h => hx ((back_iff x hn j).mp h).1)]
  simp [stationary,hx]

theorem stationary_nonzero {n : ℕ} (p : Site L) (hp : p ∈ cube L n) :
    0 < stationary n p 0 := by
  have hn : 0 < n := (Nat.zero_le _).trans_lt ((cube_mem _ _).mp hp 0)
  rw [stationary, ite_eq_left (cube_zero L hn), wave3]
  exact prod_pos fun j _ => by simpa using wave_pos ((cube_mem _ _).mp hp j)

theorem stationary_orth {n : ℕ} (hn : n ≤ L+3) {p q : Site L} (hp : p ∈ cube L n)
    (hq : q ∈ cube L n) (h : p ≠ q) : stationary n p ⬝ᵥ stationary n q = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have he : freq n (p j).val ≠ freq n (q j).val := fun hh => hj (ZMod.val_injective _ <|
    freq_inj ((cube_mem _ _).mp hp j) ((cube_mem _ _).mp hq j) hh)
  have ht := axis_symm n j (stationary n p) (stationary n q)
  rw [axis_wave hn, axis_wave hn, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (stationary n q)] at ht
  exact (mul_eq_mul_right_iff.mp ht).resolve_left he.symm

def cosine (n : ℕ) (p : Site L) : Site L → ℝ :=
  if p ∈ cube L n then (Real.sqrt (stationary n p ⬝ᵥ stationary n p))⁻¹ • stationary n p
  else Pi.single p 1

def spectrumBox (n : ℕ) (p : Site L) : ℝ := if p ∈ cube L n then freq3 n p else 0

def cosineMatrix (L n : ℕ) : Orb L := Matrix.of fun x p => cosine n p x

theorem cos_support (L n : ℕ) : respects (cube L n) (cosineMatrix L n) := by
  intro x y h
  by_cases hy : y ∈ cube L n
  · have hx : x ∈ cube L n := by
      by_contra h'
      exact h (by simp [cosineMatrix, cosine, hy, stationary, h'])
    simp [hx,hy]
  have hx : x = y := by
    by_contra h'
    exact h (by simp [cosineMatrix, cosine, hy, h'])
  rw [hx]

theorem cos_ortho {n : ℕ} (hn : n ≤ L+3) (p q : Site L) :
    cosine n p ⬝ᵥ cosine n q = if p = q then 1 else 0 := by
  by_cases hp : p ∈ cube L n
  · by_cases hq : q ∈ cube L n
    · rw [cosine, cosine, ite_eq_left hp, ite_eq_left hq, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, smul_eq_mul]
      by_cases e : p = q
      · subst q
        have h : 0 < stationary n p ⬝ᵥ stationary n p :=
          (norm_sq_nonneg _).lt_of_ne fun h' =>
            (stationary_nonzero p hp).ne' (congrFun (dotProduct_self_eq_zero.mp h'.symm) 0)
        rw [ite_eq_left rfl, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
      rw [ite_eq_right e, stationary_orth hn hp hq e, mul_zero, mul_zero]
    have ne : p ≠ q := fun h => hq (h ▸ hp)
    simp [cosine, hp, hq, ne, dotProduct_single, stationary]
  by_cases hq : q ∈ cube L n
  · have ne : p ≠ q := fun h => hp (h.symm ▸ hq)
    simp [cosine, hp, hq, ne, single_dotProduct, stationary]
  simp [cosine, hp, hq, dotProduct_single, Pi.single_apply, eq_comm]

theorem cos_eigen {n : ℕ} (hn : n ≤ L+3) (p : Site L) :
    boxLap L n *ᵥ cosine n p = spectrumBox n p • cosine n p := by
  by_cases hp : p ∈ cube L n
  · simp only [cosine, hp, ↓reduceIte, spectrumBox, freq3, boxLap, sum_mulVec, mulVec_smul,
      axis_wave hn, sum_smul, smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [cosine, spectrumBox, ite_eq_right hp, ite_eq_right hp, zero_smul, boxLap, sum_mulVec]
  refine sum_eq_zero fun j _ => ?_
  funext x
  rw [axis_apply]
  have h₁ : (if internalEdge n j x then
      (Pi.single p 1 : Site L → ℝ) x - (Pi.single p 1 : Site L → ℝ) (x + step L j) else 0) = 0 := by
    split
    · rename_i h
      have h' := (step_forward hn h).1
      simp [show x ≠ p from fun e => hp (e ▸ h.1), show x+step L j ≠ p from fun e => hp (e ▸ h')]
    rfl
  rw [h₁, zero_add, Pi.zero_apply]
  split
  · rename_i h
    have h' := ((back_iff x hn j).mp h).1
    simp [show x ≠ p from fun e => hp (e ▸ h'), show x-step L j ≠ p from fun e => hp (e ▸ h.1)]
  rfl

theorem cosine_orthogonal {n : ℕ} (hn : n ≤ L+3) :
    (cosineMatrix L n)ᵀ * cosineMatrix L n = 1 := by
  ext p q
  rw [Matrix.one_apply]
  exact cos_ortho hn p q

theorem box_diagonal {n : ℕ} (hn : n ≤ L+3) :
    (cosineMatrix L n)ᵀ * boxLap L n * cosineMatrix L n = diagonal (spectrumBox n) := by
  have he : boxLap L n * cosineMatrix L n = cosineMatrix L n * diagonal (spectrumBox n) := by
    ext x p
    rw [mul_diagonal, mul_comm]
    exact congrFun (cos_eigen hn p) x
  rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, cosine_orthogonal hn, one_mul]

theorem freq3_lower {n : ℕ} {p : Site L} (hp : p ∈ cube L n) (j : Axis) :
    4 * ((p j).val:ℝ)^2 / (n:ℝ)^2 ≤ spectrumBox n p := by
  rw [spectrumBox, ite_eq_left hp, freq3]
  exact (freq_lower ((cube_mem _ _).mp hp j)).trans
    (single_le_sum (f := fun j => freq n (p j).val) (fun _ _ => freq_nonneg _ _) (mem_univ _))

theorem gap_box {n : ℕ} {p : Site L} (hp : p ∈ (cube L n).erase 0) :
    4 / (n:ℝ)^2 ≤ spectrumBox n p := by
  obtain ⟨hj,h⟩ := mem_erase.mp hp
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hj
  have hk : (1:ℝ) ≤ (p j).val := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero _).mpr hj)
  apply le_trans _ (freq3_lower h j)
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem box_zero (L n : ℕ) : spectrumBox n (0 : Site L) = 0 := by
  simp [spectrumBox, freq3, freq_zero]

def neumann (L n : ℕ) (hn : 0 < n) (hl : n ≤ L+3) :
    BoxModes (cube L n) (boxLap L n) where
  R := cosineMatrix L n
  z := 0
  e := spectrumBox n
  mem := cube_zero L hn
  ortho := cosine_orthogonal hl
  support := cos_support L n
  spec := box_diagonal hl
  constant := box_zero _ _
  off := fun _ h => ite_eq_right h
  positive := fun _ h => lt_of_lt_of_le (by positivity) (gap_box h)

def fullModes (L : ℕ) : BoxModes (univ : Finset (Site L)) (boxLap L (L+3)) where
  R := cosineMatrix L (L+3)
  z := 0
  e := spectrumBox (L+3)
  mem := mem_univ _
  ortho := cosine_orthogonal le_rfl
  support := by simpa only [cube_top] using cos_support L (L+3)
  spec := box_diagonal le_rfl
  constant := box_zero _ _
  off := fun x h => (h (mem_univ x)).elim
  positive := by
    intro x h
    rw [← cube_top L] at h
    exact lt_of_lt_of_le (by positivity) (gap_box h)

end BH

end

/-!
## Shell sums without asymptotics for the Neumann spectrum and Bose factors
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def shell (L k : ℕ) : Finset (Site L) := cube L (k+1) \ cube L k

theorem shell_sum {n : ℕ} (f : Site L → ℝ) :
    ∑ x ∈ cube L n, f x = ∑ k ∈ range n, ∑ x ∈ shell L k, f x := by
  have h (k : ℕ) : ∑ x ∈ shell L k, f x =
      (∑ x ∈ cube L (k+1), f x) - ∑ x ∈ cube L k, f x :=
    eq_sub_of_add_eq (sum_sdiff (cube_mono L (Nat.le_succ k)))
  have h₀ : cube L 0 = ∅ := by ext; simp [cube_mem]
  simp_rw [h, sum_range_sub (fun k => ∑ x ∈ cube L k, f x), h₀, sum_empty, sub_zero]

theorem shell_zero {x : Site L} (h : x ∈ shell L 0) : x = 0 := by
  funext j
  apply ZMod.val_injective
  rw [Pi.zero_apply, ZMod.val_zero]
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((cube_mem _ _).mp (mem_sdiff.mp h).1 j))

theorem shell_size {k : ℕ} (hk : 0 < k) (hl : k < L+3) :
    ((shell L k).card : ℝ) ≤ 7 * (k:ℝ)^2 := by
  rw [shell, card_sdiff_of_subset (cube_mono L (Nat.le_succ k)), cube_card hl, cube_card hl.le,
    Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ k) _), Nat.cast_pow, Nat.cast_pow, Nat.cast_succ]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem shell_gap {n k : ℕ} (hk : k < n) {x : Site L} (h : x ∈ shell L k) :
    4 * (k:ℝ)^2 / (n:ℝ)^2 ≤ spectrumBox n x := by
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp h
  rw [cube_mem] at hx'
  push Not at hx'
  obtain ⟨j,hj⟩ := hx'
  have hh : (x j).val = k := le_antisymm (Nat.le_of_lt_succ ((cube_mem _ _).mp hx j)) hj
  simpa only [hh] using freq3_lower (cube_mono L hk hx) j

theorem shell_bound {n : ℕ} (hl : n ≤ L+3) (f : Site L → ℝ) (h₀ : f 0 = 0)
    (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k)
    (h : ∀ k, 0 < k → k < n → ∀ x ∈ shell L k, f x ≤ g k) :
    ∑ x ∈ cube L n, f x ≤ ∑ k ∈ range n, 7 * (k:ℝ)^2 * g k := by
  rw [shell_sum]
  refine sum_le_sum fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | h'
  · rw [sum_eq_zero (fun x hx => (congrArg f (shell_zero hx)).trans h₀)]
    simp
  have h₁ := mem_range.mp hk
  apply (sum_le_card_nsmul _ _ _ (h k h' h₁)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (shell_size h' (h₁.trans_le hl)) (hg k)

theorem invTrace_cube (L n : ℕ) (hn : 0 < n) (hl : n ≤ L+3) :
    invTrace (neumann L n hn hl) ≤ 7/4 * (n:ℝ)^3 := by
  change ∑ x ∈ (cube L n).erase 0, 1/spectrumBox n x ≤ _
  have he := sum_erase_add (cube L n) (fun x => 1/spectrumBox n x) (cube_zero L hn)
  rw [box_zero, div_zero, add_zero] at he
  rw [he]
  apply (shell_bound hl _ (by rw [box_zero,div_zero])
    (fun k => 1 / (4 * (k:ℝ)^2 / (n:ℝ)^2)) (fun _ => by positivity)
    (fun _ hk hk' _ h => one_div_le_one_div_of_le (by positivity) (shell_gap hk' h))).trans
  have h (k : ℕ) : 7 * (k:ℝ)^2 * (1 / (4 * (k:ℝ)^2 / (n:ℝ)^2)) ≤ 7/4 * (n:ℝ)^2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    exact le_of_eq (by field_simp)
  apply (sum_le_sum (s := range n) (fun k _ => h k)).trans
  rw [sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem bose_le {r k x : ℝ} (hr : 0 < r) (hk : 0 < k) (h : 4*k^2/r^2 ≤ x) :
    bose x ≤ r^4/(2*k^2*(k+r)^2) := by
  have h₁ : 0 < 4*k^2/r^2 := by positivity
  have h₂ : 2*k^2*(k+r)^2/r^4 ≤ Real.exp x - 1 := by
    have hy := (Real.quadratic_le_exp_of_nonneg h₁.le).trans (Real.exp_le_exp.mpr h)
    apply le_trans (b := 4*k^2/r^2 + (4*k^2/r^2)^2/2) _ (by linarith)
    field_simp
    nlinarith [sq_nonneg (k-r)]
  apply (one_div_le_one_div_of_le (by positivity) h₂).trans
  exact le_of_eq (by field_simp)

theorem inverse_squares {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∑ k ∈ range n, 1/((k:ℝ)+1+r)^2 ≤ 1/r := by
  have hh (k : ℕ) : 1/((k:ℝ)+1+r)^2 ≤ 1/((k:ℝ)+r) - 1/((↑(k+1):ℝ)+r) := by
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    linarith
  apply (sum_le_sum (s := range n) (fun k _ => hh k)).trans
  rw [sum_range_sub' (fun k : ℕ => 1/((k:ℝ)+r)), Nat.cast_zero, zero_add]
  exact sub_le_self _ (by positivity)

theorem bose_shell_sum {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∑ k ∈ range n, 7 * (k:ℝ)^2 * (r^4 / (2*(k:ℝ)^2*(k+r)^2)) ≤ 7/2 * r^3 := by
  cases n with
  | zero => simp; positivity
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, add_zero]
    have h := mul_le_mul_of_nonneg_left (inverse_squares hr n) (show (0:ℝ) ≤ 7/2*r^4 by positivity)
    rw [mul_sum, show 7/2*r^4 * (1/r) = 7/2*r^3 by field_simp] at h
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.cast_succ]
    field_simp

theorem bose_shell {n : ℕ} (hn : 0 < n) (hl : n ≤ L+3) {a w : ℝ} (hw : 0 < w)
    (ha : w^2 ≤ a) :
    ∑ x ∈ cube L n, bose (a * spectrumBox n x) ≤ 7/2 * ((n:ℝ)/w)^3 := by
  let r := (n:ℝ)/w
  have hr : 0 < r := by unfold r; positivity
  apply le_trans _ (bose_shell_sum hr n)
  refine shell_bound hl _ (by simp [box_zero,bose_zero]) _ (fun k => by positivity) ?_
  intro k hk hk' x hx
  apply bose_le hr (by positivity)
  have he := shell_gap hk' hx
  apply le_trans _ (mul_le_mul ha he (by positivity) ((sq_nonneg w).trans ha))
  unfold r
  exact le_of_eq (by field_simp)

theorem bose_volume (L : ℕ) {a w : ℝ} (hw : 0 < w) (ha : w^2 ≤ a) :
    ∑ x, bose (a * (fullModes L).e x) ≤ 7/2 * volume L / w^3 := by
  have h := bose_shell (L := L) (by omega : 0 < L+3) le_rfl hw ha
  rw [cube_top, Nat.cast_add, Nat.cast_ofNat, div_pow, ← volume_eq, ← mul_div_assoc] at h
  exact h

theorem entropy_box (L N : ℕ) (g T : ℝ) {a w : ℝ} (hw : 0 < w) (ha : w^2 ≤ a) :
    entropy (prob (energies L N g) T) ≤ a * kinetic L N g T + 7/2 * volume L / w^3 := by
  have hp := (pow_pos hw 2).trans_le ha
  apply (entropy_energy (fullModes L) (second_box_le _) g T hp.le).trans
  exact add_le_add le_rfl ((boson_log N _ hp).trans (bose_volume L hw ha))

end BH

end

/-!
## Uniform mean-field error at and below the interaction temperature
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

/-- The length h is fixed by gρ h² = 1. -/
structure Scale (L N : ℕ) (g h : ℝ) : Prop where
  number : 0 < N
  coupling : 0 < g
  small : g ≤ 1/2^26
  density : rho L N ≤ 2
  size : 5000 ≤ h
  identity : g * rho L N * h^2 = 1

theorem scale_exists {g : ℝ} (hN : 0 < N) (hg : 0 < g) (hg' : g ≤ 1/2^26)
    (hρ : rho L N ≤ 2) : ∃ h, Scale L N g h := by
  have hp := mul_pos hg (rho_pos L hN)
  let h := Real.sqrt (g * rho L N)⁻¹
  have hs : h^2 = (g * rho L N)⁻¹ := Real.sq_sqrt (inv_pos.mpr hp).le
  refine ⟨h,hN,hg,hg',hρ,?_,?_⟩
  · have h₁ := mul_le_mul hg' hρ (rho_pos L hN).le (by positivity)
    have h₂ : (5000:ℝ)^2 ≤ h^2 := by
      rw [hs, ← one_div, le_div_iff₀ hp]
      linarith only [h₁]
    nlinarith only [h₂, show 0 ≤ h from Real.sqrt_nonneg _]
  rw [hs,mul_inv_cancel₀ hp.ne']

variable {g h : ℝ}

theorem Scale.pos (s : Scale L N g h) : 0 < h := lt_of_lt_of_le (by norm_num) s.size

theorem Scale.ρ (s : Scale L N g h) : 0 < rho L N := rho_pos _ s.number

theorem Scale.square (s : Scale L N g h) : h^2 = (g * rho L N)⁻¹ := by
  have h₁ := mul_pos s.coupling s.ρ
  apply mul_left_cancel₀ h₁.ne'
  rw [s.identity, mul_inv_cancel₀ h₁.ne']

theorem Scale.higher (s : Scale L N g h) : rho L N * h^3 * g = h := by
  linear_combination h * s.identity

theorem Scale.volume_eq (s : Scale L N g h) : volume L = g * h^2 * N := by
  have hv := volume_pos L
  have he := s.identity
  rw [rho] at he
  field_simp at he
  linarith only [he]

theorem Scale.side (s : Scale L N g h) :
    ∃ n : ℕ, 0 < n ∧ n ≤ L+3 ∧ (n:ℝ) ≤ h/2 ∧ (n = L+3 ∨ h/3 ≤ (n:ℝ)) := by
  let n := ⌊h/2⌋₊
  have ht : (n:ℝ) ≤ h/2 := Nat.floor_le (by have := s.pos; positivity)
  have hk : h/2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  rcases le_total (L+3) n with hl | hl
  · exact ⟨L+3,by omega, le_rfl,(Nat.cast_le.mpr hl).trans ht,Or.inl rfl⟩
  have hn : 0 < (n:ℝ) := by linarith [s.size]
  exact ⟨n, Nat.cast_pos.mp hn, hl, ht, Or.inr (by linarith [s.size])⟩

def errorScale (L N : ℕ) (g : ℝ) : ℝ := g * (g * rho L N) * N

theorem Scale.error_pos (s : Scale L N g h) : 0 < errorScale L N g := by
  unfold errorScale
  exact mul_pos (mul_pos s.coupling (mul_pos s.coupling s.ρ)) (Nat.cast_pos.mpr s.number)

theorem Scale.rescaled (s : Scale L N g h) : h^2 * errorScale L N g = g * N := by
  unfold errorScale
  linear_combination g * N * s.identity

theorem trial_rho (L N : ℕ) (g : ℝ) :
    trial L N g = g * rho L N * N / 2 - g * N / (2*volume L) := by
  have hv := volume_pos L
  rw [trial, rho]
  field_simp

theorem Scale.volume_loss (s : Scale L N g h) {n : ℕ} (hn : 0 < n) (hl : n ≤ L+3)
    (ha : n = L+3 ∨ h/3 ≤ (n:ℝ)) :
    g * N / (2*(cube L n).card) - g * N / (2 * volume L) ≤ errorScale L N g / 100 := by
  rw [cube_card hl, Nat.cast_pow]
  rcases ha with rfl | ha
  · rw [BH.volume_eq, Nat.cast_add, Nat.cast_ofNat, sub_self]
    exact div_nonneg s.error_pos.le (by norm_num)
  have hh := s.pos
  have hv := volume_pos L
  have hg := s.coupling
  apply (sub_le_self _ (by positivity)).trans
  apply (div_le_div_of_nonneg_left (show (0:ℝ) ≤ g*N by positivity)
    (show (0:ℝ) < 2*(h/3)^3 by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 3) (by norm_num))).trans
  rw [div_le_div_iff₀ (by positivity) (by norm_num), ← s.rescaled]
  linarith only [mul_nonneg (sub_nonneg.mpr s.size) (mul_nonneg (sq_nonneg h) s.error_pos.le),
    mul_nonneg (sq_nonneg h) s.error_pos.le]

theorem Scale.energy_lower (s : Scale L N g h) (T : ℝ) :
    trial L N g - 9/10 * errorScale L N g + kinetic L N g T / 4 ≤
      avg g T (H L N g) + 6*N := by
  obtain ⟨n,hn,hl,hw,ha⟩ := s.side
  let b := neumann L n hn hl
  have hgap (x) (hx : x ∈ (cube L n).erase b.z) : 16 * g * rho L N ≤ b.e x := by
    apply le_trans _ (gap_box (show x ∈ (cube L n).erase 0 from hx))
    rw [le_div_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2)
      (mul_pos s.coupling s.ρ).le
    linarith only [h₁,s.identity]
  have htrace : g / (cube L n).card * invTrace b ≤ 7/4 * g := by
    rw [cube_card hl, Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_left (invTrace_cube L n hn hl)
      (div_nonneg s.coupling.le (by positivity))).trans
    exact le_of_eq (by field_simp)
  have he := averaged_thermal b s.coupling s.number hgap
    (htrace.trans (by linarith [s.small])) (boxKinetic_cube _ _) T
  have h₁ := mul_le_mul_of_nonneg_right htrace
    (show 0 ≤ g * rho L N * N from mul_nonneg (mul_pos s.coupling s.ρ).le (Nat.cast_nonneg N))
  rw [trial_rho]
  have h₂ := s.volume_loss hn hl ha
  have h₃ := s.error_pos
  unfold errorScale at *
  linarith only [h₁, h₂, h₃, he]

theorem Scale.entropy (s : Scale L N g h) {β : ℝ} (hβ : h^2 ≤ β) :
    BH.entropy (prob (energies L N g) β⁻¹) ≤ β * kinetic L N g β⁻¹ / 8 + g * N / 40 := by
  have hh := s.pos
  have hg := s.coupling
  have he := entropy_box L N g β⁻¹ (a := β/8) (w := h/3)
    (by positivity) (by nlinarith [sq_nonneg h])
  apply he.trans
  rw [s.volume_eq, show β/8 * kinetic L N g β⁻¹ = β * kinetic L N g β⁻¹ / 8 by ring]
  apply add_le_add le_rfl
  have hn : (0:ℝ) < N := by exact_mod_cast s.number
  field_simp
  linarith only [s.size]

theorem entropy_thermal (L N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) :
    entropy (prob (energies L N g) β⁻¹) =
      β * avg g β⁻¹ (H L N g) + Real.log (Z L N g β) := by
  have hz : Z L N g β = ∑ k, factor (energies L N g) β⁻¹ k := by
    rw [Z_sum]
    simp only [factor, ite_eq_right (inv_pos.mpr hβ).ne', weight_factor _ hβ]
  rw [hz, avg_energy, gibbs_entropy _ (inv_pos.mpr hβ), ← mul_assoc, mul_inv_cancel₀ hβ.ne',
    one_mul, sub_add_cancel]

theorem logZ_trial (L N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) :
    β * (6*N - trial L N g) ≤ Real.log (Z L N g β) := by
  obtain ⟨i,hi,-⟩ := unique_ground L N g
  rw [Z_sum]
  have h := Real.log_le_log (weight_pos _ _)
    (single_le_sum (s := univ) (f := fun k => weight (energies L N g k) β)
      (fun _ _ => (weight_pos _ _).le) (mem_univ i))
  rw [weight, Real.log_exp] at h
  linarith only [h,mul_le_mul_of_nonneg_left (variational hi) hβ.le]

theorem Scale.scaled_entropy (s : Scale L N g h) {β : ℝ} (hβ : h^2 ≤ β) :
    β * avg g β⁻¹ (H L N g) + Real.log (Z L N g β) ≤
      β * (kinetic L N g β⁻¹ / 8 + errorScale L N g / 40) := by
  have hpos := (pow_pos s.pos 2).trans_le hβ
  rw [← entropy_thermal L N g hpos]
  apply (s.entropy hβ).trans
  rw [← s.rescaled]
  linarith only [mul_le_mul_of_nonneg_right hβ s.error_pos.le]

theorem Scale.kinetic_thermal (s : Scale L N g h) {β : ℝ} (hβ : h^2 ≤ β) :
    kinetic L N g β⁻¹ ≤ 8 * errorScale L N g ∧
    avg g β⁻¹ (H L N g) + 6*N ≤ trial L N g + 2 * errorScale L N g := by
  have hp := (pow_pos s.pos 2).trans_le hβ
  have hu : avg g β⁻¹ (H L N g) + 6*N ≤ trial L N g +
      kinetic L N g β⁻¹ / 8 + errorScale L N g / 40 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [s.scaled_entropy hβ, logZ_trial L N g hp]
  constructor <;> linarith only [s.energy_lower β⁻¹, hu, s.error_pos]

theorem Scale.logZ_upper (s : Scale L N g h) {β : ℝ} (hβ : h^2 ≤ β) :
    Real.log (Z L N g β) ≤ β * (6*N - trial L N g + errorScale L N g) := by
  have hp := (pow_pos s.pos 2).trans_le hβ
  have hk : 0 ≤ kinetic L N g β⁻¹ := sum_nonneg fun _ _ => sub_nonneg.mpr (dia_le _ _ _ _ _)
  linarith only [s.scaled_entropy hβ, mul_le_mul_of_nonneg_left (s.energy_lower β⁻¹) hp.le,
    mul_nonneg hp.le hk, mul_pos hp s.error_pos]

end BH

end

/-!
## Control of the interior time window by the canonical free energy
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def labelledDiag (g a : ℝ) (Y : Labels L N) : ℝ :=
  ∑ X, column g (a/2) X Y ^ 2

theorem labelledDiag_pos (g : ℝ) {a : ℝ} (ha : 0 < a) (Y : Labels L N) :
    0 < labelledDiag g a Y :=
  sum_pos (fun X _ => pow_pos (column_pos g (half_pos ha) X Y) _) univ_nonempty

theorem labelledDiag_trace (L N : ℕ) (g a : ℝ) :
    ∑ Y : Labels L N, labelledDiag g a Y = Z L N g a := by
  rw [← columns_sum L N g a (a/2), sub_half]
  simp only [labelledDiag, sq]
  rw [sum_comm]

theorem column_schwarz (g a : ℝ) (Y : Labels L N) (X : Fock L N) :
    column g a X Y ^ 2 ≤ labelledDiag g a Y * heat L N g a X X := by
  have h₁ : heatK L N g a = heatK L N g (a/2) * heat L N g (a/2) := by
    rw [heatK, heatK, liftOp, liftOp, Matrix.mul_assoc, ← heat_add, add_halves]
  have h₂ : heat L N g a = (heat L N g (a/2))ᵀ * heat L N g (a/2) := by
    rw [heat_symm, ← heat_add, add_halves]
  change (heatK L N g a Y X)^2 ≤ _ * _
  rw [h₁, h₂, Matrix.mul_apply, Matrix.mul_apply]
  simp only [transpose_apply, ← sq]
  exact sum_mul_sq_le_sq_mul_sq univ (fun i => heatK L N g (a/2) Y i)
    (fun i => heat L N g (a/2) i X)

theorem balance_upper {u v d Z Z' : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hz : 0 < Z) (hz' : 0 < Z') (hh : v^2 ≤ d) :
    balance u v ≤ u * v * (2 * Real.log Z' - Real.log Z) +
        (Z / Z'^2 * d - u * v) := by
  have hd := (pow_pos hv 2).trans_le hh
  have hc := Real.log_le_log (pow_pos hv 2) hh
  rw [Real.log_pow, Nat.cast_ofNat] at hc
  have h := log_comparison (mul_pos hu hv).le (show 0 < Z/Z'^2*d by positivity)
  rw [Real.log_mul (by positivity) hd.ne', Real.log_div hz.ne' (by positivity),
    Real.log_pow, Nat.cast_ofNat, Real.log_mul hu.ne' hv.ne'] at h
  unfold balance
  linarith only [h, mul_le_mul_of_nonneg_left hc (mul_pos hu hv).le]

theorem defect_bound (L N : ℕ) (g : ℝ) {β a : ℝ} (ha : 0 < a) (ha' : a < β) :
    defect L N g β a ≤ 2 * Z L N g β *
      (Real.log (Z L N g a) + a * avg g β⁻¹ (H L N g)) := by
  have hβ := ha.trans ha'
  have hz := Z_strict L N g β
  have hz' := Z_strict L N g a
  have hh := sum_le_sum (s := univ) fun (X : Fock L N) _ => sum_le_sum (s := univ) fun Y _ =>
    balance_upper (column_pos g (sub_pos.mpr ha') X Y) (column_pos g ha X Y) hz hz'
      (column_schwarz g a Y X)
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, columns_sum, labelledDiag_trace]
    at hh
  have he : (∑ X : Fock L N, Z L N g β / Z L N g a ^ 2 *
      (Z L N g a * heat L N g a X X)) = Z L N g β := by
    rw [← mul_sum, ← mul_sum]
    change _ / _ * (_ * Z L N g a) = _
    field_simp
  simp only [← mul_sum] at he
  rw [he, sub_self, add_zero] at hh
  rw [defect, heat_avg g hβ]
  linarith only [hh, mul_nonneg hz.le (thermal_entropy_nonneg L N g hβ)]

variable {g h : ℝ}

theorem Scale.defect (s : Scale L N g h) {β : ℝ} (hβ : h^2 < β) :
    BH.defect L N g β (h^2) ≤ 6 * Z L N g β * g * N := by
  have hp := pow_pos s.pos 2
  apply (defect_bound L N g hp hβ).trans
  have hu := (s.kinetic_thermal hβ.le).2
  have hh : Real.log (Z L N g (h^2)) + h^2 * avg g β⁻¹ (H L N g) ≤ 3 * g * N := by
    linarith only [s.logZ_upper le_rfl, s.rescaled, mul_le_mul_of_nonneg_left hu hp.le]
  linarith only [mul_le_mul_of_nonneg_left hh (Z_strict L N g β).le]

theorem interior_estimate {r a β b c d : ℝ} (hr : 0 < r) (hra : r ≤ a) (ha : a ≤ β-a)
    (F D A : ℝ → ℝ) (he : 0 ≤ F (β-r) - F r) (hD : D (β-a) = -D a)
    (hf : ∀ s ∈ Set.Ioo (0:ℝ) β, ∃ w, HasDerivAt F w s ∧ w ≤ d - A s ∧ 0 ≤ A s)
    (hi : ∀ s ∈ Set.Icc a (β-a), ∃ w, HasDerivAt D w s ∧ b*w + 2*c ≤ A s) :
    2*c*(β-2*a) ≤ d*(β-2*r) + 2*b*D a := by
  have hlow {x y : ℝ} (hx : 0 < x) (hy : y < β) (hxy : x ≤ y) :
      F y - F x ≤ d*(y-x) := by
    apply slope_bound hxy
    intro s hs
    obtain ⟨w,hw,h',h''⟩ := hf s ⟨hx.trans_le hs.1,hs.2.trans_lt hy⟩
    exact ⟨w,hw,by linarith only [h',h'']⟩
  have h₁ := hlow hr (show a < β by linarith) hra
  have h₂ := hlow (x := β-a) (y := β-r) (by linarith) (by linarith) (by linarith)
  have h₃ : (F (β-a) + b*D (β-a)) - (F a + b*D a) ≤ (d-2*c)*(β-a-a) := by
    apply slope_bound ha (f := fun s => F s + b * D s)
    intro s hs
    obtain ⟨w,hw,h',-⟩ := hf s ⟨by linarith [hs.1],by linarith [hs.2]⟩
    obtain ⟨v,hv,h''⟩ := hi s hs
    exact ⟨_,hw.add (hv.const_mul b),by linarith only [h',h'']⟩
  rw [hD] at h₃
  linarith only [he,h₁,h₂,h₃]

theorem interior_transfer (L N : ℕ) (g β : ℝ) (j : Axis) {a b c : ℝ}
    (ha : 0 < a) (ha' : a ≤ β-a) (hb : 0 ≤ b)
    (h : ∀ s ∈ Set.Icc a (β-a), ∀ m : Fock L N → Field L N,
      c ≤ 2 * ∑ X, conductance j (psi g β s X) (m X) + b * extra L N g β s) :
    c * (β - 2*a) ≤ Z L N g β * stat L N g β⁻¹ j * β + b * defect L N g β a := by
  have hβ : 0 < β := by linarith
  have hi (s : ℝ) (hs : s ∈ Set.Icc a (β-a)) : s ∈ Set.Ioo (0:ℝ) β :=
    ⟨ha.trans_le hs.1,by linarith [hs.2]⟩
  have hl (r s) (hs : s ∈ Set.Icc a (β-a)) :
      c ≤ totalAction L N g β j r s + b * extra L N g β s := by
    apply (h s hs (fun X Y => impulse g j r s X Y / column g s X Y)).trans
    rw [mul_sum]
    exact add_le_add (sum_le_sum fun X _ => action_ge _ _ _ _
      (fun Y => (column_pos g (sub_pos.mpr (hi s hs).2) X Y).le)
      (fun Y => (column_pos g (hi s hs).1 X Y).le)) le_rfl
  suffices h₀ : (2*c*(β-2*a) - 2*b*defect L N g β a) / β ≤ 2 * Z L N g β * stat L N g β⁻¹ j by
    linarith only [(div_le_iff₀ hβ).mp h₀]
  apply le_of_forall_gt_imp_ge_of_dense
  intro d hd
  rw [div_le_iff₀ hβ, sub_le_iff_le_add]
  have hc : Continuous (fun r => d*(β-2*r) + 2*b*defect L N g β a) := by fun_prop
  have ht := hc.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ))
  unfold ContinuousWithinAt at ht
  simp only [mul_zero, sub_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [production_tube L N g hβ j hd, self_mem_nhdsWithin,
    (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds] with r hp hr hr'
  let A := fun s => totalAction L N g β j r s + totalAction L N g β j r (β-s)
  refine interior_estimate hr hr'.le ha' (difference L N g β j r) _ A
    (difference_end L N g β j ⟨hr.le,by linarith⟩) (defect_symm L N g β a) ?_ ?_
  · intro s hs
    refine ⟨_,difference_deriv L N g β j r hs,?_,?_⟩
    · unfold A
      linarith only [hp s (Set.Ioo_subset_Icc_self hs)]
    exact add_nonneg (total_action_nonneg L N g β j r hs)
      (total_action_nonneg L N g β j r ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩)
  · intro s hs
    refine ⟨_,defect_deriv L N g β (hi s hs),?_⟩
    have h₂ := hl r (β-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
    rw [extra_symm] at h₂
    unfold A
    linarith only [hl r s hs, h₂, mul_le_mul_of_nonneg_left (diss_le L N g β (hi s hs)) hb]

theorem straight_interior (L N : ℕ) (g β : ℝ) (j : Axis) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ β-a) :
    Z L N g β * (9/5 * N - 9/2 * (L+3:ℝ)^2 * kinetic L N g β⁻¹) * (β - 2*a) ≤
      Z L N g β * stat L N g β⁻¹ j * β + 9/2 * (L+3:ℝ)^2 * defect L N g β a := by
  apply interior_transfer L N g β j ha ha' (by positivity)
  intro s hs m
  have hβ : 0 < β := by linarith
  have ht : s ∈ Set.Ioo (0:ℝ) β := ⟨ha.trans_le hs.1,by linarith [hs.2]⟩
  have he := sum_le_sum (s := univ) fun X _ => straight_bound j (psi g β s X) (m X)
    (fun Y => Real.sqrt_nonneg _)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, psi_mass _ _ _ _ ht, psi_kinetic L N g hβ ht] at he
  linarith only [he]

theorem Scale.straight (s : Scale L N g h) {β : ℝ} (hβ : 2^18 * h^2 ≤ β) (j : Axis) :
    (9/5 * N - 9/2 * (L+3:ℝ)^2 * kinetic L N g β⁻¹) * (β - 2*h^2) ≤
      stat L N g β⁻¹ j * β + 27 * (L+3:ℝ)^2 * g * N := by
  have hp := pow_pos s.pos 2
  have hh := straight_interior L N g β j hp (by linarith)
  have hdef := mul_le_mul_of_nonneg_left (s.defect (by linarith : h^2 < β))
    (show (0:ℝ) ≤ 9/2 * (L+3:ℝ)^2 by positivity)
  apply le_of_mul_le_mul_left _ (Z_strict L N g β)
  linarith only [hh,hdef]

end BH

end

/-!
## Simultaneous bounds when 192 g² N does not exceed the side
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

variable {g h : ℝ}

theorem Scale.kinetic_bound (s : Scale L N g h) {T : ℝ} (hT : 0 ≤ T)
    (hT' : T ≤ g * rho L N) : kinetic L N g T ≤ 8 * errorScale L N g := by
  rcases hT.eq_or_lt with rfl | ht
  · apply le_of_tendsto (kinetic_limit L N g)
    filter_upwards [eventually_ge_atTop (h^2)] with β hβ
    exact (s.kinetic_thermal hβ).1
  have hβ : h^2 ≤ T⁻¹ := s.square.trans_le
    (by simpa [one_div] using one_div_le_one_div_of_le ht hT')
  simpa using (s.kinetic_thermal hβ).1

theorem Scale.period_loss (s : Scale L N g h) (hw : (L+3:ℝ)^2 * g ≤ h^2 / 192) :
    (L+3:ℝ)^2 * (8 * errorScale L N g) ≤ N/24 := by
  have hn : (0:ℝ) < N := by exact_mod_cast s.number
  apply le_of_mul_le_mul_left _ (pow_pos s.pos 2)
  have hh := congrArg (fun x => (L+3:ℝ)^2 * 8 * x) s.rescaled
  linarith only [mul_le_mul_of_nonneg_right hw hn.le,hh]

theorem Scale.q_large_window (s : Scale L N g h) {T : ℝ} (hT : 0 ≤ T) (hT' : T ≤ g * rho L N)
    (hw : (L+3:ℝ)^2 * g ≤ h^2 / 192) : 63/64 ≤ q L N g T := by
  have hn : (0:ℝ) < N := by exact_mod_cast s.number
  apply le_of_mul_le_mul_left _ hn
  have hh := (mul_le_mul_of_nonneg_left (s.kinetic_bound hT hT')
    (sq_nonneg (L+3:ℝ))).trans (s.period_loss hw)
  linarith only [hh,condensate_cost L N g T]

theorem Scale.thermal_window (s : Scale L N g h) {β : ℝ} (hβ : 2^18 * h^2 ≤ β)
    (hw : (L+3:ℝ)^2 * g ≤ h^2 / 192) (j : Axis) : 161 * N / 100 ≤ stat L N g β⁻¹ j := by
  have hn : (0:ℝ) < N := by exact_mod_cast s.number
  have hp := pow_pos s.pos 2
  have hpos : 0 < β := by linarith
  have hh := (mul_le_mul_of_nonneg_left (s.kinetic_thermal (by linarith : h^2 ≤ β)).1
    (sq_nonneg (L+3:ℝ))).trans (s.period_loss hw)
  have hl := mul_le_mul_of_nonneg_right hh (show 0 ≤ β-2*h^2 by linarith)
  apply le_of_mul_le_mul_right _ hpos
  linarith only [s.straight hβ j, hl, mul_le_mul_of_nonneg_right hw hn.le,
    mul_le_mul_of_nonneg_right hβ hn.le, mul_pos hp hn]

theorem Scale.inverse_temp (s : Scale L N g h) {T : ℝ} (hT : 0 < T)
    (hT' : T ≤ g * rho L N / 2^18) : 2^18 * h^2 ≤ T⁻¹ := by
  have hp := mul_pos s.coupling s.ρ
  rw [s.square, ← div_eq_mul_inv]
  simpa [one_div, div_div_eq_mul_div] using one_div_le_one_div_of_le hT hT'

theorem Scale.static_window (s : Scale L N g h) {T : ℝ} (hT : 0 ≤ T)
    (hT' : T ≤ g * rho L N / 2^18)
    (hw : (L+3:ℝ)^2 * g ≤ h^2 / 192) (j : Axis) : 161 * N / 100 ≤ stat L N g T j := by
  rcases hT.eq_or_lt with rfl | ht
  · apply ge_of_tendsto (stat_limit L N g j)
    filter_upwards [eventually_ge_atTop (2^18 * h^2)] with β hβ
    exact s.thermal_window hβ hw j
  simpa using s.thermal_window (s.inverse_temp ht hT') hw j

theorem Scale.bounds (s : Scale L N g h) {t T : ℝ} (ht : 0 < t) (hT : 0 ≤ T)
    (hT' : T ≤ g * rho L N / 2^18) (hw : (L+3:ℝ)^2 * g ≤ h^2 / 192) :
    orderBounds L N t g T := by
  have hr := mul_pos s.coupling s.ρ
  refine order_of_static ht hT ?_ fun j => ?_
  · exact (by norm_num : (4:ℝ)/5 ≤ 63/64).trans (s.q_large_window hT (by linarith) hw)
  linarith only [s.static_window hT hT' hw j, Nat.cast_nonneg (α := ℝ) N]

theorem wide_window {t T : ℝ} (hN : 0 < N) (hρ : rho L N ≤ 2)
    (ht : 0 < t) (hg : 0 < g) (hg' : g ≤ 1/2^26) (hT : 0 ≤ T)
    (hT' : T ≤ g * rho L N / 2^18) (hw : (L+3:ℝ)^2 * g^2 * rho L N ≤ 1/192) :
    orderBounds L N t g T := by
  obtain ⟨h,s⟩ := scale_exists hN hg hg' hρ
  apply s.bounds ht hT hT'
  apply le_of_mul_le_mul_right _ (mul_pos hg (rho_pos L hN))
  linarith only [hw,s.identity]

theorem all_bounds_3424634 {t T : ℝ} (hN : 0 < N) (hρ : rho L N ≤ 2)
    (ht : 0 < t) (hg : 0 < g) (hg' : g ≤ 1/2^26) (hT : 0 ≤ T)
    (hT' : T ≤ g * rho L N / 2^18) (hL : L+3 ≤ 3424634) :
    orderBounds L N t g T := by
  apply wide_window hN hρ ht hg hg' hT hT'
  have hl : (L:ℝ)+3 ≤ 3424634 := by exact_mod_cast hL
  apply (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2)
    (pow_le_pow_left₀ hg.le hg' 2) (by positivity) (by positivity)) hρ (rho_pos L hN).le
    (by positivity)).trans
  norm_num

theorem unit_bounds_4843165 {t T : ℝ} (ht : 0 < t) (hg : 0 < g) (hg' : g ≤ 1/2^26)
    (hT : 0 ≤ T) (hT' : T ≤ g / 2^18) (hL : L+3 ≤ 4843165) :
    orderBounds L ((L+3)^3) t g T := by
  apply wide_window (by positivity) (by rw [rho_unit]; norm_num) ht hg hg' hT
    (by rwa [rho_unit,mul_one])
  rw [rho_unit,mul_one]
  have hl : (L:ℝ)+3 ≤ 4843165 := by exact_mod_cast hL
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2) (pow_le_pow_left₀ hg.le hg' 2)
    (by positivity) (by positivity)).trans
  norm_num

theorem dilute_all_sides {t T : ℝ} (hN : 0 < N) (hρ : rho L N ≤ 2)
    (ht : 0 < t) (hg : 0 < g) (hg' : g ≤ 1/2^26) (hT : 0 ≤ T)
    (hT' : T ≤ g * rho L N / 2^18) (h : 192 * g^2 * N ≤ L+3) : orderBounds L N t g T := by
  apply wide_window hN hρ ht hg hg' hT hT'
  rw [rho, volume_eq]
  field_simp
  linarith only [h]

end BH

end

/-!
## Uniform resampling and the condensate at half imaginary time
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

/-- Uniformly resample one labelled coordinate. -/
def refresh (i : Fin N) (f : Field L N) (Y : Labels L N) : ℝ :=
  (∑ z, f (Function.update Y i z)) / volume L

theorem refresh_update (i : Fin N) (f : Field L N) (Y : Labels L N) (x : Site L) :
    refresh i f (Function.update Y i x) = refresh i f Y := by
  simp only [refresh, Function.update_idem]

theorem refresh_sum (i : Fin N) (f : Field L N) :
    ∑ Y, refresh i f Y = ∑ Y, f Y := by
  simp only [refresh, ← sum_div]
  rw [sum_comm]
  simp_rw [← sum_saved, ← mul_sum]
  rw [sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true, mul_div_cancel_left₀ _ (volume_pos L).ne']

theorem refresh_pair (i : Fin N) (f k : Field L N)
    (h : ∀ Y x, k (Function.update Y i x) = k Y) :
    ∑ Y, k Y * f Y = ∑ Y, k Y * refresh i f Y := by
  rw [← refresh_sum i]
  simp only [refresh, h, ← mul_sum, mul_div_assoc]

theorem refresh_sq (i : Fin N) (f : Field L N) :
    ∑ Y, refresh i f Y * f Y = ∑ Y, (refresh i f Y)^2 := by
  rw [refresh_pair i f _ (refresh_update i f)]
  simp only [sq]

theorem half_trace (g : ℝ) {β : ℝ} (hβ : 0 < β) (A : Op L N) :
    (∑ X, (heat L N g (β/2)).col X ⬝ᵥ A *ᵥ (heat L N g (β/2)).col X) =
      Z L N g β * avg g β⁻¹ A := by
  let R := heat L N g (β/2)
  have he : R * R = heat L N g β := by unfold R; rw [← heat_add, add_halves]
  have hs : Rᵀ = R := heat_symm _ _ _ _
  change (Rᵀ * (A * R)).trace = _
  rw [hs, ← Matrix.mul_assoc, trace_mul_cycle, he, heat_avg g hβ]

theorem marked_q (g : ℝ) {β : ℝ} (hβ : 0 < β) (hN : 0 < N) :
    (∑ X : Fock L N, ∑ i : Fin N, ∑ Y, (refresh i (column g (β/2) X) Y)^2) =
      N * Z L N g β * q L N g β⁻¹ := by
  let R := heat L N g (β/2)
  have hh (X : Fock L N) :
      (∑ i : Fin N, ∑ Y, (refresh i (column g (β/2) X) Y)^2) =
      (∑ x : Site L, ∑ y, R.col X ⬝ᵥ hop N x y *ᵥ R.col X) / volume L := by
    apply (eq_div_iff (volume_pos L).ne').mpr
    apply mul_left_cancel₀ (volume_pos L).ne'
    conv_rhs =>
      simp only [mul_sum, hop_pair]
    simp_rw [sum_comm (s := (univ : Finset (Site L))) (t := (univ : Finset (Fin N)))]
    simp_rw [sum_comm (s := (univ : Finset (Site L))) (t := (univ : Finset (Labels L N)))]
    simp only [sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun Y _ => ?_
    simp only [← mul_sum, ← sum_mul, refresh]
    have hv := volume_pos L
    field_simp
    rfl
  simp_rw [hh]
  rw [← sum_div, sum_comm]
  unfold R
  simp_rw [sum_comm (s := (univ : Finset (Fock L N))) (t := (univ : Finset (Site L)))]
  simp_rw [half_trace g hβ, ← mul_sum]
  unfold q gamma
  have hv := volume_pos L
  field_simp

theorem square_root_cost {d b p r : ℝ} (hd : 0 ≤ d) (hp : 0 < p) (hr : 0 ≤ r)
    (hb : d ≤ b) :
    3*r*d ≤ r^2 * (d^2 / p^2) + 2*Real.sqrt (r*b)*p := by
  let x := Real.sqrt (r*d)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx' : x^2 = r*d := Real.sq_sqrt (by positivity)
  have hx'' : x^4 = r^2*d^2 := by rw [show (4:ℕ) = 2*2 by rfl, pow_mul, hx',mul_pow]
  have hxp : x ≤ Real.sqrt (r*b) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb hr)
  rw [mul_assoc 3, ← hx', ← mul_div_assoc, ← hx'']
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hxp (by norm_num : (0:ℝ) ≤ 2)) hp.le) _)
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < p^2)]
  linarith only [show 0 ≤ x * (x-p)^2 * (x+2*p) by positivity]

theorem refresh_cost (i : Fin N) (p d : Field L N) (hp : ∀ Y, 0 < p Y)
    (hd : ∀ Y, 0 ≤ d Y) (hb : ∀ Y, d Y ≤ refresh i (fun W => p W ^ 2) Y)
    {r : ℝ} (hr : 0 ≤ r) :
    3*r*(∑ Y, d Y) ≤ r^2 * (∑ Y, d Y ^ 2 / p Y ^ 2) +
      r * (∑ Y, p Y ^ 2) + ∑ Y, (refresh i p Y)^2 := by
  let b := refresh i (fun W => p W ^ 2)
  let k := fun Y => 2*Real.sqrt (r*b Y)
  have h : 3*r*(∑ Y, d Y) ≤ r^2 * (∑ Y, d Y ^ 2 / p Y ^ 2) + ∑ Y, k Y * p Y := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun Y _ => square_root_cost (hd Y) (hp Y) hr (hb Y)
  rw [refresh_pair i p k (by intro Y x; simp only [k,b, refresh_update])] at h
  apply h.trans
  rw [add_assoc]
  apply add_le_add_right
  rw [← refresh_sum i (fun Y => p Y ^ 2), mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun Y _ => ?_
  have hp' : 0 ≤ b Y := (hd Y).trans (hb Y)
  change 2 * Real.sqrt (r*b Y) * _ ≤ r*b Y + _
  nlinarith only [sq_nonneg (Real.sqrt (r*b Y) - refresh i p Y),
    Real.sq_sqrt (mul_nonneg hr hp')]

abbrev Tagged (L N : ℕ) := Fock L N → Fin N → Field L N

/-- A submeasure dominated by the uniform resampling law at the midpoint.
Both mass and quadratic cost here are unnormalized. -/
structure MidpointImage (L N : ℕ) (g β : ℝ) (d : Tagged L N) : Prop where
  lower : ∀ X i Y, 0 ≤ d X i Y
  upper : ∀ X i Y, d X i Y ≤ refresh i (fun W => (column g (β/2) X W)^2) Y
  mass : 997 / 1000 * (N * Z L N g β) ≤ ∑ X, ∑ i, ∑ Y, d X i Y
  cost : (∑ X, ∑ i, ∑ Y, d X i Y ^ 2 / (column g (β/2) X Y)^2) ≤
    1234 / 1000 * (N * Z L N g β)

theorem midpoint_sum (L N : ℕ) (g β : ℝ) :
    ∑ X : Fock L N, ∑ _i : Fin N, ∑ Y, (column g (β/2) X Y)^2 = N * Z L N g β := by
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have h := columns_sum L N g β (β/2)
  rw [show β - β/2 = β/2 by ring] at h
  simp only [sq,h]

/-- Midpoint transport controls the condensate fraction. -/
theorem MidpointImage.condensate {g β : ℝ} {d : Tagged L N} (h : MidpointImage L N g β d)
    (hβ : 0 < β) (hN : 0 < N) : 803/1000 ≤ q L N g β⁻¹ := by
  have hp := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hN) (Z_strict L N g β)
  have hs := sum_le_sum (s := univ) fun X _ => sum_le_sum (s := univ) fun i _ =>
    refresh_cost i _ _ (column_pos g (half_pos hβ) X) (h.lower X i) (h.upper X i)
      (by norm_num : (0:ℝ) ≤ 4/5)
  simp only [sum_add_distrib, ← mul_sum, marked_q g hβ hN, midpoint_sum] at hs
  apply le_of_mul_le_mul_left _ hp
  linarith only [h.mass,h.cost,hs,hp]

end BH

end

/-!
## Dual lower bounds for the twist curvature by finite circulations
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

abbrev Flux (L N : ℕ) := Axis → Fin N → Field L N

def divergence (k : Flux L N) (Y : Labels L N) : ℝ :=
  ∑ a, ∑ i, (k a i Y - k a i (Y - delta i a))

theorem by_divergence (k : Flux L N) (m : Field L N) :
    (∑ a, ∑ i, ∑ Y, k a i Y * (m Y - m (Y + delta i a))) =
      ∑ Y, divergence k Y * m Y := by
  simp only [divergence, sum_mul]
  simp_rw [sum_comm (s := (univ : Finset (Labels L N))) (t := (univ : Finset Axis))]
  simp_rw [sum_comm (s := (univ : Finset (Labels L N))) (t := (univ : Finset (Fin N)))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  rw [← sum_shift (fun Y => k a i (Y-delta i a)*m Y) (delta i a)]
  simp only [add_sub_cancel_right]

theorem flux_bond (j : Axis) (k : Flux L N) (m : Field L N) (hd : ∀ Y, divergence k Y = 0) :
    (∑ a, ∑ i, ∑ Y, k a i Y * bond j a m i Y) = ∑ i, ∑ Y, k j i Y := by
  simp only [bond, add_sub_assoc, mul_add, sum_add_distrib, by_divergence, hd, zero_mul,
    sum_const_zero, add_zero]
  rw [Fintype.sum_eq_single j]
  · simp
  intro a ha
  simp [ha]

def resistance (p : Field L N) (k : Flux L N) : ℝ :=
  ∑ a, ∑ i, ∑ Y, k a i Y ^ 2 / (p Y * p (Y + delta i a))

theorem cost_dual {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x y r : ℝ) :
    2*r*(x*y) ≤ r^2 * (x^2 / (u*v)) + u*v*y^2 := by
  rw [← sub_le_iff_le_add, ← mul_div_assoc, le_div_iff₀ (mul_pos hu hv)]
  linarith only [sq_nonneg (r*x-u*v*y)]

theorem flux_dual (j : Axis) (p m : Field L N) (k : Flux L N) (hp : ∀ Y, 0 < p Y)
    (hd : ∀ Y, divergence k Y = 0) (r : ℝ) :
    2*r*(∑ i, ∑ Y, k j i Y) ≤ r^2 * resistance p k + conductance j p m := by
  rw [← flux_bond j k m hd]
  simp only [resistance, conductance, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    cost_dual (hp _) (hp _) _ _ _

def edgeCost (p : Field L N) (k : Flux L N) (a : Axis) : ℝ :=
  ∑ i, ∑ Y, (k a i Y ^ 2 / p Y ^ 2 + k a i (Y-delta i a) ^ 2 / p Y ^ 2)

theorem edge_half {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x : ℝ) :
    2 * (x^2 / (u*v)) ≤ x^2 / u^2 + x^2 / v^2 := by
  field_simp
  linarith only [mul_nonneg (sq_nonneg x) (sq_nonneg (u-v))]

theorem resistance_bound (p : Field L N) (k : Flux L N) (hp : ∀ Y, 0 < p Y) :
    2 * resistance p k ≤ ∑ a, edgeCost p k a := by
  simp only [resistance, edgeCost, mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun i _ => ?_
  rw [sum_add_distrib, ← sum_shift (fun Y => k a i (Y-delta i a) ^ 2 / p Y ^ 2) (delta i a)]
  simp only [add_sub_cancel_right, ← sum_add_distrib]
  exact sum_le_sum fun Y _ => edge_half (hp _) (hp _) _

theorem psi_pos (g : ℝ) {β s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) β)
    (X : Fock L N) (Y : Labels L N) : 0 < psi g β s X Y :=
  Real.sqrt_pos.mpr (mul_pos (column_pos g (sub_pos.mpr hs.2) X Y) (column_pos g hs.1 X Y))

/-- A circulation in configuration space with a specified throughput and resistance. -/
structure Circulation (L N : ℕ) (g β s : ℝ) (j : Axis) (k : Fock L N → Flux L N) : Prop where
  closed : ∀ X Y, divergence (k X) Y = 0
  work : 997 / 1000 * (N * Z L N g β) ≤ ∑ X, ∑ i, ∑ Y, k X j i Y
  cost : (∑ X, resistance (psi g β s X) (k X)) ≤ 12343 / 10000 * (N * Z L N g β)

theorem Circulation.bound {g β s : ℝ} {j : Axis} {k : Fock L N → Flux L N}
    (h : Circulation L N g β s j k) (hs : s ∈ Set.Ioo (0:ℝ) β) (m : Fock L N → Field L N) :
    8052/10000 * (N * Z L N g β) ≤ ∑ X, conductance j (psi g β s X) (m X) := by
  have hw := sum_le_sum (s := univ) fun X _ =>
    flux_dual j (psi g β s X) (m X) (k X) (psi_pos g hs X) (h.closed X) (4/5)
  simp only [sum_add_distrib, ← mul_sum] at hw
  linarith only [h.work,h.cost,hw,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Z_strict L N g β).le]

theorem circulation_static (L N : ℕ) (g : ℝ) {β a : ℝ} (hβ : 0 < β)
    (ha : 0 ≤ a) (ha' : 32768*a ≤ β) (j : Axis)
    (h : ∀ s ∈ Set.Icc a (β-a), ∃ k, Circulation L N g β s j k) :
    161 * N / 100 ≤ stat L N g β⁻¹ j := by
  have hb := action_window L N g hβ j (c := 8052/10000 * (N * Z L N g β)) ha (by linarith)
    (fun s hs hw m => by
      obtain ⟨k,hk⟩ := h s hw
      exact hk.bound hs m)
  have hz := Z_strict L N g β
  have hn : (0:ℝ) ≤ N * Z L N g β := by positivity
  apply le_of_mul_le_mul_right _ hβ
  apply le_of_mul_le_mul_left _ hz
  linarith only [hb, mul_le_mul_of_nonneg_left ha' hn, mul_nonneg hn hβ.le]

theorem Circulation.of_edgeCost {g β s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) β)
    {j : Axis} {k : Fock L N → Flux L N} (hd : ∀ X Y, divergence (k X) Y = 0)
    (hw : 997 / 1000 * (N * Z L N g β) ≤ ∑ X, ∑ i, ∑ Y, k X j i Y)
    (he : ∀ a, (∑ X, edgeCost (psi g β s X) (k X) a) ≤
      (if a = j then 2 * (1234 / 1000) else 3 / 10000) * (N * Z L N g β)) :
    Circulation L N g β s j k := by
  refine ⟨hd,hw,?_⟩
  have h := sum_le_sum (s := univ) fun X _ =>
    resistance_bound (psi g β s X) (k X) (psi_pos g hs X)
  rw [← mul_sum, sum_comm] at h
  have hx := h.trans (sum_le_sum (s := univ) fun a _ => he a)
  fin_cases j <;> norm_num [Axis, Fin.sum_univ_three] at hx ⊢ <;> linarith only [hx]

end BH

end
