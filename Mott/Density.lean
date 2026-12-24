module

public import Mott.HighOccupation

/-! Local density control from the minimizer and its two lowering variations. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def root (u : Vec L) (x : Site L) := Real.sqrt (corr u x x)
def fieldSize (T : Rates L) (u : Vec L) (x : Site L) :=
  ∑ y ∈ away x, T x y * root u y

theorem root_nn (u : Vec L) (x : Site L) : 0 ≤ root u x := Real.sqrt_nonneg _
theorem corr_nn (u : Vec L) (x : Site L) : 0 ≤ corr u x x := pos _
@[simp] theorem root_sq (u : Vec L) (x : Site L) : (root u x)^2 = corr u x x :=
  Real.sq_sqrt (corr_nn _ _)

theorem field_nn {T : Rates L} (ht : ∀ x y, x ≠ y → 0 ≤ T x y)
    (u : Vec L) (x : Site L) : 0 ≤ fieldSize T u x :=
  sum_nonneg fun _ hy => mul_nonneg (ht _ _ (mem_away.mp hy).symm) (root_nn _ _)

theorem field_bound {T : Rates L} (ht : ∀ x y, x ≠ y → 0 ≤ T x y)
    (u v : Vec L) (x : Site L) :
    ip v (around T x b u) ≤ Real.sqrt (ip v v) * fieldSize T u x := by
  simp only [around,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_eq_mul,
    fieldSize,mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [mul_left_comm (Real.sqrt _)]
  exact mul_le_mul_of_nonneg_left (schwarz v _) (ht _ _ (mem_away.mp hy).symm)

theorem B2 {T : Rates L} {u : Vec L} {f : ℝ} (h : MinState (gas T) f u)
    (hs : ∀ x y, T x y = T y x) (ht : ∀ x y, x ≠ y → 0 ≤ T x y) (x : Site L) :
    ip u (atSite x factorial2 u) ≤ T x x * corr u x x + root u x * fieldSize T u x := by
  have hh := h.test (b x)
  rw [gas_b hs] at hh
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,mul_apply_eq_comp,
    map_add,map_sub,map_smul,smul_eq_mul,b_fact] at hh
  unfold root corr
  linarith only [hh,field_bound ht u (b x u) x]

theorem highFactor_le (x : Site L) {v w : Vec L} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ip v (atSite x highFactor w) ≤ 2 * ip v w := by
  rw [atSite,diag_eval,ip_sum,mul_sum]
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hv s) (hw s))
  unfold highFactor; split_ifs <;> norm_num

/-- Test on the high-occupation lowering operator, retaining only nonpositive errors. -/
theorem B3_test {T : Rates L} {u : Vec L} {f : ℝ} (h : MinState (gas T) f u)
    (hs : ∀ x y, T x y = T y x) (ht : ∀ x y, x ≠ y → 0 ≤ T x y) (x : Site L) :
    ip u (atSite x factorial2 u) ≤ T x x * ip (high x u) (high x u) +
      2 * (Real.sqrt (ip (high x u) (high x u)) * fieldSize T u x) := by
  have hh := h.test (high x)
  rw [gas_high hs] at hh
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,mul_apply_eq_comp,
    map_add,map_sub,map_smul,smul_eq_mul,high_fact] at hh
  have hd := high_nn x h.nn
  have hc := ip_nn hd (b_high_pos x (away_pos ht x c c_pos h.nn))
  have hp := highFactor_le x hd (away_pos ht x b b_pos h.nn)
  linarith only [hh,hc,hp,field_bound ht u (high x u) x]

def atten (T : Rates L) (x : Site L) : ℝ := if T x x ≤ -1 then 1/2 else 1

structure Regular (T : Rates L) : Prop where
  sym : ∀ x y, T x y = T y x
  nn : ∀ x y, x ≠ y → 0 ≤ T x y
  diag : ∀ x, T x x ≤ 411/1000
  raw : ∀ x, ∑ y ∈ away x, T x y ≤ 1/2
  row : ∀ x, -1 < T x x → ∑ y ∈ away x, T x y * atten T y ≤ 207/1000

theorem atten_nn (T : Rates L) (x : Site L) : 0 ≤ atten T x := by
  unfold atten; split <;> norm_num

theorem atten_le (T : Rates L) (x : Site L) : atten T x ≤ 1 := by
  unfold atten; split <;> norm_num

variable {T : Rates L} {u : Vec L} {f : ℝ}

theorem atten_bound (h : MinState (gas T) f u) (ht : Regular T)
    {m : ℝ} (hm : 0 ≤ m) (ha : ∀ y, root u y ≤ m) (x : Site L) :
    root u x ≤ atten T x * m := by
  unfold atten
  split
  · next hx =>
    have hw : fieldSize T u x ≤ 1/2 * m := by
      refine le_trans (b := (∑ y ∈ away x, T x y) * m) ?_
        (mul_le_mul_of_nonneg_right (ht.raw x) hm)
      rw [sum_mul]
      exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (ha y) (ht.nn _ _ (mem_away.mp hy).symm)
    rcases (root_nn u x).eq_or_lt with h0|hp
    · rw [← h0]; positivity
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [fact_nn u x,B2 h ht.sym ht.nn x,
      mul_le_mul_of_nonneg_right hx (corr_nn u x),
      mul_le_mul_of_nonneg_left hw hp.le,root_sq u x]
  rw [one_mul]; exact ha x

theorem field_weighted (ht : ∀ x y, x ≠ y → 0 ≤ T x y)
    {w : Site L → ℝ} {m : ℝ} (h : ∀ y, root u y ≤ w y * m) (x : Site L) :
    fieldSize T u x ≤ (∑ y ∈ away x, T x y * w y) * m := by
  rw [sum_mul]
  exact sum_le_sum fun y hy => by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h y) (ht _ _ (mem_away.mp hy).symm)

theorem B3_scalar {q d a w m : ℝ} (hd : 0 ≤ d) (hdq : d ≤ q)
    (ha : a ≤ 411/1000) (hw : w ≤ 207/1000*m) (_hm : 0 ≤ m)
    (h : q ≤ a*d+2*(Real.sqrt d*w)) : q ≤ m^2/2 := by
  have hn := Real.sqrt_nonneg d
  have hh := mul_le_mul_of_nonneg_left hw hn
  have hs := mul_le_mul_of_nonneg_right ha hd
  have hr := sq_nonneg (Real.sqrt d - (207/500:ℝ)/(589/1000)*m)
  nlinarith only [hh,hs,h,hdq,hr,Real.sq_sqrt hd,sq_nonneg m]

theorem cap (h : MinState (gas T) f u) (ht : Regular T) (x : Site L) :
    corr u x x ≤ 4/3 := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ (root u) univ_nonempty
  let m := root u z
  have hn := root_nn u z
  have ha := atten_bound h ht hn (fun y => hz y (mem_univ _))
  by_cases hdiag : T z z ≤ -1
  · have he := ha z
    rw [atten,ite_eq_left hdiag] at he
    have he' : root u x = 0 := by linarith only [hz x (mem_univ _),root_nn u x,he]
    rw [← root_sq,he']; norm_num
  have he := (field_weighted ht.nn ha z).trans
    (mul_le_mul_of_nonneg_right (ht.row z (lt_of_not_ge hdiag)) hn)
  have hh := B3_scalar (pos _) (high_le u z) (ht.diag z) he hn (B3_test h ht.sym ht.nn z)
  have hl := double_le u z
  rw [h.unit] at hl
  have hsq := pow_le_pow_left₀ (root_nn u x) (hz x (mem_univ _)) 2
  rw [root_sq,root_sq] at hsq
  rw [root_sq] at hh
  linarith only [hh,hl,hsq]

theorem root_cap (h : MinState (gas T) f u) (ht : Regular T) (x : Site L) :
    root u x ≤ Real.sqrt (4/3) := Real.sqrt_le_sqrt (cap h ht _)

theorem weighted_cap (h : MinState (gas T) f u) (ht : Regular T) (x : Site L) :
    root u x ≤ atten T x * Real.sqrt (4/3) :=
  atten_bound h ht (Real.sqrt_nonneg _) (root_cap h ht) x

end Mott.Gas
