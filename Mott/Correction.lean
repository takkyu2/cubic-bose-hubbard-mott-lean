module

public import Mott.SumGain

/-! Control Q with positive matrix entries, including the rank-one correction to the remaining Hamiltonian. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

variable {S P : Finset (Site L)} {T : Rates L} {t η q μ e f lam : ℝ} {v w : Vec L}

def modeNum (S : Finset (Site L)) (t : ℝ) := gather S t c * gather S t b

theorem mode_self (S : Finset (Site L)) (t : ℝ) :
    Dual (modeNum S t) (modeNum S t) :=
  (gather_dual S t bc).flip.mul (gather_dual S t bc)

theorem mode_pos (S : Finset (Site L)) (ht : 0 ≤ t) : Positive (modeNum S t) :=
  (Positive.avg (fun i _ => cpositive i) ht).mul (Positive.avg (fun i _ => bpositive i) ht)

theorem mode_pair (v : Vec L) (S : Finset (Site L)) (t : ℝ) :
    ip v (modeNum S t v) = pair v t S S := by
  rw [modeNum,mul_apply_eq_comp,← gather_dual S t bc,pair]

theorem gathered_ccr (hn : t^2*S.card = 1) (u v : Vec L) :
    ip u (gather S t b (gather S t c v)) = ip u v + ip u (modeNum S t v) := by
  rw [bilinear,modeNum,mul_apply_eq_comp,bilinear]
  have he (i j : Site L) : ip u (b i (c j v)) =
      ip u (c j (b i v)) + sameSite i j * ip u v := by
    rw [← mul_apply_eq_comp,ccr,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,
      map_add,map_smul,smul_eq_mul,mul_apply_eq_comp]
  simp only [he,sum_add_distrib,← sum_mul,gathered_delta (S := S) (Subset.refl S)]
  rw [sum_comm (f := fun i j => ip u (c j (b i v))),mul_add,← mul_assoc,hn,one_mul,add_comm]

theorem sumQ_le (hp : Params η q) (hn : t^2*S.card = 1) (hu : 0 ≤ v) (hw : 0 ≤ w) :
    ip v (sumQ S t η q w) ≤ (1+η+q)^2 * ip v w + F2 η q * ip v (modeNum S t w) := by
  rw [Q_sum,total]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := S) fun i _ =>
    sum_le_sum (s := S) fun j _ => localQ_le hp hu hw i j) (sq_nonneg t)).trans_eq ?_
  simp only [sum_add_distrib,← mul_sum]
  have he := gathered_ccr hn v w
  rw [bilinear] at he
  have hd := bilinear S S t c b v w
  change ip v (modeNum S t w) = _ at hd
  unfold F2
  linear_combination (1+η+q)^2*he - (1+η)^2*hd

theorem F2_nn (η q : ℝ) : 0 ≤ F2 η q := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem rank_bound {A : Ops L} (h : MinState A f v)
    (hP : P ⊆ S) (ht : 0 ≤ t) (hn : t^2*S.card = 1) (hp : Params η q) :
    ip v (sumQ S t η q (modeNum P t v)) ≤
      (1+η+q)^2 * pair v t P P + F2 η q *
        (2 * pair v t S S * pair v t P P + (t^2*P.card) * pair v t S P) := by
  refine (sumQ_le hp hn h.nn (mode_pos _ ht h.nn)).trans ?_
  rw [mode_pair,← mode_self S t]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (B4 h hP t) (F2_nn _ _))

def zeroCost (η q a : ℝ) := (1+η+q)^2 + F2 η q * (2+a)
def incCost (η q a : ℝ) := zeroCost η q a + 2*F2 η q * (1/2+a)

/-- Split the rank correction at M=1. Only the excess over one pays the extra
coefficient. The remaining factor M-1 is bounded by 1/2 in the modified trial. -/
theorem small_rank {M W K a z : ℝ} (η q : ℝ) (hM : M ≤ 3/2) (h0 : 0 ≤ M)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (h : M ≤ 1+z) (hw : W ≤ a+z) (hk : K ≤ a+z) :
    (1+η+q)^2*W + F2 η q * (2*M*W+a*K) ≤
      a*zeroCost η q a + incCost η q a * z := by
  have he : 2*M*W + a*K ≤ a*(2+a) + ((2+a) + 2*(1/2+a))*z := by
    linarith only [mul_le_mul_of_nonneg_left hw h0,mul_le_mul_of_nonneg_left hk ha,
      mul_le_mul_of_nonneg_left h ha,mul_le_mul_of_nonneg_right hM hz]
  unfold incCost zeroCost
  linarith only [mul_le_mul_of_nonneg_left he (F2_nn η q),
    mul_le_mul_of_nonneg_left hw (sq_nonneg (1+η+q))]

end Mott.Gas
