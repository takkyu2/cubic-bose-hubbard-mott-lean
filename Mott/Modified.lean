module

public import Mott.LinearTrial

/-! One-site variational release (`B8`) with the improved coefficient for the rank-one correction. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def oldPrice (ℓ η q e : ℝ) := min (vacant e η q) (filled e η - ℓ)
def otherPrice (η q e : ℝ) := min (vacant e η q) (filled e η)
def budget (lam a η q : ℝ) := lam * incCost η q a

/-- Scalar sufficient conditions for the small-M variational calculation. -/
structure Test (a ℓ lam e δ R η q d pen : ℝ) : Prop where
  params : Params η q
  eta : η ≤ 4/5
  pos : 0 < d
  small : 0 ≤ pen
  field : η^4 * R^2 * (4/3) ≤ 2*d*pen
  off : ℓ + budget lam a η q ≤ slope e q η
  diag : d + ℓ + budget lam a η q ≤ 2*rising-2-2*e
  pays : δ + pen + lam*a*zeroCost η q a ≤
    a*oldPrice ℓ η q e + (1-a)*otherPrice η q e

variable {S P : Finset (Site L)} {T : Rates L} {t η q μ e f lam ℓ R δ d pen a : ℝ}
  {v : Vec L}

theorem mix_min {z : ℝ} (hz : 0 ≤ z) (hh : z ≤ 1) (a b : ℝ) :
    min a b ≤ a*z + b*(1-z) := by
  linarith only [mul_le_mul_of_nonneg_right (min_le_left a b) hz,
    mul_le_mul_of_nonneg_right (min_le_right a b) (sub_nonneg.mpr hh)]

theorem Setup.rankCost (h : Setup T S P v t f μ lam) (hp : Params η q)
    (ha : a = t^2*P.card) (hm : pair v t S S ≤ 3/2) :
    ip v (sumQ S t η q (modeNum P t v)) ≤
      a*zeroCost η q a + incCost η q a * (excess v S t + cross v S t) := by
  subst a
  have hb : pair v t S P ≤ t^2*P.card+(excess v S t + cross v S t) := by
    rw [← add_assoc]
    exact (old_cross h.orig h.state.nn _).trans
      (add_le_add (mass_excess h.orig h.state.unit _) le_rfl)
  apply (rank_bound h.state h.orig h.pos h.norm hp).trans
  apply small_rank η q hm h.interval.1 (by positivity)
    (add_nonneg (excess_nn h.state.unit _ _) (cross_nn h.state.nn _ _)) _
    (h.between.1.trans hb) hb
  rw [mass_cross,← add_assoc]
  have he := mass_excess (Subset.refl S) h.state.unit t
  rw [h.norm] at he
  exact add_le_add he le_rfl

theorem Test.local_bound (ht : Test a ℓ lam e δ R η q d pen)
    (h : Setup T S P v t f μ lam) (hr : 0 ≤ R) (hl : 0 ≤ ℓ) (he : 0 ≤ e)
    (x : Site L) (hx : fieldSize T v x ≤ R*Real.sqrt (4/3)) :
    otherPrice η q e + (if x ∈ P then oldPrice ℓ η q e - otherPrice η q e else 0) - pen +
      budget lam a η q * surplus v x + ℓ*(if x ∈ P then corr v x x else 0) ≤
      gain T v η q e x x := by
  refine le_trans ?_ (gain_diag h.state h.bound h.nn ht.params he ht.eta x)
  have hv := prob_nn v x 0
  have ho := prob0_le h.state.unit x
  have hi := leakage_absorb ht.pos ht.small ht.field h.state.unit h.nn hr hx
  have hs := mul_le_mul_of_nonneg_right ht.diag (surplus_nn h.state.unit x)
  by_cases k : x ∈ P
  · rw [ite_eq_left k,ite_eq_left k,oldPrice]
    have hm := mix_min hv ho (vacant e η q) (filled e η - ℓ)
    unfold surplus at hi hs ⊢
    linarith only [hm,hi,hs]
  rw [ite_eq_right k,ite_eq_right k,otherPrice]
  linarith only [mix_min hv ho (vacant e η q) (filled e η),hi,hs,
    mul_nonneg hl (surplus_nn h.state.unit x)]

theorem Test.sum_bound (ht : Test a ℓ lam e δ R η q d pen)
    (h : Setup T S P v t f μ lam) (hr : 0 ≤ R) (hl : 0 ≤ ℓ) (he : 0 ≤ e)
    (ha : a = t^2*P.card) (hx : ∀ x ∈ S, fieldSize T v x ≤ R*Real.sqrt (4/3)) :
    a*oldPrice ℓ η q e + (1-a)*otherPrice η q e - pen +
      budget lam a η q * (excess v S t + cross v S t) + ℓ*pair v t P P ≤
      total S t (gain T v η q e) := by
  have hb := total_lower (S := S) (fun i hi => ht.local_bound h hr hl he i (hx i hi))
    (fun _ _ _ _ hxy => gain_off h.state h.bound h.nn ht.params he hxy) t
  refine le_trans ?_ hb
  have hc := mul_le_mul_of_nonneg_right ht.off (cross_nn h.state.nn S t)
  have hw := mul_le_mul_of_nonneg_left (h.between.1.trans (old_cross h.orig h.state.nn t)) hl
  have hm := weighted_mark h.orig t (fun _ => oldPrice ℓ η q e - otherPrice η q e)
  have hn := weighted_mark h.orig t (fun i => corr v i i)
  simp only [weighted_add,weighted_sub,weighted_scale,hm,hn,weighted_const,h.norm,← ha]
  unfold localMass at hw
  unfold excess
  linarith only [hc,hw]

/-- The modified trial when the total coherence is at most three halves. -/
theorem B8 (ht : Test (t^2*P.card) ℓ lam e δ R η q d pen)
    (h : Setup T S P v t f μ lam) (hr : 0 ≤ R) (hl : 0 ≤ ℓ) (he : 0 ≤ e)
    (hx : ∀ x ∈ S, fieldSize T v x ≤ R*Real.sqrt (4/3)) (hm : pair v t S S ≤ 3/2) :
    ℓ*pair v t P P + δ ≤ trialProfit T S v t f μ η q e := by
  have hh := ht.sum_bound h hr hl he rfl hx
  have hk := mul_le_mul_of_nonneg_left (h.rankCost ht.params rfl hm) h.nonneg
  rw [h.expression]
  unfold budget at hh
  linarith only [hh,hk,ht.pays]

end Mott.Gas
