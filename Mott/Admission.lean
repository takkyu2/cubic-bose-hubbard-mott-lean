module

public import Mott.Modified

/-! A single numerical interface and selection of the two trials, including parallel edges. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

/-- Numerical conditions on a one-site release. The first alternative already suffices
for double bonds. The second includes a witness for the small-M test. -/
structure Admission (a ℓ lam e δ : ℝ) : Prop where
  fee : 0 ≤ ℓ
  rate : ℓ ≤ 23/20
  small : lam ≤ 3/200
  nonneg : 0 ≤ e
  size : e ≤ 49/2000
  one : δ ≤ 197/100 ∨
    (δ + ℓ*a*(4/3) ≤ 441/100 ∧ ∃ q d pen, Test a ℓ lam e δ (81/500) (2/5) q d pen)

variable {a ℓ lam e δ m : ℝ}

theorem linear_low (h : Admission a ℓ lam e δ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (_hl : 0 ≤ lam) (hm : 0 ≤ m) (hm' : m ≤ 8) :
    197/100 + ℓ*m ≤ linearValue a lam e m := by
  have hc : (1+4*m)*m+2*a*m ≤ 35*m := by
    linarith only [mul_le_mul_of_nonneg_right ha' hm,mul_le_mul_of_nonneg_right hm' hm]
  have hk : lam*((1+4*m)*m+2*a*m) ≤ 3/200*(35*m) :=
    mul_le_mul h.small hc (by positivity) (by norm_num)
  have he := mul_le_mul_of_nonneg_right h.size (show 0 ≤ 1+2*m by positivity)
  unfold linearValue rising
  linarith only [hk,he,mul_le_mul_of_nonneg_right h.rate hm,
    mul_le_mul_of_nonneg_right root_two_lower hm,hm]

theorem linear_high (h : Admission a ℓ lam e δ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hm : 3/2 ≤ m) (hm' : m ≤ 8) : 441/100 ≤ linearValue a lam e m := by
  have h0 : 0 ≤ m := by linarith
  have hc : (1+4*m)*m+2*a*m ≤ 41*(m-3/2)+27/2 := by
    linarith only [mul_le_mul_of_nonneg_right ha' h0,
      mul_le_mul_of_nonneg_right hm' (sub_nonneg.mpr hm)]
  have hk : lam*((1+4*m)*m+2*a*m) ≤ 3/200*(41*(m-3/2)+27/2) :=
    mul_le_mul h.small hc (by positivity) (by norm_num)
  unfold linearValue rising
  linarith only [hk,mul_le_mul_of_nonneg_right h.size (show 0 ≤ 1+2*m by positivity),
    mul_le_mul_of_nonneg_right root_two_lower h0,hm]

variable {S P : Finset (Site L)} {T : Rates L} {t μ f : ℝ} {v : Vec L}

theorem choose_trial (h : Setup T S P v t f μ lam) (hk : S.card ≤ 6)
    (hc : Admission (t^2*P.card) ℓ lam e δ)
    (hx : ∀ x ∈ S, fieldSize T v x ≤ 81/500*Real.sqrt (4/3)) :
    ∃ η q, ℓ * pair v t P P + δ ≤ trialProfit T S v t f μ η q e := by
  have ha : 0 ≤ t^2*(P.card:ℝ) := by positivity
  have ha' : t^2*(P.card:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h.orig)) (sq_nonneg _)).trans_eq h.norm
  have hm : pair v t S S ≤ 8 := by
    linarith only [h.interval.2,show (S.card:ℝ) ≤ 6 by exact_mod_cast hk]
  have hw := mul_le_mul_of_nonneg_left (h.between.1.trans h.between.2) hc.fee
  have hh := B6 h hc.nonneg
  rcases hc.one with hd|⟨hd,q,d,pen,ht⟩
  · refine ⟨0,0,?_⟩
    have he := linear_low hc ha ha' h.nonneg h.interval.1 hm
    linarith only [he,hw,hd,hh,cross_nn h.state.nn S t]
  rcases le_total (3/2) (pair v t S S) with h1|h1
  · refine ⟨0,0,?_⟩
    have he := linear_high hc ha ha' h1 hm
    have ho := h.old_bound hc.fee (by linarith only [hc.rate])
    linarith only [he,hd,ho,hh]
  exact ⟨_,_,B8 ht h (by norm_num) hc.fee hc.nonneg hx h1⟩

end Mott.Gas
