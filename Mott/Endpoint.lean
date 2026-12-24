module

public import Mott.Admission
public import Mott.Rates

/-! Rational upper endpoints for the release parameters and the two non-linear amplitude choices. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def roundRoot : ℝ := 1414213/1000000
def lowC (η : ℝ) := 2 + 2*roundRoot*(1+η) - (1+η)^2
def lowF (e η : ℝ) := lowC η - e*(2+(1+η)^2)
def quotePass (a ℓ lam e δ η q d pen : ℝ) : Prop :=
  ℓ + lam*incCost η q a ≤ 1+2*roundRoot-4*q*(4/3)-e*F2 η q ∧
  d + ℓ + lam*incCost η q a ≤ 2*(2*roundRoot-1)-2-2*e ∧
  δ + pen + lam*a*zeroCost η q a ≤
    a*min (vacant e η q) (lowF e η - ℓ) + (1-a)*min (vacant e η q) (lowF e η)

variable {a ℓ lam e δ η q d pen ℓ' lam' e' : ℝ}

theorem quote_test (h : quotePass a ℓ' lam' e' δ η q d pen)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hl : ℓ ≤ ℓ') (hs : lam ≤ lam') (he : e ≤ e')
    (hp : Params η q) (hη : η ≤ 4/5) (hd : 0 < d) (hn : 0 ≤ pen)
    (hf : η^4 * (81/500)^2 * (4/3) ≤ 2*d*pen) :
    Test a ℓ lam e δ (81/500) η q d pen := by
  have hr : roundRoot ≤ Real.sqrt 2 := root_two_lower
  have hz : 0 ≤ zeroCost η q a := by unfold zeroCost F2; positivity
  have hi : 0 ≤ incCost η q a := by unfold incCost; have := F2_nn η q; positivity
  have hb := mul_le_mul_of_nonneg_right hs hi
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨hp,hη,hd,hn,hf,?_,?_,?_⟩
  · unfold budget slope
    linarith only [hr,hl,hb,h1,mul_le_mul_of_nonneg_right he (F2_nn η q)]
  · unfold rising budget
    linarith only [hr,hl,hb,he,h2]
  have hv : vacant e' η q ≤ vacant e η q := by
    unfold vacant
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right he (sq_nonneg _)) _
  have hu : lowF e' η ≤ filled e η := by
    unfold lowF lowC filled baseC
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ 1+η by linarith [hp.eta]),
      mul_le_mul_of_nonneg_right he (show 0 ≤ 2+(1+η)^2 by positivity)]
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs ha) hz
  exact (add_le_add le_rfl hm).trans (h3.trans (add_le_add
    (mul_le_mul_of_nonneg_left (min_le_min hv (sub_le_sub hu hl)) ha)
    (mul_le_mul_of_nonneg_left (min_le_min hv hu) (sub_nonneg.mpr ha'))))

def edgeMax : ℝ := 3233/100000
/-- Keep a strictly positive energy at the isolated auxiliary site after completing the square. -/
def padRate : ℝ := 398/1000 - Refined.u
def lowerSlope (r j : ℝ) := 2-398/1000-3/2*r*(6-j)
def face (k j : ℝ) :=
  j*Refined.cP - Refined.tax*(6-j) + (k-j)*(Refined.D+2*Refined.tax)
def oldUpper (j : ℝ) := (3/2) / (2-398/1000-3/2*edgeMax*(6-j))

theorem u_range : 0 < Refined.u ∧ Refined.u ≤ 398/1000 := by
  norm_num [Refined.u,Refined.slack,Refined.gm,Refined.ap,Refined.ah,Refined.cA,
    Refined.cP,Refined.θ,Refined.ℓ,Refined.G,Refined.p,Refined.X,Refined.Y]

theorem pad_positive : 0 < padRate := by
  norm_num [padRate,Refined.u,Refined.slack,Refined.gm,Refined.ap,Refined.ah,Refined.cA,
    Refined.cP,Refined.θ,Refined.ℓ,Refined.G,Refined.p,Refined.X,Refined.Y]

theorem edgeMax_pos : 0 < edgeMax := by norm_num [edgeMax]
theorem edge_bound {g : ℝ} (h : Refined.gm ≤ g) : 0 < g⁻¹ ∧ g⁻¹ ≤ edgeMax := by
  have hg := Refined.gm_pos.trans_le h
  exact ⟨by positivity,(one_div_le_one_div_of_le Refined.gm_pos h |>.trans
    (show 1/Refined.gm ≤ edgeMax by norm_num [Refined.gm,edgeMax])) |>.trans'
    (by rw [one_div] : g⁻¹ ≤ 1/g)⟩

theorem test_zero (ha : 0 ≤ a) (ha' : a ≤ 1) (he : e ≤ 49/2000) (hd : δ ≤ 3901/1000) :
    Test a 0 0 e δ (81/500) (2/5) (3/5) (3/2) (3/10000) := by
  apply quote_test (ℓ' := 0) (lam' := 0) _ ha ha' le_rfl le_rfl he
  · constructor <;> norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  norm_num [quotePass,roundRoot,F2,lowF,lowC,vacant,min_def]
  linarith

/-- Trial coefficient chosen separately for two boundary cases of the release count. -/
def shape (k j : ℝ) : ℝ :=
  if j = k then 2/5 else if k = 6 ∧ j = 5 then 478/1000 else 457/1000

def checkFace (k j : ℝ) := quotePass (j/k) (oldUpper j) (oldUpper j*k*edgeMax^2)
  (face k j*edgeMax^2) (face k j/k) (2/5) (shape k j) (7/20) (13/10000)

theorem face_six_five : checkFace 6 5 := by
  norm_num [checkFace,shape,quotePass,oldUpper,face,Refined.cP,Refined.D,Refined.tax,edgeMax,
    roundRoot,F2,incCost,zeroCost,vacant,lowF,lowC,min_def]

end Mott.Gas
