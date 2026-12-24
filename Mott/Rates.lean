module

public import Mott.Switch

/-! Local edge accounting, rate-balance inequalities (`R7`), and strict rational interpolation across the chemical-potential strip (`R8_rates`). -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Refined

def gm : ℝ := 1547/50
def G : ℝ := 321054/10000
def G₁ : ℝ := 323/10
def θ : ℝ := 13/250
def ℓ : ℝ := 237/250
def X : ℝ := 1000/49
def Y : ℝ := 1500/103
def γ : ℝ := 4991/5000
def β : ℝ := 2461/2500
def p : ℝ := 1191/2000
def cA : ℝ := 3901/1000
def cP : ℝ := 28784/10000
def D : ℝ := 35023/10000
def tax : ℝ := 68/10000
def ap : ℝ := 6*cP
def ah : ℝ := 6*cA
def slack : ℝ := gm + (ap+ah)/gm - ℓ*G - θ*(X+Y)
def u : ℝ := (ℓ*(1-p)*G+θ*Y+slack/2-ah/gm)/gm

theorem gm_pos : 0 < gm := by norm_num [gm]
theorem theta_split : ℓ + θ = 1 := by norm_num [θ,ℓ]

theorem R7 :
    6*(2/X+1/Y) = 1 ∧ Y < X ∧ 0 < Y ∧ 0 < θ ∧ θ < 1 ∧
    cA/gm ≤ θ*Y/6 ∧ (2*cP-D)/gm ≤ θ*X/Y ∧ (cP+tax)/gm ≤ θ*(X+6)/12 ∧
    0 < D ∧ D ≤ 2*cP ∧ cP ≤ cA ∧ 0 < β ∧ β ≤ 1 ∧
    0 < γ ∧ γ < 1 ∧ 0 < p ∧ p < 1 ∧ 0 < u ∧ u < 1 ∧
    4/15625 ≤ slack ∧ gm*(1-u)+ap/gm = ℓ*p*G+θ*X+slack/2 ∧
    gm*u+ah/gm = ℓ*(1-p)*G+θ*Y+slack/2 ∧
    14939/40000 ≤ min (1-u-ap/gm^2) (u-ah/gm^2) ∧
    γ*(ℓ*G+slack/4) ≤ gm-ap/gm := by
  norm_num [u,slack,ap,ah,θ,ℓ,gm,G,p,cP,cA,X,Y,γ,β,D,tax,le_min_iff]

theorem R7_power : (3/4:ℝ)^13 ≤ β^237 := by norm_num [β]

theorem adj_bounds {g : ℝ} (hg : gm ≤ g) :
    cA/g ≤ θ*Y/6 ∧ (2*cP-D)/g ≤ θ*X/Y ∧ (cP+tax)/g ≤ θ*(X+6)/12 := by
  have h (a b : ℝ) (ha : 0 ≤ a) (hb : a/gm ≤ b) : a/g ≤ b :=
    (div_le_div_of_nonneg_left ha gm_pos hg).trans hb
  exact ⟨h _ _ (by norm_num [cA]) (by norm_num [cA,Y,gm,θ]),
    h _ _ (by norm_num [cP,D]) (by norm_num [cP,D,gm,θ,X,Y]),
    h _ _ (by norm_num [cP,tax]) (by norm_num [cP,tax,gm,θ,X])⟩

theorem edge_bookkeeping (BA BP AA AP PP : ℝ) :
    cA*(BA+AA) + (cA-tax)*AP + cP*BP + D*PP =
      cA*(BA+2*AA+AP) + cP*(BP+2*PP+AP) -
      (cA*AA + (2*cP-D)*PP + (cP+tax)*AP) := by ring

theorem release_sum (BA BP AA AP PP : ℝ) :
    cA*(BA+AA+AP) + cP*BP - tax*(2*PP+AP) + (D+2*tax)*PP =
      cA*(BA+AA) + (cA-tax)*AP + cP*BP + D*PP := by ring

theorem slot_cost (k k₀ : ℝ) (hk : 0 < k₀) :
    k₀*(cP-tax*(6-k₀)/k₀) + (k-k₀)*(D+2*tax) =
      k₀*cP - tax*(6-k₀) + (k-k₀)*(D+2*tax) := by field_simp

/-- Rational endpoint mixing parameters inside the chemical-potential strip at `g = 1547 / 50`. -/
def blend : ℝ := 173/125000
def mix (x y : ℝ) : ℝ := (1-blend)*x + blend*y
def total : ℝ := mix G G₁
def xlo : ℝ := mix (5935/10000*G) (577/1000*G₁)
def xhi : ℝ := mix (5975/10000*G) (615/1000*G₁)
def excess : ℝ := gm+(ap+ah)/gm-θ*(X+Y)-ℓ*total
def left (g : ℝ) : ℝ := θ*Y + ℓ*(total-xhi)-ah/gm+excess/2 + u*(g-gm)
def right (g : ℝ) : ℝ := θ*Y + ℓ*(total-xlo)-ah/gm+excess/2 + u*(g-gm)

theorem R8_width (g : ℝ) : 123181/10^6 < right g - left g := by
  rw [right,left,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  norm_num [total,xhi,xlo,mix,blend,ℓ,G,G₁,θ,Y,ah,cA,gm]

theorem interior_shift :
    0 < blend ∧ blend < 1 ∧ xlo < xhi ∧ 0 < xlo ∧ xhi < total ∧
    9/10^8 < excess ∧ 0 < left gm ∧ left gm < u*gm ∧
    u*gm < right gm ∧ right gm < gm ∧
    γ*ℓ*total + 1/5000 < gm-ap/gm := by
  norm_num [left,right,xlo,xhi,excess,total,mix,blend,u,slack,p,ℓ,G,G₁,
    X,Y,ap,ah,θ,gm,cP,cA,γ]

theorem R8_interior {g : ℝ} (hg : gm ≤ g) :
    0 < left g ∧ left g < u*g ∧ u*g < right g ∧ right g < g := by
  obtain ⟨_,_,_,_,_,_,ha,hb,hc,hd,_⟩ := interior_shift
  have hu : 0 < u ∧ u < 1 := by
    norm_num [u,slack,p,ℓ,G,X,Y,ap,ah,θ,gm,cP,cA]
  unfold left right at *
  constructor
  · linarith only [ha,mul_nonneg hu.1.le (sub_nonneg.mpr hg)]
  refine ⟨by linarith only [hb],by linarith only [hc],?_⟩
  linarith only [hd,mul_nonneg (sub_nonneg.mpr hu.2.le) (sub_nonneg.mpr hg)]

theorem endpoint_gain {a b g : ℝ} (ha : 0 < a)
    (hc : b/gm^2 ≤ a) (hg : gm ≤ g) : a*gm + b/gm ≤ a*g + b/g := by
  have hm := gm_pos
  have hp := hm.trans_le hg
  have h1 := (div_le_iff₀ (by positivity : (0:ℝ) < gm^2)).mp hc
  have h2 : b ≤ a*gm*g := h1.trans (by
    rw [sq,← mul_assoc]; exact mul_le_mul_of_nonneg_left hg (by positivity))
  have hx := mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr h2)
  field_simp
  linarith only [hx]

theorem R8_rates {g m : ℝ} (hg : gm ≤ g) (hml : left g ≤ m) (hmr : m ≤ right g) :
    ∃ d ∈ Set.Icc xlo xhi,
      θ*X + ℓ*d + 4/10^8 ≤ g-m+ap/g ∧
      θ*Y + ℓ*(total-d) + 4/10^8 ≤ m+ah/g ∧
      γ*ℓ*total + 1/5000 ≤ g-ap/g := by
  have hl : 0 < ℓ := by norm_num [ℓ]
  have hwidth : right g - left g = ℓ*(xhi-xlo) := by unfold right left; ring
  let d := xhi - (m-left g)/ℓ
  have hd : ℓ*d = ℓ*xhi - (m-left g) := by unfold d; field_simp
  have h1 : xlo ≤ d :=
    (mul_le_mul_iff_right₀ hl).mp (by linarith only [hd,hwidth,hmr])
  have h2 : d ≤ xhi := sub_le_self _ (div_nonneg (sub_nonneg.mpr hml) hl.le)
  have h3 := endpoint_gain (a := 1-u) (b := ap) (by
    norm_num [u,slack,p,ℓ,G,X,Y,ap,ah,θ,gm,cP,cA])
    (by norm_num [u,slack,p,ℓ,G,X,Y,ap,ah,θ,gm,cP,cA]) hg
  have h4 := endpoint_gain (a := u) (b := ah) (by
    norm_num [u,slack,p,ℓ,G,X,Y,ap,ah,θ,gm,cP,cA])
    (by norm_num [u,slack,p,ℓ,G,X,Y,ap,ah,θ,gm,cP,cA]) hg
  obtain ⟨_,_,_,_,_,hs,_,_,_,_,hw⟩ := interior_shift
  have hx : excess = gm+ap/gm+ah/gm-θ*(X+Y)-ℓ*total := by unfold excess; ring
  refine ⟨d,⟨h1,h2⟩,?_,?_,?_⟩
  · unfold left at hd
    linarith only [hd,h3,hx,hs]
  · unfold left at hd
    linarith only [hd,h4,hs]
  exact hw.le.trans (sub_le_sub hg (div_le_div_of_nonneg_left
    (by norm_num [ap,cP]) gm_pos hg))

end Mott.Refined
