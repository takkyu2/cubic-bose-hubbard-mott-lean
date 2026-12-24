module

public import Mott.Costs
public import Mott.Rates

/-! Endpoint windows suffice throughout the full closed chemical-potential strip. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Refined

open Walk Kernel

def farLow : Rates := ⟨5770,9982,9844,true,by decide,by decide,by decide⟩
def farHigh : Rates := ⟨6150,9982,9844,true,by decide,by decide,by decide⟩

/-- Four finite-window endpoint certificates on unbounded-length time-ordered return words. -/
structure Windows : Prop where
  low : Certified lower G
  high : Certified upper G
  wideLow : Certified farLow G₁
  wideHigh : Certified farHigh G₁

def mp : Pair :=
  ⟨1-blend,blend,(sub_nonneg.mpr interior_shift.2.1.le),interior_shift.1.le,sub_add_cancel _ _⟩

def baseLo := (Costs.standard lower (show 0 < G by norm_num [G])).interpolate
  (Costs.standard farLow (show 0 < G₁ by norm_num [G₁])) mp
def baseHi := (Costs.standard upper (show 0 < G by norm_num [G])).interpolate
  (Costs.standard farHigh (show 0 < G₁ by norm_num [G₁])) mp

theorem cost_data : baseLo.xp = xlo ∧ baseHi.xp = xhi ∧
    baseLo.xm = total-xlo ∧ baseHi.xm = total-xhi ∧
    baseLo.both = γ*total ∧ baseHi.both = γ*total := by
  norm_num [baseLo,baseHi,Costs.standard,Costs.interpolate,mp,Pair.mix,mix,lower,upper,
    farLow,farHigh,blend,G,G₁,γ,xlo,xhi,total]

theorem Windows.base (hw : Windows) :
    ∃ K, 1 ≤ K ∧ Ceiling (baseLo.expense lower) K ∧ Ceiling (baseHi.expense lower) K := by
  obtain ⟨k₁,h₁⟩ := hw.low.ceiling (by decide) (by norm_num [G])
  obtain ⟨k₂,h₂⟩ := hw.high.ceiling (by decide) (by norm_num [G])
  obtain ⟨k₃,h₃⟩ := hw.wideLow.ceiling (by decide) (by norm_num [G₁])
  obtain ⟨k₄,h₄⟩ := hw.wideHigh.ceiling (by decide) (by norm_num [G₁])
  let K := max 1 (max (max k₁ k₂) (max k₃ k₄))
  refine ⟨K,le_max_left _ _,?_,?_⟩
  · apply Ceiling.interpolate
    · exact Ceiling.of_mass (by decide) rfl rfl _ (h₁.mono (by unfold K; simp [le_max_iff]))
    exact Ceiling.of_mass (by decide) rfl rfl _ (h₃.mono (by unfold K; simp [le_max_iff]))
  apply Ceiling.interpolate
  · exact Ceiling.of_mass (by decide) rfl rfl _ (h₂.mono (by unfold K; simp [le_max_iff]))
  exact Ceiling.of_mass (by decide) rfl rfl _ (h₄.mono (by unfold K; simp [le_max_iff]))

theorem Windows.interval (hw : Windows) :
    ∃ K, 1 ≤ K ∧ ∀ d ∈ Set.Icc xlo xhi, ∃ a : Costs, a.xp = d ∧ a.xm = total-d ∧
      a.both = γ*total ∧ Ceiling (a.expense lower) K := by
  obtain ⟨K,hk,hl,hh⟩ := hw.base
  refine ⟨K,hk,?_⟩
  rintro d ⟨hd,hD⟩
  obtain ⟨t,ht⟩ := Pair.inside hd hD
  obtain ⟨hp,hq,hm,hn,hb,hc⟩ := cost_data
  refine ⟨baseLo.interpolate baseHi t,?_,?_,?_,hl.interpolate hh t⟩
  · simp only [Costs.interpolate,hp,hq,ht]
  · simp only [Costs.interpolate,hm,hn,← ht]
    have he := t.mix_diag total
    unfold Pair.mix at *
    linarith only [he]
  simp only [Costs.interpolate,hb,hc,Pair.mix_diag]

theorem Windows.chemical (hw : Windows) :
    ∃ K, 1 ≤ K ∧ ∀ g ≥ gm, ∀ m ∈ Set.Icc (left g) (right g), ∃ a : Costs,
      θ*X + ℓ*a.xp + 4/10^8 ≤ g-m+ap/g ∧
      θ*Y + ℓ*a.xm + 4/10^8 ≤ m+ah/g ∧
      ℓ*a.both + 1/5000 ≤ g-ap/g ∧ a.xp ≤ 33 ∧ a.xm ≤ 33 ∧ a.both ≤ 33 ∧
      Ceiling (a.expense lower) K := by
  obtain ⟨K,hk,h⟩ := hw.interval
  refine ⟨K,hk,?_⟩
  intro g hg m hm
  obtain ⟨d,hd,hp,hn,hb⟩ := R8_rates hg hm.1 hm.2
  obtain ⟨a,ha₁,ha₂,ha₃,ha⟩ := h d hd
  refine ⟨a,?_,?_,?_,?_,?_,?_,ha⟩
  · rwa [ha₁]
  · rwa [ha₂]
  · rw [ha₃]; linarith only [hb]
  · rw [ha₁]; exact hd.2.trans (by norm_num [xhi,mix,blend,G,G₁])
  · rw [ha₂]
    exact (sub_le_sub_left hd.1 _).trans (by norm_num [total,xlo,mix,blend,G,G₁])
  rw [ha₃]; norm_num [total,γ,mix,blend,G,G₁]

end Mott.Refined
