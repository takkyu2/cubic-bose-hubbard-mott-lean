module

public import Mott.Bare
public import Mott.Comparison

/-! The elementary unmarked open line excludes both charge poles by the same regulated sandwich. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Bath.Plain

open Walk Walk.Advance Kernel

variable {L n m : ℕ} {a : Costs}

variable {N : ℕ} {g μ : ℝ}

def costs (hp : 0 < g-μ) (hh : 0 < μ) : Costs :=
  ⟨g-μ,μ,0,hp,hh,le_rfl⟩

theorem covered (hp : 0 < g-μ) (hh : 0 < μ) : Covered false g μ (costs hp hh) where
  pos := by linarith
  rate x S _ := by
    change (g-μ)*(up S).card + μ*(down S).card + 0 * (overlap x S:ℝ) ≤
      extra g μ x S + bonus g ∅ ∅
    rw [extra,bonus_empty,add_zero,zero_mul,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) (Nat.cast_nonneg _))

theorem six (hp : 0 < g-μ) (hh : 0 < μ) :
    6 * unit (costs hp hh) = Mott.ratio g μ := by
  simp only [unit,costs,Mott.ratio]
  ring

/-- Both resolvents up to the possibly singular chemical potential, at
every positive middle regulator, without an estimate on any return. -/
theorem regulated (hn : N+1 = sites L) (hp : 0 < g-μ) (hh : 0 < μ)
    (hr : Mott.ratio g μ < 1)
    (hu : E L (N+1) g + μ ≤ E L (N+1+1) g) (hd : E L (N+1) g - μ ≤ E L N g)
    (x y : Site L) (t : ℝ) (ht : 0 < t) :
    let K := Mott.ratio g μ ^ distance x y * ((2/(g-μ)+1/μ)/(1-Mott.ratio g μ))
    integrated (N+1) g μ t x y ≤ K ∧ tested N g μ t x y ≤ K := by
  obtain ⟨hs,hk⟩ := full_sum (a := costs hp hh) rfl ((six hp hh).trans_lt hr) x y
  obtain ⟨w,hw⟩ := insertions hn (stable_plain _ _ _) (covered hp hh) hu hd x y hs
  rw [six] at hk
  rw [← upper_value,← lower_value]
  exact ⟨(residue_comparison g w _ (hw t ht).1).trans hk,
    (residue_comparison g w _ (hw t ht).2).trans hk⟩

theorem no_poles (hn : N+1 = sites L) (hp : 0 < g-μ) (hh : 0 < μ)
    (hr : Mott.ratio g μ < 1)
    (hu : E L (N+1) g + μ ≤ E L (N+1+1) g) (hd : E L (N+1) g - μ ≤ E L N g) :
    E L (N+1) g + μ < E L (N+1+1) g ∧ E L (N+1) g - μ < E L N g := by
  have hi := regulated hn hp hh hr hu hd 0 0
  obtain ⟨i,h1⟩ := bound_diagonal hu (create (N+1) g 0) (create_nn _ _ _)
    (by rw [create_norm,hn,rho_one]; norm_num) (fun t ht => (hi t ht).1)
  obtain ⟨j,h2⟩ := bound_diagonal hd (remove N g 0) (remove_nn _ _ _)
    (by rw [remove_norm,hn,rho_one]; norm_num) (fun t ht => (hi t ht).2)
  exact ⟨exclude_pole hu h1,exclude_pole hd h2⟩

def margin (L N : ℕ) (g μ : ℝ) := min (μ - addCost L N g) (addCost L (N+1) g - μ)

theorem strict_margin (hn : N+1 = sites L) (hp : 0 < g-μ) (hh : 0 < μ)
    (hr : Mott.ratio g μ < 1) (hc : 0 ≤ margin L N g μ) : 0 < margin L N g μ := by
  rw [margin,le_min_iff,addCost,addCost] at hc
  obtain ⟨hu,hd⟩ := no_poles hn hp hh hr (by linarith only [hc.2]) (by linarith only [hc.1])
  rw [margin,lt_min_iff,addCost,addCost]
  constructor <;> linarith only [hu,hd]

/-- Follow μ+(s-g)/2 towards the atomic limit. Both denominators increase. -/
theorem inside (hn : N+1 = sites L) (hp : 0 < g-μ) (hh : 0 < μ)
    (hr : Mott.ratio g μ < 1) : 0 < margin L N g μ := by
  let f := fun s => margin L N s (μ+(s-g)/2)
  have hf : Continuous f := by unfold f margin; fun_prop
  let G := g + 12*((N:ℝ)+2)
  have hG : g ≤ G := le_add_of_nonneg_right (by positivity)
  have hpos : 0 < f G := by
    have hlo := cheap_insert (show N < sites L by omega) G
    have hhi := costly_insert (N := N+1) hn.ge (by linarith : 0 ≤ G)
    unfold f
    rw [margin,lt_min_iff]
    simp only [Nat.cast_add,Nat.cast_one] at hhi
    unfold G at *
    constructor <;> linarith
  by_contra! hneg
  have hfg : f g ≤ 0 := by simpa [f] using hneg
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc hG hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f g) (f G) from ⟨hfg,hpos.le⟩)
  have hx : g-μ ≤ s-(μ+(s-g)/2) := by linarith only [hs.1]
  have hy : μ ≤ μ+(s-g)/2 := by linarith only [hs.1]
  have hs' : Mott.ratio s (μ+(s-g)/2) < 1 :=
    (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 12) hp hx)
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6) hh hy)).trans_lt hr
  exact (strict_margin hn (hp.trans_le hx) (hh.trans_le hy) hs' hz.ge).ne' hz

/-- Exact open chemical-potential interval for the enumeration-free plateau (`L12`), obtained by solving the one-step inequality. -/
theorem subcritical (hg : threshold < g) (hm : |μ-centre g| < width g/2) :
    0 < g-μ ∧ 0 < μ ∧ Mott.ratio g μ < 1 := by
  have hd := discriminant_pos hg
  have hw : width g ^ 2 = g^2-36*g+36 := Real.sq_sqrt hd.le
  have hg' := threshold_gt.trans hg
  have hsmall : width g < g-6 := by
    nlinarith only [hw,hg']
  rw [abs_lt] at hm
  unfold centre at hm
  have hp : 0 < g-μ := by linarith
  have hh : 0 < μ := by linarith
  refine ⟨hp,hh,?_⟩
  rw [Mott.ratio,div_add_div _ _ hp.ne' hh.ne',div_lt_iff₀ (mul_pos hp hh)]
  linarith only [hw,mul_pos (sub_pos.mpr hm.1) (sub_pos.mpr hm.2)]

theorem interior (hn : N+1 = sites L) (hg : threshold < g) :
    Interior L N g (centre g) (width g/2) := by
  have hw : 0 < width g/2 := by have := width_pos hg; positivity
  have hi (m : ℝ) (hm : centre g - width g/2 < m) (hu : m < centre g + width g/2) :
      addCost L N g < m ∧ m < addCost L (N+1) g := by
    obtain ⟨hp,hh,hr⟩ := subcritical hg (μ := m) (by rw [abs_lt]; constructor <;> linarith)
    have he := inside hn hp hh hr
    rw [margin,lt_min_iff,sub_pos,sub_pos] at he
    exact he
  refine ⟨hn,hw.le,?_,?_,by unfold centre; linarith only [threshold_gt,hg],
    by unfold centre; linarith only [threshold_gt,hg]⟩
  · by_contra! h
    obtain ⟨m,hm,hM⟩ := exists_between (show centre g-width g/2 <
        min (addCost L N g) (centre g+width g/2) by rw [lt_min_iff]; constructor <;> linarith)
    exact (not_lt.mpr (hi m hm (lt_min_iff.mp hM).2).1.le) (lt_min_iff.mp hM).1
  by_contra! h
  obtain ⟨m,hm,hM⟩ := exists_between (show max (addCost L (N+1) g) (centre g-width g/2) <
      centre g+width g/2 by rw [max_lt_iff]; constructor <;> linarith)
  exact (not_lt.mpr (hi m (max_lt_iff.mp hm).2 hM).2.le) (max_lt_iff.mp hm).1

theorem all_sectors (L : ℕ) (hg : threshold < g) :
    plateau L g (centre g) (width g) := by
  have hn := Nat.sub_add_cancel (sites_pos L)
  have h := interior hn hg
  have step := (addCost_mono L (show 0 < g by linarith only [hg,threshold_gt])).monotone
  apply from_steps (F := fun n => E L n g)
  · intro k hk
    change addCost L k g ≤ _
    apply (step (show k ≤ sites L-1 by omega)).trans
    linarith only [h.left]
  intro k hk
  change _ ≤ addCost L k g
  have he := h.right
  rw [hn] at he
  exact he.trans (step hk)

theorem L12 (L : ℕ) (hg : threshold < g) :
    0 < width g ∧ width g ≤ charge L g ∧ charge L g < neutral L g ∧
    plateau L g (centre g) (width g) :=
  ⟨width_pos hg,plateau_charge (all_sectors L hg),
    neutral_strict L (by linarith only [threshold_gt,hg]),all_sectors L hg⟩

end Mott.Bath.Plain
