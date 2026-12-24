module

public import Mott.Resolvent
public import Mott.Rates

/-! Continuation at first contact. Only two regulated diagonal elements enter the pole test. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

open Refined

def corridor (L : ℕ) (g : ℝ) :=
  min (left g - addCost L (sites L-1) g) (addCost L (sites L) g - right g)

theorem continuous_corridor (L : ℕ) : Continuous (corridor L) := by
  unfold corridor left right
  fun_prop

theorem corridor_late (L : ℕ) : ∀ᶠ g in atTop, 0 < corridor L g := by
  have hu : 0 < u ∧ u < 1 := by
    norm_num [u,slack,p,ℓ,G,X,Y,ap,ah,θ,gm,cP,cA]
  have hl := (tendsto_id.atTop_mul_const hu.1).eventually
    (eventually_gt_atTop (6*((sites L-1 : ℕ) : ℝ) - left 0))
  have hr := (tendsto_id.atTop_mul_const (sub_pos.mpr hu.2)).eventually
    (eventually_gt_atTop (6*((sites L : ℝ)+1) + right 0))
  filter_upwards [hl,hr,eventually_ge_atTop (0:ℝ)] with g h1 h2 hg
  simp only [id_eq] at h1 h2
  have hlo := cheap_insert (show sites L-1 < sites L by have := sites_pos L; omega) g
  have hhi := costly_insert (L := L) (N := sites L) le_rfl hg
  rw [corridor,lt_min_iff]
  unfold left right at *
  exact ⟨by linarith only [h1,hlo],by linarith only [h2,hhi]⟩

theorem continuation (L : ℕ) (h : ∀ g, gm ≤ g → 0 ≤ corridor L g → 0 < corridor L g)
    {g : ℝ} (hg : gm ≤ g) : 0 < corridor L g := by
  by_contra! hn
  obtain ⟨G,hgG,hG⟩ := ((eventually_ge_atTop g).and (corridor_late L)).exists
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hgG (continuous_corridor L).continuousOn
    (show (0:ℝ) ∈ Set.Icc (corridor L g) (corridor L G) from ⟨hn,hG.le⟩)
  exact (h _ (hg.trans ht.1) he.ge).ne' he

theorem corridor_sectors {g : ℝ} (hg : gm ≤ g) (hh : 0 ≤ corridor L g) :
    plateau L g ((left g + right g)/2) (right g-left g) := by
  have hg' := gm_pos.trans_le hg
  rw [corridor,le_min_iff] at hh
  apply from_steps (F := fun n => E L n g)
  · intro k hk
    have h := (addCost_mono L hg').monotone (show k ≤ sites L-1 by omega)
    change addCost L k g ≤ _
    linarith only [hh.1,show addCost L k g ≤ addCost L (sites L-1) g from h]
  intro k hk
  have h := (addCost_mono L hg').monotone hk
  change _ ≤ addCost L k g
  linarith only [hh.2,show addCost L (sites L) g ≤ addCost L k g from h]

/-- Only the fixed center u*g is needed for the energy of the closed background. -/
theorem background_lower {g : ℝ} (hg : gm ≤ g) (hh : 0 ≤ corridor L g) (k : ℕ) :
    E L (sites L) g + u*g*((k:ℝ)-sites L) ≤ E L k g := by
  have hp := corridor_sectors hg hh
  have hm := R8_interior hg
  by_cases he : k = sites L
  · simp [he]
  have hs : |u*g - (left g + right g)/2| < (right g - left g)/2 := by
    rw [abs_lt]
    constructor <;> linarith only [hm.2.1,hm.2.2.1]
  linarith only [plateau_unique hp hs k he]

def PoleControl (L : ℕ) : Prop :=
  ∀ g, gm ≤ g → 0 ≤ corridor L g →
  (∃ (m : Fock L (sites L-1)) (C : ℝ), ∀ ε : ℝ, 0 < ε →
    resolvent L (sites L-1) g (E L (sites L) g - left g) ε m m ≤ C) ∧
  (∃ (m : Fock L (sites L+1)) (C : ℝ), ∀ ε : ℝ, 0 < ε →
    resolvent L (sites L+1) g (E L (sites L) g + right g) ε m m ≤ C)

theorem PoleControl.positive (h : PoleControl L) {g : ℝ} (hg : gm ≤ g) : 0 < corridor L g := by
  refine continuation L ?_ hg
  intro b hb hh
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := h b hb hh
  rw [corridor,le_min_iff,addCost,addCost,Nat.sub_add_cancel (sites_pos L)] at hh
  rw [corridor,lt_min_iff,addCost,addCost,Nat.sub_add_cancel (sites_pos L)]
  have hm' := exclude_pole (b := E L (sites L) b - left b) (by linarith only [hh.1]) hm
  have hn' := exclude_pole (b := E L (sites L) b + right b) (by linarith only [hh.2]) hn
  exact ⟨by linarith only [hm'],by linarith only [hn']⟩

theorem control_gap (h : PoleControl L) {g : ℝ} (hg : gm ≤ g) :
    123181/10^6 < charge L g ∧ plateau L g ((left g + right g)/2) (right g-left g) := by
  have hc := h.positive hg
  have hp := corridor_sectors hg hc.le
  exact ⟨(R8_width g).trans_le (plateau_charge hp),hp⟩

end Mott
