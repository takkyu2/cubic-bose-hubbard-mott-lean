module

public import Mott.Incidence

/-! Local pair interactions dominate the background shift, the open rate, and the charge test at each cut. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ} {z : Bool}

open Walk Walk.Advance Switching

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ} {w : Wiring V} {p : V} {x : Route L n}

def twins (f : Site L → ℕ) := ∑ c, chooseTwo (f c)

theorem twins_occ (m : Fock L N) : twins (occ m) = pairs m := by
  rw [pairs,twins,sum_div]; rfl

def surcharge (P : Finset (Site L)) (m : Fock L N) (c : Site L) :=
  if c ∈ P then (occ m c:ℝ)-1 else 0

theorem surcharge_sum (P : Finset (Site L)) (m : Fock L N) :
    ∑ c, surcharge P m c = ∑ c ∈ P, ((occ m c:ℝ)-1) := by
  simp [surcharge]

namespace Ribbon

variable (R : Ribbon D p w x)


theorem local_cost (r : D.Runs h) (t : ℕ) {m : Fock L N} (hm : occ m = D.back p w t)
    (c : Site L) :
    chooseTwo (occ m c) + surcharge (particles x (R.cut t)) m c +
      (pile x (R.cut t) c : ℝ) + chooseTwo (pile x (R.cut t) c) ≤ chooseTwo (h t c) := by
  by_cases ha : c ∈ holes x (R.cut t)
  · have hp := disjoint_left.mp (apart _ _ (R.ok r t)) ha
    obtain ⟨hz,ho,he⟩ := R.frozen r _ _ ha
    norm_num [surcharge,hp,hm,hz,ho,he,chooseTwo]
  have he := R.recombine r t c
  rw [ite_eq_right ha,Nat.add_zero,← hm] at he
  rw [he,surcharge]
  split
  next hp =>
    have hp' : (1:ℝ) ≤ pile x (R.cut t) c := by
      exact_mod_cast (show 1 ≤ pile x (R.cut t) c from (pile_pos _ _ _).mpr hp)
    have hm' : (1:ℝ) ≤ occ m c := by exact_mod_cast (R.valid r t hm).2 c hp
    simp only [chooseTwo,Nat.cast_add]
    nlinarith
  next hp =>
    have hz : pile x (R.cut t) c = 0 := Nat.eq_zero_of_not_pos (mt (pile_pos _ _ _).mp hp)
    simp [hz,chooseTwo]

theorem cut_cost (r : D.Runs h) (t : ℕ) {m : Fock L N} (hm : occ m = D.back p w t) :
    pairs m + (∑ c ∈ particles x (R.cut t), ((occ m c:ℝ)-1)) +
      ((up (R.cut t)).card:ℝ) + overlap x (R.cut t) ≤ twins (h t) := by
  have hq := sum_le_sum (s := univ) fun c _ => R.local_cost r t hm c
  simp only [sum_add_distrib,surcharge_sum,← Nat.cast_sum,pile_sum] at hq
  rw [overlap_eq,← twins_occ]
  exact hq

end Ribbon

/-- Interaction and chemical energy, in units of the hopping, at a cut
with the particle-number excess q. -/
def physicalCut (g μ E₀ ε τ q : ℝ) (u : Site L → ℕ) :=
  g * twins u - E₀ - μ*q + if q = 0 then ε else τ

def imbalance (S : Done n) : ℝ := (up S).card - ((down S).card:ℝ)

@[simp] theorem imbalance_empty : imbalance (n := n) ∅ = 0 := by simp [imbalance,up,down]

@[simp] theorem imbalance_full : imbalance (n := n) univ = 0 := by simp [imbalance,up,down]

open Refined

namespace Ribbon

variable (R : Ribbon D p w x)

theorem source_bound (r : D.Runs h) (t : ℕ) {m : Fock L N} (hm : occ m = D.back p w t)
    {g μ ε τ : ℝ} {a : Costs} (f : Covered z g μ a) (hε : 0 < ε) (hτ : 0 < τ) :
    source z g ε a x (R.cut t) m ≤
      physicalCut g μ (E L N g) ε τ (imbalance (R.cut t)) (h t) := by
  have he := mul_le_mul_of_nonneg_left (R.cut_cost r t hm) f.pos.le
  rw [source,physicalCut]
  split
  next hv =>
    rcases hv with hv|hv
    · simp [hv,particles,up,overlap,denom] at he ⊢
      linarith
    simp [hv,particles,up,overlap,denom] at he ⊢
    linarith
  have hx : (∑ c ∈ keep z (particles x (R.cut t)), ((occ m c:ℝ)-1)) ≤
      ∑ c ∈ particles x (R.cut t), ((occ m c:ℝ)-1) := by
    apply sum_le_sum_of_subset_of_nonneg (by cases z <;> simp [keep])
    intro c hc _
    exact sub_nonneg.mpr (by exact_mod_cast (R.valid r t hm).2 c hc)
  have hq := mul_le_mul_of_nonneg_left hx f.pos.le
  have hc := f.rate x _ (R.ok r t)
  rw [ite_eq_left (R.ok r t),energy,ite_eq_left (keep_admissible z (R.valid r t hm)),diag,imbalance]
  unfold extra at hc
  split <;> linarith only [hc,he,hq,hε,hτ]

end Ribbon

end Mott.Bath
