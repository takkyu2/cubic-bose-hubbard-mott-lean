module

public import Mott.SiteRelease

/-! Control of the Schur correction, with weighted rows only at possible density maxima. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Refined

/-- Bounds before adding the rank-one correction on the initially ordinary neighbor subset `O`. -/
structure Mild (T : Rates L) (S : Finset (Site L)) : Prop where
  sym : ∀ i j, T i j = T j i
  nn : ∀ i j, i ≠ j → 0 ≤ T i j
  diag : ∀ i, T i i ≤ u
  active : ∀ i ∈ S, T i i = u
  raw : ∀ i, ∑ j ∈ away i, T i j ≤ 1/3
  row : ∀ i, -1 < T i i → ∑ j ∈ away i, T i j * atten T j ≤ 195/1000
  localRow : ∀ i ∈ S, ∑ j ∈ away i, T i j * atten T j ≤ 81/500

variable {T : Rates L} {S P : Finset (Site L)} {t lam : ℝ}

theorem Mild.regular (h : Mild T S) : Regular T := by
  refine ⟨h.sym,h.nn,fun i => ?_,fun i => ?_,fun i hi => ?_⟩
  · linarith only [h.diag i,u_range.2]
  · linarith only [h.raw i]
  linarith only [h.row i hi]

theorem Mild.weights (h : Mild T S) (hp : P ⊆ S) (ha : 0 ≤ lam) (t : ℝ) :
    atten (bump T P t lam) = atten T := by
  funext i
  by_cases hi : i ∈ P
  · have ht : -1 < T i i := by linarith only [u_range.1,h.active i (hp hi)]
    have hb : -1 < T i i + lam*t^2 := by linarith only [ht,mul_nonneg ha (sq_nonneg t)]
    simp [atten,bump,hi,not_le.mpr ht,not_le.mpr hb]
  simp [atten,bump,hi]

theorem bump_row (T : Rates L) (i : Site L) (w : Site L → ℝ)
    (ha : 0 ≤ lam) (hl : lam*t^2*P.card ≤ 12/1000)
    (hw' : ∀ j, w j ≤ 1) :
    ∑ j ∈ away i, bump T P t lam i j * w j ≤
      (∑ j ∈ away i, T i j * w j) + 12/1000 := by
  simp only [bump,of_apply,add_mul,sum_add_distrib]
  refine add_le_add le_rfl (le_trans ?_ hl)
  have ht := mul_nonneg ha (sq_nonneg t)
  calc
    _ ≤ ∑ j ∈ away i, if j ∈ P then lam*t^2 else 0 := by
      refine sum_le_sum fun j _ => ?_
      split_ifs with h h' h'
      · exact mul_le_of_le_one_right ht (hw' j)
      · exact (h' h.2).elim
      · simpa using ht
      simp
    _ ≤ ∑ j, if j ∈ P then lam*t^2 else 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; split <;> positivity)
    _ = _ := by simp [mul_comm]

theorem Mild.bump_regular (h : Mild T S) (hp : P ⊆ S)
    (ha : 0 ≤ lam) (hl : lam*t^2*P.card ≤ 12/1000) : Regular (bump T P t lam) := by
  have ht := mul_nonneg ha (sq_nonneg t)
  constructor
  · intro i j; simp only [bump,of_apply,h.sym i j,and_comm]
  · intro i j hi
    simp only [bump,of_apply]
    exact add_nonneg (h.nn _ _ hi) (by split <;> positivity)
  · intro i
    simp only [bump,of_apply,and_self]
    split
    · next hi =>
      have hn : (1:ℝ) ≤ P.card := by exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨i,hi⟩)
      linarith only [hl,le_mul_of_one_le_right ht hn,h.diag i,u_range.2]
    linarith only [h.diag i,u_range.2]
  · intro i
    have he := bump_row T i (fun _ => 1) ha hl (fun _ => le_rfl)
    simp only [mul_one] at he
    linarith only [he,h.raw i]
  intro i hi
  have ho : -1 < T i i := by
    by_cases hI : i ∈ P
    · linarith only [h.active i (hp hI),u_range.1]
    simpa [bump,hI] using hi
  rw [h.weights hp ha t]
  exact (bump_row T i _ ha hl (atten_le T)).trans (by linarith only [h.row i ho])

end Mott.Gas
