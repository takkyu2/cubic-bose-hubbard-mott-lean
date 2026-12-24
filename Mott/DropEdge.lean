module

public import Mott.Lattice

/-! The auxiliary matrix is mild at every stage of release. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {x i j : Site L} {O C A P : Finset (Site L)} {r g : ℝ}

theorem all_six {f : Site L → ℝ} (hr : 0 ≤ r)
    (h : ∀ j ∈ away i, f j ≤ r * edge i j) :
    ∑ j ∈ away i, f j ≤ 6*r := by
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,mul_comm (6:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hr
  rw [← edges_all i]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => edge_nn i j)

theorem bed_mild (hr : 0 ≤ r) (hr' : r ≤ edgeMax)
    (ho : O ⊆ C) (hd : Disjoint C P) (hx : x ∉ C) (hp : x ∉ P) :
    Mild (bed r O C P x) (nbr x C) := by
  have hi := bed_isolated r ho hx hp
  constructor
  · exact bed_sym _ _ _ _ _
  · intro i j h
    rw [bed_off _ h]; exact (wire_bounds hr O C P i j).1
  · intro i
    by_cases hh : i = x
    · rw [hh,hi.diag]
      linarith only [pad_positive,u_range.1]
    simp only [bed,grid,of_apply,and_self,ite_eq_right hh,ite_true]
    split_ifs <;> linarith only [pSlope_ge hr' i O,u_range.1]
  · intro i h
    have hc := (mem_filter.mp h).1
    have hi : i ≠ x := by rintro rfl; contradiction
    simp [bed,grid,hi,hc]
  · intro i
    apply le_trans (b := 6 * (3/2*r))
    · apply all_six (by positivity)
      intro j h
      rw [bed_off x (mem_away.mp h).symm]; exact (wire_bounds hr O C P i j).2
    unfold edgeMax at hr'; linarith
  · intro i h
    by_cases hh : i = x
    · subst i
      rw [sum_eq_zero (fun j hj => by rw [hi.off j (mem_away.mp hj).symm,zero_mul])]
      norm_num
    have hc : i ∈ C := by
      by_contra hc
      simp only [bed,grid,of_apply,and_self,ite_eq_right hh,ite_true,ite_eq_right hc] at h
      split at h <;> linarith only [pSlope_ge hr' i O,h]
    apply le_trans (all_six hr (fun j hj => bed_weight hr hr' hd hp hc (mem_away.mp hj).symm))
    unfold edgeMax at hr'; linarith
  intro i h
  obtain ⟨hc,he⟩ := mem_filter.mp h
  apply le_trans (b := 5*r)
  · apply skip_edge hr _ he
    · rw [bed_sym _ _ _ _ _ i x,hi.off i (by rintro rfl; simp at he),zero_mul]
    exact fun j hj => bed_weight hr hr' hd hp hc (mem_away.mp hj).symm
  unfold edgeMax at hr'; linarith

end Mott.Gas
