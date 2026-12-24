module

public import Mott.Payoff

/-! Telescope the stage bounds by releasing all particles first and then all holes. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {x i j : Site L} {O C A P : Finset (Site L)} {r g : ℝ}

theorem free_insert (hx : x ∉ A) : insert x (insert x A)ᶜ = Aᶜ := by
  ext y
  by_cases hy : y = x <;> simp [hy,hx]

theorem arc_without (x : Site L) (A : Finset (Site L)) :
    arc x (insert x A)ᶜ = arc x Aᶜ := by
  rw [arc_free,arc_free]
  by_cases hx : x ∈ A
  · rw [insert_eq_of_mem hx]
  rw [← sum_edge,← sum_edge,sum_insert hx,edge_self,zero_add]

theorem all_holes (hr : 0 ≤ r) (hr' : r ≤ edgeMax)
    (h : stage r O univ ∅ g) (ho : O ⊆ Aᶜ) :
    stage r O Aᶜ ∅ (g + hPrice A * r^2) := by
  induction A using Finset.induction_on with
  | empty => simpa [hPrice,links] using h
  | @insert x A hx ih =>
    have he : O ⊆ Aᶜ := ho.trans (compl_le_compl (subset_insert _ _))
    have hi := ih he
    rw [← free_insert hx] at hi
    have hq := unlock false hr hr' ho (disjoint_empty_right _) (by simp) (by simp) hi
    rw [arc_without] at hq
    rw [hPrice_insert hx O,add_mul,← add_assoc]
    exact hq

theorem all_particles (hr : 0 ≤ r) (hr' : r ≤ edgeMax)
    (h : stage r O univ ∅ g) (hd : Disjoint A P) (ho : O ⊆ (A ∪ P)ᶜ) :
    stage r O (A ∪ P)ᶜ P (g + (hPrice A + pPrice O A P)*r^2) := by
  induction P using Finset.induction_on with
  | empty =>
    rw [union_empty] at ho
    simpa [pPrice,links] using all_holes hr hr' h ho
  | @insert x P hx ih =>
    rw [union_insert] at ho ⊢
    obtain ⟨ha,hp⟩ := disjoint_insert_right.mp hd
    have hx' : x ∉ A ∪ P := by simp [ha,hx]
    have he : O ⊆ (A ∪ P)ᶜ := ho.trans (compl_le_compl (subset_insert _ _))
    have hi := ih hp he
    rw [← free_insert hx'] at hi
    have hdis : Disjoint (insert x (A ∪ P))ᶜ P := by
      exact disjoint_left.mpr fun i hi hP =>
        (mem_compl.mp hi) (mem_insert_of_mem (mem_union_right _ hP))
    have hq := unlock true hr hr' ho hdis (by simp) hx hi
    rw [arc_without] at hq
    rw [pPrice_insert hp hx O,← add_assoc,add_mul _ (earn _ _ _),← add_assoc]
    exact hq

theorem all_sites (hr : 0 ≤ r) (hr' : r ≤ edgeMax)
    (hd : Disjoint A P) (h : stage r (A ∪ P)ᶜ univ ∅ g) :
    stage r (A ∪ P)ᶜ (A ∪ P)ᶜ P
      (g + (Refined.ah*A.card+Refined.ap*P.card-loss A P)*r^2) := by
  rw [← total_price hd]
  exact all_particles hr hr' h hd (Subset.refl _)

end Mott.Gas
