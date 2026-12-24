module

public import Mott.FullGas

/-! Removing particle-particle bonds costs at most the exact degree correction, also for parallel edges. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {x i j : Site L} {O C A P : Finset (Site L)} {r g : ℝ}

open Refined

def base (O P : Finset (Site L)) (i : Site L) :=
  if i ∈ O then u else if i ∈ P then u-2 else -1

def stepScale (O P : Finset (Site L)) (i : Site L) : ℝ :=
  if i ∈ O then 1 else if i ∈ P then boost else 0

theorem wire_adjust (hd : Disjoint O P) (i j : Site L) (r : ℝ) :
    wire r O O P i j = r*(edge i j * (stepScale O P i * stepScale O P j)) -
      (3/2*r) * (if i ∈ P ∧ j ∈ P then edge i j else 0) := by
  have hb : boost*boost = 3/2 := by rw [← sq,boost_sq]
  by_cases hi : i ∈ O
  · have hip := disjoint_left.mp hd hi
    by_cases hj : j ∈ O <;> by_cases hjp : j ∈ P <;>
      simp [wire,stepScale,hi,hip,hj,hjp]; ring
  by_cases hj : j ∈ O
  · have hjp := disjoint_left.mp hd hj
    by_cases hip : i ∈ P <;> simp [wire,stepScale,hi,hip,hj,hjp]; ring
  by_cases hip : i ∈ P <;> by_cases hjp : j ∈ P <;>
    simp [wire,stepScale,hi,hip,hj,hjp,hb]; ring

theorem grid_adjust (hd : Disjoint O P) (i j : Site L) (r : ℝ) :
    grid r O O P i j =
      (if i = j then base O P i else 0) +
      r * (edge i j * (stepScale O P i * stepScale O P j)) +
      (3/2*r) * ((if i = j ∧ i ∈ P then 6-arc i O else 0) -
        (if i ∈ P ∧ j ∈ P then edge i j else 0)) := by
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ O
    · simp [grid,hi,disjoint_left.mp hd hi,base]
    by_cases hp : i ∈ P <;> simp [grid,base,hi,hp,pSlope,lowerSlope,padRate]; ring
  rw [grid_off h,wire_adjust hd]
  simp [h]; ring

theorem corr_mean (v : Vec L) (i j : Site L) :
    corr v i j ≤ (corr v i i + corr v j j)/2 := by
  have h := pos (b i v - b j v)
  simp only [map_sub,LinearMap.sub_apply,ip_comm (b j v) (b i v)] at h
  unfold corr; linarith

theorem inside (hd : Disjoint O P) (v : Vec L) :
    ∑ i ∈ P, ∑ j ∈ P, edge i j * corr v i j ≤
      ∑ i ∈ P, (6-arc i O)*corr v i i := by
  have hw (i : Site L) : arc i P ≤ 6-arc i O := by
    have he := links_union_right {i} O P hd
    simp only [links,sum_singleton] at he
    linarith only [he,arc_le i (O ∪ P)]
  have he : (∑ i ∈ P, ∑ j ∈ P, edge i j * corr v j j) =
      ∑ i ∈ P, ∑ j ∈ P, edge i j * corr v i i := by
    rw [sum_comm]; exact sum_congr rfl fun i _ =>
      sum_congr rfl fun j _ => by rw [edge_sym j i]
  calc
    _ ≤ ∑ i ∈ P, ∑ j ∈ P, edge i j * ((corr v i i + corr v j j)/2) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (corr_mean v i j) (edge_nn i j)
    _ = ∑ i ∈ P, arc i P * corr v i i := by
      simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,he]
      simp only [← sum_mul,sum_edge]; ring
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (corr_nn v i)

end Mott.Gas
