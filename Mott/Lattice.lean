module

public import Mott.EdgeLabel

/-! Intermediate gas with active bonds, suppressed internal bonds, and fixed initial particle slopes (`pSlope`). -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {x i j : Site L} {O C A P : Finset (Site L)} {r g : ℝ}

def boost := Real.sqrt (3/2)

def pSlope (r j : ℝ) := lowerSlope r j + padRate

def wire (r : ℝ) (O C P : Finset (Site L)) (i j : Site L) :=
  if i ∈ C ∧ j ∈ C then r * edge i j
  else if (i ∈ P ∧ j ∈ O) ∨ (j ∈ P ∧ i ∈ O) then boost * (r * edge i j) else 0

/-- O is the initially ordinary set. C includes O and all released sites.
P describes the particles still constrained. The other sites are holes. -/
def grid (r : ℝ) (O C P : Finset (Site L)) : Rates L := Matrix.of fun i j =>
  if i = j then (if i ∈ C then Refined.u else if i ∈ P then -pSlope r (arc i O) else -1)
  else wire r O C P i j

/-- Leave the mode x isolated after removing x and all bonds touching it. -/
def bed (r : ℝ) (O C P : Finset (Site L)) (x : Site L) : Rates L :=
  Matrix.of fun i j => if i = x ∧ j = x then -padRate else grid r O C P i j

theorem boost_sq : boost^2 = 3/2 := Real.sq_sqrt (by norm_num)
theorem boost_nn : 0 ≤ boost := Real.sqrt_nonneg _
theorem boost_upper : boost ≤ 3/2 := by nlinarith [boost_sq]

theorem pSlope_ge (hr : r ≤ edgeMax) (x : Site L) (O : Finset (Site L)) :
    1 ≤ pSlope r (arc x O) := by
  unfold pSlope
  linarith only [slope_bound hr (arc_nn x O) (arc_le x O),pad_positive]

theorem grid_sym (r : ℝ) (O C P : Finset (Site L)) (i j : Site L) :
    grid r O C P i j = grid r O C P j i := by
  by_cases he : i = j
  · subst j; rfl
  simp only [grid,of_apply,ite_eq_right he,ite_eq_right (Ne.symm he),wire,edge_sym i j,and_comm,or_comm]

theorem bed_sym (r : ℝ) (O C P : Finset (Site L)) (x i j : Site L) :
    bed r O C P x i j = bed r O C P x j i := by
  simp only [bed,of_apply,grid_sym r O C P i j,and_comm]

theorem grid_off (h : i ≠ j) : grid r O C P i j = wire r O C P i j := by simp [grid,h]

theorem bed_off (x : Site L) (h : i ≠ j) : bed r O C P x i j = wire r O C P i j := by
  simp [bed,not_and.mpr (fun hi hj => h (hi.trans hj.symm) : i = x → j ≠ x),grid_off h]

theorem bed_isolated (r : ℝ) (ho : O ⊆ C) (hx : x ∉ C) (hp : x ∉ P) :
    Isolated (bed r O C P x) x := by
  refine ⟨by simp [bed],fun y h => ?_⟩
  rw [bed_off _ h]
  simp [wire,hx,hp,show x ∉ O from fun h => hx (ho h)]

theorem wire_bounds (hr : 0 ≤ r) (O C P : Finset (Site L)) (i j : Site L) :
    0 ≤ wire r O C P i j ∧ wire r O C P i j ≤ 3/2*r*edge i j := by
  have hn := mul_nonneg hr (edge_nn i j)
  rw [mul_assoc]
  unfold wire
  split
  · exact ⟨hn,le_mul_of_one_le_left hn (by norm_num)⟩
  split
  · exact ⟨mul_nonneg boost_nn hn,mul_le_mul_of_nonneg_right boost_upper hn⟩
  exact ⟨le_rfl,mul_nonneg (by norm_num) hn⟩

theorem bed_weight (hr : 0 ≤ r) (hr' : r ≤ edgeMax)
    (hd : Disjoint C P) (hp : x ∉ P) (hi : i ∈ C) (hj : i ≠ j) :
    bed r O C P x i j * atten (bed r O C P x) j ≤ r * edge i j := by
  have hn := mul_nonneg hr (edge_nn i j)
  rw [bed_off x hj,wire]
  split
  · exact mul_le_of_le_one_right hn (atten_le _ _)
  split
  · next h =>
    have hjp : j ∈ P := h.resolve_left (fun h => disjoint_left.mp hd hi h.1) |>.1
    have hjc := disjoint_right.mp hd hjp
    have hjx : j ≠ x := by rintro rfl; contradiction
    have hdiag : bed r O C P x j j ≤ -1 := by
      simp [bed,grid,hjx,hjc,hjp,pSlope_ge hr' j O]
    rw [atten,ite_eq_left hdiag]
    linarith only [hn,mul_le_mul_of_nonneg_right boost_upper hn]
  simpa using hn

end Mott.Gas
