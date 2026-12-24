module

public import Mott.Release
public import Mott.Comparison

/-! The neighbors and multiplicities of the periodic cubic graph in the six labeled directions. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

def mult (L : ℕ) := if L = 0 then (2:ℕ) else 1
def edge (x y : Site L) := arc x {y}
def nbr (x : Site L) (B : Finset (Site L)) := B.filter (fun y => edge x y ≠ 0)

theorem mult_cases (L : ℕ) : mult L = 1 ∨ mult L = 2 := by unfold mult; split <;> simp

theorem same_axis (x : Site L) {d e : Dir} (h : hopTo x d = hopTo x e) :
    d = e ∨ d = inverseDir e := by
  have hh := add_left_cancel h
  have hh' : axis d = axis e := by
    by_contra he
    have ht := congrFun hh (axis d)
    let _ : Fact (1 < L+2) := ⟨by omega⟩
    simp only [wrap,Walk.step,Pi.single_eq_same,Pi.single_eq_of_ne he,Int.cast_zero,sign] at ht
    split at ht <;> simp at ht
  have he := congrArg Fin.val hh'
  simp only [axis] at he
  simp only [Fin.ext_iff,inverseDir]
  split <;> omega

theorem opposite (x : Site L) (d : Dir) :
    hopTo x (inverseDir d) = hopTo x d ↔ L = 0 := by
  rw [hopTo,hopTo,reverse_step,add_right_inj]
  constructor
  · intro h
    have ht := congrFun h (axis d)
    simp only [wrap,Pi.neg_apply,Walk.step,Pi.single_eq_same,Int.cast_neg,sign] at ht
    have he : (2 : ZMod (L+2)) = 0 := by
      split at ht <;> norm_num at ht
      · linear_combination (norm := ring) -ht
      linear_combination (norm := ring) ht
    have hd := (ZMod.natCast_eq_zero_iff 2 (L+2)).mp (by simpa using he)
    by_contra hn
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hd
  rintro rfl
  ext i
  have hh (a : ZMod 2) : -a = a := by revert a; decide
  simp only [wrap,Pi.neg_apply,Int.cast_neg,hh]

theorem edge_value (x y : Site L) (h : edge x y ≠ 0) : edge x y = mult L := by
  obtain ⟨d,hd⟩ : ∃ d, hopTo x d = y := by
    by_contra! hn
    exact h (by simp [edge,arc,hn])
  subst y
  have he (e : Dir) : hopTo x e = hopTo x d ↔ e = d ∨ e = inverseDir d ∧ L = 0 := by
    constructor
    · intro hh
      rcases same_axis x hh with rfl|rfl
      · exact Or.inl rfl
      exact Or.inr ⟨rfl,(opposite x d).mp hh⟩
    rintro (rfl|⟨rfl,ha⟩)
    · rfl
    exact (opposite x d).mpr ha
  have hd : d ≠ inverseDir d := by fin_cases d <;> decide
  simp only [edge,arc,mem_singleton,he,← sum_filter]
  by_cases hl : L = 0
  · have hf : (univ : Finset Dir).filter (fun e => e = d ∨ e = inverseDir d ∧ L = 0) = {d,inverseDir d} := by
      ext; simp [hl]
    rw [hf]; simp [hd,mult,hl]
  have hf : (univ : Finset Dir).filter (fun e => e = d ∨ e = inverseDir d ∧ L = 0) = {d} := by
    ext; simp [hl]
  rw [hf]; simp [mult,hl]

theorem edge_sym (x y : Site L) : edge x y = edge y x := by
  simpa [links,edge] using links_comm {x} {y}

@[simp] theorem edge_self (x : Site L) : edge x x = 0 := by simp [edge,arc,distinct]

theorem edge_nn (x y : Site L) : 0 ≤ edge x y := arc_nn _ _

theorem sum_edge (x : Site L) (B : Finset (Site L)) : ∑ y ∈ B, edge x y = arc x B := by
  unfold edge arc
  rw [sum_comm]
  simp

theorem arc_nbr (x : Site L) (B : Finset (Site L)) :
    arc x B = ↑(mult L * (nbr x B).card) := by
  rw [← sum_edge,← sum_filter_of_ne (p := fun y => edge x y ≠ 0) (by simp)]
  change (∑ y ∈ nbr x B, edge x y) = _
  rw [sum_congr (rfl : nbr x B = nbr x B) (fun y hy => edge_value x y (mem_filter.mp hy).2)]
  simp [mul_comm]

theorem arc_le (x : Site L) (B : Finset (Site L)) : arc x B ≤ 6 := by
  have hh := sum_le_sum_of_subset_of_nonneg (f := edge x) (subset_univ B)
    (fun y _ _ => edge_nn x y)
  simpa [sum_edge,show arc x univ = 6 by simp [arc,Dir]] using hh

end Mott.Gas
