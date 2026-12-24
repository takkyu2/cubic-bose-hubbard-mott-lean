module

public import Mott.Parallel

/-! Count the dropped bond, reconstruct the physical edge sum and normalize the collective field. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {O C : Finset (Site L)} {x y : Site L}

theorem edges_all (x : Site L) : ∑ y, edge x y = 6 := by simp [sum_edge,arc,Dir]

theorem arc_bounds (x : Site L) (B : Finset (Site L)) :
    mult L * (nbr x B).card ≤ 6 := by
  have h := arc_le x B
  rw [arc_nbr] at h
  exact_mod_cast h

theorem nbr_sub (x : Site L) (h : O ⊆ C) : nbr x O ⊆ nbr x C :=
  fun _ hi => mem_filter.mpr ⟨h (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩

theorem edge_ge (h : edge x y ≠ 0) : 1 ≤ edge x y := by
  rw [edge_value _ _ h]
  rcases mult_cases L with he|he <;> norm_num [he]

theorem skip_edge {f : Site L → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ j ∈ away y, f j ≤ r * edge y j)
    (he : edge x y ≠ 0) (hz : f x = 0) :
    ∑ j ∈ away y, f j ≤ 5*r := by
  have hx : x ∈ away y := mem_away.mpr (by rintro rfl; simp at he)
  have ht : ∑ j ∈ (away y).erase x, edge y j ≤ 5 := by
    have hh := sum_le_sum_of_subset_of_nonneg (f := edge y) (subset_univ (away y))
      (fun j _ _ => edge_nn y j)
    rw [edges_all,← add_sum_erase _ _ hx,edge_sym y x] at hh
    linarith only [hh,edge_ge he]
  rw [← add_sum_erase _ _ hx,hz,zero_add,mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hr)
  rw [mul_sum]
  exact sum_le_sum fun j hj => h j (mem_erase.mp hj).2

theorem bond_labels (L : ℕ) : Function.Bijective (fun e : Edge L => (src e,Bath.direction e)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · exact Function.LeftInverse.injective
      (g := fun e => Bath.reconstruct e.1 e.2) (fun e => Bath.recover_edge e)
  simp [Edge,Dir,Axis]; ring

theorem sum_bonds (f : Site L → Site L → ℝ) :
    ∑ e : Edge L, f (src e) (dst e) = ∑ i, ∑ j, edge i j * f i j := by
  have he := Equiv.sum_comp (Equiv.ofBijective _ (bond_labels L))
    (fun p : Site L × Dir => f p.1 (hopTo p.1 p.2))
  simp only [Equiv.ofBijective_apply,Bath.goes_to] at he
  rw [he,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [edge,arc,sum_mul]
  rw [sum_comm]
  simp [eq_comm]

theorem row_sum (x : Site L) (B : Finset (Site L)) (a : Site L → Ops L) (r : ℝ) :
    (∑ y ∈ away x, (if y ∈ B then r * edge x y else 0) • a y) =
      coupling (nbr x B) (mult L) r • gather (nbr x B) (scale (nbr x B)) a := by
  have hs : nbr x B ⊆ away x := by
    intro i hi
    exact mem_away.mpr (by rintro rfl; simp [nbr] at hi)
  rw [← sum_subset hs (by
    intro y hy hn
    simp only [nbr,mem_filter,not_and] at hn
    by_cases hh : y ∈ B
    · simp [hh,not_not.mp (hn hh)]
    simp [hh])]
  rcases eq_empty_or_nonempty (nbr x B) with he|he
  · simp [he,gather]
  have ht : coupling (nbr x B) (mult L) r * scale (nbr x B) = r * mult L := by
    have hn := card_pos.mpr he
    unfold scale coupling
    field_simp
  rw [gather,smul_smul,ht,smul_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hb,hh⟩ := mem_filter.mp hi
  rw [ite_eq_left hb,edge_value _ _ hh]

end Mott.Gas
