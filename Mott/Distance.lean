module

public import Mott.Plateau

/-! Periodic graph distance, including side two, and uniform summability. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

/-- Shorter of the two oriented distances on the circle. -/
def around (x y : ZMod (L+2)) := min (x-y).val (y-x).val

def distance (x y : Site L) := ∑ j, around (x j) (y j)

@[simp] theorem distance_self (x : Site L) : distance x x = 0 := by simp [distance,around]

theorem distance_swap (x y : Site L) : distance x y = distance y x := by
  simp only [distance,around,min_comm]

theorem around_pos_step (x y : ZMod (L+2)) : around x y ≤ around (x+1) y + 1 := by
  have h1 : (1 : ZMod (L+2)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  unfold around
  rw [← min_add_add_right]
  apply le_min
  · by_cases hx : (x+1-y) = 0
    · have he : y-x = 1 := by rw [← sub_eq_zero.mp hx]; abel
      exact (min_le_right _ _).trans (by rw [he,h1]; omega)
    have h : (x-y).val + 1 = (x+1-y).val := by
      rw [show x+1-y = x-y+1 by abel,ZMod.val_add,h1]
      have hv := ZMod.val_lt (x-y)
      have hne : (x-y).val + 1 ≠ L+2 := by
        intro he
        apply hx
        apply ZMod.val_injective (L+2)
        rw [show x+1-y = x-y+1 by abel,ZMod.val_add,h1,he,Nat.mod_self,ZMod.val_zero]
      rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have h := ZMod.val_add_le (y-(x+1)) 1
    rw [show y-(x+1)+1 = y-x by abel,h1] at h
    exact (min_le_right _ _).trans h

theorem around_neg_step (x y : ZMod (L+2)) : around x y ≤ around (x-1) y + 1 := by
  have h := around_pos_step (-x) (-y)
  simpa only [around,neg_sub_neg,show -x+1 = -(x-1) by abel,min_comm] using h

theorem distance_move (x y : Site L) (j : Axis) :
    distance x y ≤ distance (x + step L j) y + 1 ∧
    distance x y ≤ distance (x - step L j) y + 1 := by
  have hb (w : Site L) (hw : ∀ k, k ≠ j → w k = x k)
      (hj : around (x j) (y j) ≤ around (w j) (y j) + 1) :
      distance x y ≤ distance w y + 1 := by
    unfold distance
    rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun k => around (w k) (y k)) (mem_univ j)]
    have he : ∑ k ∈ univ.erase j, around (w k) (y k) =
        ∑ k ∈ univ.erase j, around (x k) (y k) :=
      sum_congr rfl fun k hk => by rw [hw k (mem_erase.mp hk).1]
    rw [he]
    omega
  exact ⟨hb _ (by intro k hk; simp [step,hk]) (by simpa [step] using around_pos_step (x j) (y j)),
    hb _ (by intro k hk; simp [step,hk]) (by simpa [step] using around_neg_step (x j) (y j))⟩

theorem around_sum {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (x : ZMod (L+2)) :
    ∑ y, r ^ around x y ≤ 2 / (1-r) := by
  have h : ∑ y : ZMod (L+2), r ^ y.val ≤ (1-r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr hu,← sum_image (f := fun n : ℕ => r^n)
      (ZMod.val_injective (L+2)).injOn]
    exact (hasSum_geometric_of_lt_one hr hu).summable.sum_le_tsum _ (fun _ _ => by positivity)
  have h1 : ∑ y, r ^ (x-y).val = ∑ y : ZMod (L+2), r ^ y.val :=
    (Equiv.subLeft x).sum_comp (fun y => r ^ y.val)
  have h2 : ∑ y, r ^ (y-x).val = ∑ y : ZMod (L+2), r ^ y.val :=
    (Equiv.subRight x).sum_comp (fun y => r ^ y.val)
  calc
    _ ≤ ∑ y, (r^(x-y).val + r^(y-x).val) := by
      refine sum_le_sum fun y _ => ?_
      unfold around
      rcases le_total (x-y).val (y-x).val with ha|ha
      · rw [min_eq_left ha]; exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right ha]; exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by rw [sum_add_distrib,h1,h2,div_eq_mul_inv]; linarith

theorem distance_sum {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (x : Site L) :
    ∑ y, r ^ distance x y ≤ (2 / (1-r))^3 := by
  simp only [distance,← prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Axis => ZMod (L+2)) (fun j y => r ^ around (x j) y)]
  refine (Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity)
    (fun j _ => around_sum hr hu (x j))).trans_eq ?_
  simp [Axis,div_pow]

end Mott
