module

public import Mott.Gauge
public import Mott.Distance

/-! A uniform twist can be moved to any labeled cross section by a periodic sawtooth. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Response

variable {L N : ℕ}

def pair (N : ℕ) (g : ℝ) (j : Axis) (w u : Site L → ℝ) :=
  avg g 0 (diamag N j w u) -
    2 * ((current N j w *ᵥ ψ L N g) ⬝ᵥ red L N g *ᵥ current N j u *ᵥ ψ L N g)

theorem swap (N : ℕ) (g : ℝ) (j : Axis) (w u : Site L → ℝ) :
    pair N g j w u = pair N g j u w := by
  have he : diamag N j w u = diamag N j u w :=
    sum_congr rfl fun x _ => by rw [mul_comm]
  rw [pair,pair,he,red_symm]

theorem rescale (N : ℕ) (g : ℝ) (j : Axis) (w u : Site L → ℝ) (r : ℝ) :
    pair N g j (r • w) u = r * pair N g j w u := by
  have hj : current N j (r • w) = r • current N j w := by
    simp only [current,Pi.smul_apply,smul_eq_mul,smul_sum,smul_smul]
  have hd : diamag N j (r • w) u = r • diamag N j w u := by
    simp only [diamag,Pi.smul_apply,smul_eq_mul,smul_sum,smul_smul,mul_assoc]
  rw [pair,pair,hj,hd,avg_smul,smul_mulVec,smul_dotProduct,smul_eq_mul]; ring

theorem shift_pair (N : ℕ) (g : ℝ) (j : Axis) (w u f : Site L → ℝ)
    (h : ∀ k, k ≠ j → diff f k = 0) :
    pair N g j (w + diff f j) u = pair N g j w u := by
  have hj : current N j (w + diff f j) = current N j w + current N j (diff f j) := by
    simp only [current,Pi.add_apply,add_smul,sum_add_distrib]
  have hd : diamag N j (w + diff f j) u = diamag N j w u + diamag N j (diff f j) u := by
    simp only [diamag,Pi.add_apply,add_mul,add_smul,sum_add_distrib]
  rw [pair,pair,hj,hd,avg_add,add_mulVec,add_dotProduct,ward N g j f u h]; ring

def slice (j : Axis) (c : ZMod (L+2)) (x : Site L) : ℝ := if x j = c then 1 else 0

def saw (j : Axis) (c : ZMod (L+2)) (x : Site L) : ℝ := -((x j - c - 1).val : ℝ)

theorem saw_axis (j : Axis) (c : ZMod (L+2)) (k : Axis) (hk : k ≠ j) : diff (saw j c) k = 0 := by
  funext x
  simp [diff,saw,step,Ne.symm hk]

theorem saw_jump (j : Axis) (c : ZMod (L+2)) :
    (L+2:ℝ) • slice j c = 1 + diff (saw j c) j := by
  funext x
  have h1 : (1 : ZMod (L+2)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  have h := ZMod.val_add (x j-c-1) 1
  rw [sub_add_cancel,h1] at h
  have hl := ZMod.val_lt (x j-c-1)
  simp only [Pi.smul_apply,smul_eq_mul,slice,Pi.add_apply,Pi.one_apply,diff,saw,Pi.add_apply,
    step,Pi.single_eq_same,show x j + 1 - c - 1 = x j - c by abel]
  by_cases he : (x j-c-1).val + 1 = L+2
  · rw [he,Nat.mod_self] at h
    have hx : x j = c := sub_eq_zero.mp (ZMod.val_injective (L+2) (h.trans ZMod.val_zero.symm))
    rw [ite_eq_left hx,h]
    have h' : ((x j-c-1).val : ℝ)+1 = L+2 := by exact_mod_cast he
    push_cast
    linarith
  rw [Nat.mod_eq_of_lt (by omega)] at h
  have hx : x j ≠ c := fun hh => by rw [hh,sub_self,ZMod.val_zero] at h; omega
  rw [ite_eq_right hx,h]
  push_cast
  ring

theorem move_cut (N : ℕ) (g : ℝ) (j : Axis) (u : Site L → ℝ) (c : ZMod (L+2)) :
    pair N g j 1 u = (L+2:ℝ) * pair N g j (slice j c) u := by
  rw [← rescale,saw_jump,shift_pair _ _ _ _ _ _ (saw_axis _ _)]

/-- Integrated form of the mixed-derivative formula for any distinct pair of cuts. -/
theorem two_cuts (N : ℕ) (g : ℝ) (j : Axis) {c d : ZMod (L+2)} (hcd : c ≠ d) :
    drude L N g 0 j = -2 * (L+2:ℝ)^2 / volume L *
      ((current N j (slice j c) *ᵥ ψ L N g) ⬝ᵥ red L N g *ᵥ current N j (slice j d) *ᵥ ψ L N g) := by
  have hd : diamag N j (slice j c) (slice j d) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x j = c
    · simp [slice,hx,hcd]
    simp [slice,hx]
  have hu : diamag N j (1 : Site L → ℝ) 1 = dia L N j := by
    simp [diamag,full_dia]
  have he : drude L N g 0 j = pair N g j (1 : Site L → ℝ) 1 / volume L := by
    rw [drude_form,pair,hu,full_skew]
  rw [he,move_cut N g j _ c,swap,move_cut N g j _ d,swap,pair,hd,avg_ψ,zero_mulVec,dotProduct_zero]
  ring

theorem slice_total (j : Axis) (c : ZMod (L+2)) :
    (L+2:ℝ) * ∑ x, slice j c x = volume L := by
  have h := congrArg (fun w : Site L → ℝ => ∑ x, w x) (saw_jump j c)
  have he : ∑ x, saw j c (x+step L j) = ∑ x, saw j c x :=
    Equiv.sum_comp (Equiv.addRight (step L j)) (saw j c)
  simpa only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.one_apply,diff,sum_add_distrib,
    sum_sub_distrib,he,sub_self,add_zero,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum,
    volume] using h

def middle (L : ℕ) : ZMod (L+2) := ((L+2)/2 : ℕ)

theorem middle_val (L : ℕ) : (middle L).val = (L+2)/2 := by
  rw [middle,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]

theorem middle_ne (L : ℕ) : (0 : ZMod (L+2)) ≠ middle L := by
  intro h
  have he := congrArg ZMod.val h
  rw [middle_val,ZMod.val_zero] at he; omega

theorem span (L : ℕ) : around 0 (middle L) = (L+2)/2 := by
  have : NeZero (middle L) := ⟨(middle_ne L).symm⟩
  rw [around,zero_sub,sub_zero,ZMod.val_neg_of_ne_zero (middle L),middle_val]
  omega

theorem spaced (j : Axis) {x y : Site L} (hx : x j = 0) (hy : y j = middle L) :
    L/2 ≤ distance x y ∧ L/2 ≤ distance (x + step L j) y ∧
    L/2 ≤ distance x (y + step L j) ∧ L/2 ≤ distance (x + step L j) (y + step L j) := by
  have hxy : (L+2)/2 ≤ distance x y :=
    (show (L+2)/2 = around (x j) (y j) by rw [hx,hy,span]).trans_le
      (single_le_sum (f := fun k => around (x k) (y k)) (fun _ _ => Nat.zero_le _) (mem_univ j))
  have hd : distance (x + step L j) (y + step L j) = distance x y := by
    simp [distance,around]
  have hl := (distance_move x y j).1
  have hr := (distance_move y x j).1
  rw [distance_swap y x,distance_swap _ x] at hr
  omega

end Mott.Response
