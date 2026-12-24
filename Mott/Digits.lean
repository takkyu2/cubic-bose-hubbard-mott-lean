module

public import Mott.Lane

/-! Uniform masks and whole-lane shifts for compact, independently checked finite windows. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

theorem lane_right (w i x : ℕ) : lane w i x = (x >>> (w*i)) % 2^w := by
  rw [lane,Nat.shiftRight_eq_div_pow,pow_mul]

theorem lane_and (w i x y : ℕ) :
    lane w i (x &&& y) = lane w i x &&& lane w i y := by
  simp only [lane_right,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem lane_or (w i x y : ℕ) :
    lane w i (x ||| y) = lane w i x ||| lane w i y := by
  simp only [lane_right,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

theorem lane_xor (w i x y : ℕ) :
    lane w i (x ^^^ y) = lane w i x ^^^ lane w i y := by
  simp only [lane_right,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]

theorem lane_down (w i x n : ℕ) :
    lane w i (x >>> (w*n)) = lane w (i+n) x := by
  rw [lane_right,lane_right,← Nat.shiftRight_add,mul_add,add_comm (w*n)]

theorem lane_up (w i x n : ℕ) :
    lane w i (x <<< (w*n)) = if i < n then 0 else lane w (i-n) x := by
  rw [lane_right,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  split
  · next h =>
    rw [show w*n = w*i + w*(n-i) by rw [← mul_add,Nat.add_sub_cancel' h.le],
      pow_add,mul_comm (2^(w*i)),← mul_assoc, Nat.mul_div_cancel _ (by positivity)]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right
      (Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (by omega))) _)
  · next h =>
    have he : w*n + w*(i-n) = w*i := by rw [← mul_add,Nat.add_sub_cancel' (by omega)]
    rw [← he,pow_add,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by positivity),lane_right,
      Nat.shiftRight_eq_div_pow]

@[simp] theorem lane_zero (w i : ℕ) : lane w i 0 = 0 := by simp [lane]

def ones (w n : ℕ) := ((1 <<< (w*n)) - 1) / ((1 <<< w) - 1)

theorem base_gt (hw : 0 < w) : 1 < (2:ℕ)^w := Nat.one_lt_two_pow hw.ne'

theorem ones_mul (hw : 0 < w) (n : ℕ) : ones w n * (2^w - 1) + 1 = (2^w)^n := by
  have h : ∃ a : ℕ, a * (2^w - 1) + 1 = (2^w)^n := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨1+2^w*a,?_⟩
      rw [pow_succ,← ha]
      have he := Nat.sub_add_cancel (base_gt hw).le
      nlinarith
  obtain ⟨a,ha⟩ := h
  rw [ones,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,pow_mul,← ha,
    Nat.add_sub_cancel,Nat.mul_div_cancel _ (by have := base_gt hw; omega)]

theorem ones_step (hw : 0 < w) (n : ℕ) : ones w (n+1) = 1+2^w*ones w n := by
  have h := ones_mul hw n
  have hh := ones_mul hw (n+1)
  have he := Nat.sub_add_cancel (base_gt hw).le
  rw [pow_succ,← h] at hh
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^w-1 by have := base_gt hw; omega)
  nlinarith

theorem split_head (hw : 0 < w) (x : ℕ) :
    lane w 0 (1+2^w*x) = 1 ∧ ∀ j, lane w (j+1) (1+2^w*x) = lane w j x := by
  have hn := Nat.div_mod_unique (show 0 < 2^w by positivity)
    (a := 1+2^w*x) (d := x) (c := 1) |>.mpr ⟨rfl,base_gt hw⟩
  constructor
  · simpa [lane] using hn.2
  intro j
  rw [lane,pow_succ',← Nat.div_div_eq_div_mul,hn.1]; rfl

theorem lane_ones (hw : 0 < w) (hi : i < n) : lane w i (ones w n) = 1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [ones_step hw]
    cases i with
    | zero => exact (split_head hw _).1
    | succ i =>
      rw [(split_head hw _).2]
      exact ih (by omega)

def tile (w n a : ℕ) := a * ones w n

theorem lane_tile (hw : 0 < w) (hi : i < n) (ha : a < 2^w) :
    lane w i (tile w n a) = a := by
  rw [tile,lane_mul (n := n) _ hi,lane_ones hw hi,mul_one]
  intro j hj; rw [lane_ones hw hj,mul_one]; exact ha

end Mott.Walk.Lanes
