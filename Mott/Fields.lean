module

public import Mott.Digits

/-! Extract subfields and check many weak inequalities at once without cross-digit borrow. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

theorem lane_down_part (h : a+b ≤ w) (x i : ℕ) :
    lane w i (x >>> a) % 2^b = (lane w i x >>> a) % 2^b := by
  rw [lane_right,lane_right,← Nat.shiftRight_add,add_comm a,Nat.shiftRight_add]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : b ≤ w))]
  simp only [Nat.shiftRight_eq_div_pow (n := a),← Nat.mod_mul_right_div_self,
    ← pow_add,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]

def mask (w n b : ℕ) := tile w n ((1 <<< b)-1)

theorem lane_mask (hw : 0 < w) (hi : i < n) (h : b ≤ w) :
    lane w i (mask w n b) = 2^b - 1 := by
  rw [mask,Nat.shiftLeft_eq,one_mul]
  have he := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  have : 0 < 2^b := by positivity
  exact lane_tile hw hi (by omega)

theorem lane_trim (hw : 0 < w) (hi : i < n) (h : b ≤ w) (x : ℕ) :
    lane w i (x &&& mask w n b) = lane w i x % 2^b := by
  rw [lane_and,lane_mask hw hi h,Nat.and_two_pow_sub_one_eq_mod]

def chunk (w n a b x : ℕ) := (x >>> a) &&& mask w n b

theorem lane_chunk (hw : 0 < w) (hi : i < n) (h : a + b ≤ w) (x : ℕ) :
    lane w i (chunk w n a b x) = (lane w i x >>> a) % 2^b := by
  rw [chunk,lane_trim hw hi (by omega),lane_down_part h]

def fit (w n a x : ℕ) := (x &&& mask w n a) == x

theorem fit_bound (hw : 0 < w) (hi : i < n) (h : a ≤ w) (he : fit w n a x) :
    lane w i x < 2^a := by
  have hh := lane_trim hw hi h x
  rw [show x &&& mask w n a = x from eq_of_beq he] at hh
  exact hh.trans_lt (Nat.mod_lt _ (by positivity))

/-- Check that the packed subtraction is exact and the result fits in w−1 bits. -/
def covers (w n x y : ℕ) :=
  decide (y ≤ x) && fit w n (w-1) (x-y)

theorem lane_covers (hw : 0 < w) (hi : i < n)
    (hy : ∀ j < n, lane w j y < 2^(w-1)) (hc : covers w n x y) :
    lane w i y ≤ lane w i x := by
  obtain ⟨he,hf⟩ := Bool.and_eq_true _ _ |>.mp hc
  have h := of_decide_eq_true he
  have hl (j) (hj : j < n) : lane w j y + lane w j (x-y) < 2^w := by
    have ht := fit_bound hw hj (Nat.sub_le w 1) hf
    have hh : 2^w = 2^(w-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hw]
    rw [hh]; have := hy _ hj; omega
  have hh := lane_add hl hi
  rw [Nat.add_sub_cancel' h] at hh
  omega

theorem lane_cond {p : Prop} [Decidable p] (h : lane w i y = if p then 2^w-1 else 0)
    (x : ℕ) : lane w i (x &&& y) = if p then lane w i x else 0 := by
  rw [lane_and,h]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (lane_lt _ _ _)]
  simp

end Mott.Walk.Lanes
