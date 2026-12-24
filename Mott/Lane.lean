module

public import Mathlib

/-! Carry-free operations used by the packed integer verifier. All computations are in Nat. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

/-- Radix-2^w digit i, numbered from the least significant digit. -/
def lane (w i x : ℕ) := x / (2^w)^i % 2^w

theorem lane_lt (w i x : ℕ) : lane w i x < 2^w := Nat.mod_lt _ (by positivity)

theorem split_low (w i x : ℕ) :
    x % (2^w)^(i+1) = x % (2^w)^i + (2^w)^i * lane w i x := by
  rw [pow_succ,Nat.mod_mul]; rfl

theorem lane_of (e : x % (2^w)^(i+1) = z + (2^w)^i * a)
    (hz : z < (2^w)^i) : lane w i x = a := by
  unfold lane
  rw [← Nat.mod_mul_right_div_self,← pow_succ,e]
  exact ((Nat.div_mod_unique (by positivity : 0 < (2^w)^i)).mpr ⟨rfl,hz⟩).1

theorem low_add (h : ∀ j < n, lane w j x + lane w j y < 2^w) (hi : i ≤ n) :
    (x+y) % (2^w)^i = x % (2^w)^i + y % (2^w)^i ∧
    x % (2^w)^i + y % (2^w)^i < (2^w)^i := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have h₀ := (ih (by omega)).2
    have h₁ := h i hi
    have hb : x % (2^w)^(i+1) + y % (2^w)^(i+1) < (2^w)^(i+1) := by
      rw [split_low,split_low,pow_succ]
      nlinarith only [h₀,Nat.mul_le_mul_left ((2^w)^i) h₁]
    exact ⟨by rw [Nat.add_mod,Nat.mod_eq_of_lt hb],hb⟩

theorem lane_add (h : ∀ j < n, lane w j x + lane w j y < 2^w) (hi : i < n) :
    lane w i (x+y) = lane w i x + lane w i y := by
  apply lane_of _ (low_add h hi.le).2
  rw [(low_add h hi).1,split_low,split_low]; ring

theorem low_mul (h : ∀ j < n, a * lane w j x < 2^w) (hi : i ≤ n) :
    (a*x) % (2^w)^i = a * (x % (2^w)^i) ∧ a * (x % (2^w)^i) < (2^w)^i := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have h₀ := (ih (by omega)).2
    have hb : a * (x % (2^w)^(i+1)) < (2^w)^(i+1) := by
      rw [split_low,pow_succ]
      nlinarith only [h₀,Nat.mul_le_mul_left ((2^w)^i) (h i hi)]
    exact ⟨by rw [← Nat.mul_mod_mod,Nat.mod_eq_of_lt hb],hb⟩

theorem lane_mul (h : ∀ j < n, a * lane w j x < 2^w) (hi : i < n) :
    lane w i (a*x) = a * lane w i x := by
  apply lane_of _ (low_mul h hi.le).2
  rw [(low_mul h hi).1,split_low]; ring

theorem low_mono (h : ∀ j < n, lane w j x ≤ lane w j y) (hi : i ≤ n) :
    x % (2^w)^i ≤ y % (2^w)^i := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    rw [split_low,split_low]
    exact Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_left _ (h i hi))

theorem lane_sub (ht : y ≤ x) (h : ∀ j < n, lane w j y ≤ lane w j x) (hi : i < n) :
    lane w i (x-y) = lane w i x - lane w i y := by
  apply lane_of (z := x % (2^w)^i - y % (2^w)^i) _ (lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.mod_lt _ (by positivity)))
  have hi' := low_mono h hi.le
  have hn := low_mono h hi
  have he (a m : ℕ) : a ≡ a % m [MOD m] := by simp [Nat.ModEq]
  have hu := Nat.ModEq.sub ht hn (he x _) (he y _)
  unfold Nat.ModEq at hu
  rw [hu,Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.mod_lt x (by positivity))),split_low,split_low,Nat.mul_sub]
  have := Nat.mul_le_mul_left ((2^w)^i) (h i hi)
  omega

end Mott.Walk.Lanes
