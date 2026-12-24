module

public import Mott.Fields

/-! A compact selector for the binary encoding of all subsets of event times. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

/-- Regroup a lane into a block of k lanes without changing its value. -/
theorem lane_block {k : ℕ} (hk : 0 < k) (w i x : ℕ) :
    lane w (i%k) (lane (w*k) (i/k) x) = lane w i x := by
  have hd : (2^w)^(i%k) * 2^w ∣ (2^w)^k := by
    rw [← pow_succ]; exact Nat.pow_dvd_pow _ (Nat.mod_lt i hk)
  rw [lane,lane,← Nat.mod_mul_right_div_self,pow_mul,Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,← pow_mul,← pow_add,
    Nat.div_add_mod]
  rfl

theorem lane_low_mask (w i k : ℕ) :
    lane w i ((1 <<< (w*k))-1) = if i < k then 2^w-1 else 0 := by
  rw [lane_right,Nat.shiftLeft_eq,one_mul]
  split
  · next hi =>
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one]
    by_cases hj : j < w
    · have ht := Nat.mul_le_mul_left w hi
      simp [hj,show w*i+j < w*k by nlinarith]
    simp [hj]
  · next hi =>
    have ht := Nat.mul_le_mul_left w (le_of_not_gt hi)
    have he : 2^(w*k)-1 < 2^(w*i) :=
      lt_of_lt_of_le (Nat.sub_lt (by positivity) Nat.one_pos)
        (Nat.pow_le_pow_right (by decide) ht)
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt he,Nat.zero_mod]

def doubleUp (b k x : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) x (fun j t => t + (t <<< (b*2^j))) k

theorem ones_double (hw : 0 < w) (n : ℕ) :
    ones w (n+n) = ones w n + ones w n * (2^w)^n := by
  have ha := ones_mul hw (n+n)
  have hb := ones_mul hw n
  rw [pow_add] at ha
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^w-1 by have := base_gt hw; omega)
  apply Nat.add_right_cancel (m := 1)
  rw [ha]
  calc
    _ = (ones w n * (2^w-1)+1) * (2^w)^n := by rw [hb]
    _ = _ := by rw [add_mul (ones w n * _),one_mul]; nth_rw 2 [← hb]; ring

theorem doubleUp_eq (hw : 0 < w) (k x : ℕ) :
    doubleUp w k x = tile w (2^k) x := by
  induction k with
  | zero =>
    have h : ones w 1 = 1 := by
      have he := ones_step hw 0
      simpa only [zero_add,show ones w 0 = 0 by simp [ones],mul_zero,add_zero] using he
    simp [doubleUp,tile,h]
  | succ k ih =>
    change doubleUp w k x + (doubleUp w k x <<< (w*2^k)) = _
    rw [ih,Nat.shiftLeft_eq,pow_mul,pow_succ,mul_two,tile,tile,ones_double hw]
    ring

/-- One all-ones lane if the j-th event is absent, one zero lane otherwise. -/
def stripe (w n j : ℕ) :=
  doubleUp (w*2^(j+1)) (n-(j+1)) ((1 <<< (w*2^j))-1)

def flag (w : ℕ) (p : Prop) [Decidable p] : ℕ := if p then 2^w-1 else 0

theorem lane_stripe (hw : 0 < w) (hi : i < 2^n) (hj : j < n) :
    lane w i (stripe w n j) = flag w (i.testBit j = false) := by
  have hh : i / 2^(j+1) < 2^(n-(j+1)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel hj]
    exact hi
  have ht : (1 <<< (w*2^j))-1 < 2^(w*2^(j+1)) := by
    rw [Nat.shiftLeft_eq,one_mul]
    exact lt_of_lt_of_le (Nat.sub_lt (by positivity) Nat.one_pos)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.le_succ _))))
  rw [stripe,doubleUp_eq (by positivity),← lane_block (k := 2^(j+1)) (by positivity),lane_tile (by positivity) hh ht,
    lane_low_mask,flag,Nat.testBit_eq_decide_div_mod_eq]
  have hp : i % 2^(j+1) < 2^j ↔ decide (i / 2^j % 2 = 1) = false := by
    rw [pow_succ,← Nat.mod_mul_right_div_self]
    have hz : i % (2^j*2) / 2^j < 2 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm]; exact Nat.mod_lt _ (by positivity))
    have he : i % (2^j*2) / 2^j = 0 ↔ i % (2^j*2) < 2^j := by
      rw [Nat.div_eq_zero_iff,or_iff_right (by positivity)]
    rw [← he,decide_eq_false_iff_not]
    exact (show ∀ t : ℕ, t < 2 → (t = 0 ↔ t ≠ 1) by omega) _ hz
  simp only [hp]

def present (w n j : ℕ) := stripe w n j ^^^ mask w (2^n) w

theorem lane_present (hw : 0 < w) (hi : i < 2^n) (hj : j < n) :
    lane w i (present w n j) = flag w (i.testBit j = true) := by
  rw [present,lane_xor,lane_stripe hw hi hj,lane_mask hw hi le_rfl]
  cases i.testBit j <;> simp [flag]

end Mott.Walk.Lanes
