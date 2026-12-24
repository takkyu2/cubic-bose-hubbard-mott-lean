module

public import Mott.Iterate

/-! Exact extraction of one entry from each six-way branch of a spatial word. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

/-- Remove the gaps between groups of six by one binary digit at a time. -/
def squeeze (w n x : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) x fun j y =>
    mux (stripe w (n+3) j) y (y >>> (w*(5*2^j)))

def place (i j : ℕ) := i + 5 * (i / 2^j * 2^j)

theorem place_lt (hi : i < 2^n) (j : ℕ) : place i j < 2^(n+3) := by
  have h := Nat.div_mul_le_self i (2^j)
  rw [place,pow_add]
  omega

theorem place_change (i j : ℕ) :
    place i j = place i (j+1) + (if i.testBit j = false then 0 else 5*2^j) := by
  have ha := Nat.mod_add_div (i / 2^j) 2
  rw [place,place,pow_succ,← Nat.div_div_eq_div_mul,Nat.testBit_eq_decide_div_mod_eq]
  split
  · next h =>
    have h' : i / 2^j = 2*(i / 2^j / 2) := by simp at h; omega
    nth_rw 1 [h']
    ring
  next h =>
    have h' : i / 2^j = 1 + 2*(i / 2^j / 2) := by simp at h; omega
    nth_rw 1 [h']
    ring

theorem place_bit (i j : ℕ) : (place i (j+1)).testBit j = i.testBit j := by
  rw [place,← mul_assoc,Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,
    pow_succ,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (m := i),
    Nat.add_mul_mod_self_right]

theorem squeeze_correct (hw : 0 < w) (hi : i < 2^n) (x : ℕ) :
    lane w i (squeeze w n x n) = lane w (i*6) x := by
  have hl (j) (hj : j ≤ n) : lane w (place i j) (squeeze w n x j) = lane w (i*6) x := by
    induction j with
    | zero =>
      have he : place i 0 = i*6 := by simp [place]; omega
      rw [he]; rfl
    | succ j ih =>
      have hs : Shows w (place i (j+1)) (stripe w (n+3) j) (i.testBit j = false) := by
        unfold Shows
        rw [lane_stripe hw (place_lt hi _) (by omega),place_bit]
        unfold flag; split_ifs <;> rfl
      change lane w (place i (j+1)) (mux _ (squeeze w n x j) (_ >>> _)) = _
      rw [mux_ok hs,lane_down,← ih (by omega),place_change i j]
      split <;> rfl
  simpa [place,Nat.div_eq_of_lt hi] using hl n le_rfl

def rolling (x : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 fun j y => y + (x >>> (64*j))

theorem roll_sum (hx : ∀ j < n*6, lane 64 j x < 2^31) (hi : i < n)
    (a : ℕ) (ha : a ≤ 6) (z : ℕ) (hz : z ≤ i*6) :
    lane 64 z (rolling x a) = ∑ j ∈ range a, lane 64 (z+j) x := by
  induction a generalizing z with
  | zero => exact (lane_zero 64 z).trans (sum_range_zero _).symm
  | succ a ih =>
    have hn (t : ℕ) (ht : t < i*6+1) :
        lane 64 t (rolling x a) + lane 64 t (x >>> (64*a)) < 2^64 := by
      rw [lane_down,ih (by omega) _ (by omega)]
      have hm : (∑ j ∈ range a, lane 64 (t+j) x) ≤ ∑ _j ∈ range a, (2^31:ℕ) :=
        sum_le_sum fun j hj => (hx _ (by rw [mem_range] at hj; omega)).le
      rw [sum_const,card_range,smul_eq_mul] at hm
      have hl := hx (t+a) (by omega)
      omega
    change lane 64 z (rolling x a + (x >>> (64*a))) = _
    rw [lane_add hn (by omega),lane_down,ih (by omega) z hz,sum_range_succ]

def gather (n x : ℕ) := squeeze 64 (3*n) (rolling x 6) (3*n)

theorem card_le (n : ℕ) : 6^n ≤ 2^(3*n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem gather_sum (hx : fit 64 (6^(n+1)) 31 x) (hi : i < 6^n) :
    lane 64 i (gather n x) = ∑ d : Dir, lane 64 (i*6+d.val) x := by
  rw [gather,squeeze_correct (by decide) (hi.trans_le (card_le n)),
    roll_sum (n := 6^n) _ hi _ le_rfl _ le_rfl]
  · exact (Fin.sum_univ_eq_sum_range (fun j => lane 64 (i*6+j) x) 6).symm
  rw [pow_succ] at hx
  exact fun _ hj => fit_bound (by decide) hj (by decide) hx

end Mott.Walk.Lanes
