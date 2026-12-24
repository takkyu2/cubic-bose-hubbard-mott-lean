module

public import Mott.Overlay

/-! Lane-wise comparison of a variable block price with an available integer budget. -/

@[expose] public section
noncomputable section

open Classical Finset Mott.Walk.Lanes Mott.Walk.Plan.Envelope

namespace Mott.Walk.Plan.Grid

variable {a b d : Dir} {p u v w : Word} {n m i j k x y g s : ℕ} {r : Rates} {G : ℝ}

def affordable (m s q x y : ℕ) := top m + s*x - q*y

def small (m x : ℕ) := fit 64 (6^m) 31 x

theorem short_product {q : ℕ} (hx : small m x) (hq : q < 2^32) (hi : i < 6^m) :
    q * lane 64 i x < 2^63 := by
  have hv : lane 64 i x < 2^31 := fit_bound (by decide) hi (by decide) hx
  exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hq hv) (by decide)

theorem product_read {q : ℕ} (hx : small m x) (hq : q < 2^32) (hi : i < 6^m) :
    lane 64 i (q*x) = q * lane 64 i x :=
  lane_mul (fun _ hj => (short_product hx hq hj).trans (by decide)) hi

theorem reserved (hx : small m x) (hs : s < 2^32) (hi : i < 6^m) :
    lane 64 i (top m + s*x) = 2^63 + s*lane 64 i x := by
  have he (j) (hj : j < 6^m) : lane 64 j (top m) + lane 64 j (s*x) < 2^64 := by
    rw [top,repeat_read hj (by decide),product_read hx hs hj]
    have := short_product hx hs hj
    omega
  rw [lane_add he hi,top,repeat_read hi (by decide),product_read hx hs hi]

theorem small_range (hx : small m x) : x < (2^64)^(6^m) := by
  have hh : x &&& mask 64 (6^m) 31 = x := eq_of_beq hx
  have hl := (Nat.and_le_right (n := x) (m := mask 64 (6^m) 31))
  rw [hh] at hl
  apply hl.trans_lt
  rw [mask,tile]
  have he := ones_mul (by decide : 0 < 64) (6^m)
  have hs : (1 <<< 31)-1 ≤ (2:ℕ)^64 - 1 := by decide
  rw [mul_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hs) (by omega)

theorem paid {q : ℕ} (hx : small m x) (hy : small m y)
    (hs : s < 2^32) (hq : q < 2^32) (hi : i < 6^m)
    (h : high i (affordable m s q x y)) :
    q * lane 64 i y ≤ s * lane 64 i x := by
  have he (j) (hj : j < 6^m) : lane 64 j (q*y) ≤ lane 64 j (top m + s*x) := by
    rw [reserved hx hs hj,product_read hy hq hj]
    have := short_product hy hq hj
    omega
  by_cases hb : q*y ≤ top m + s*x
  · rw [high,high_value (lane_lt 64 _ _),affordable,lane_sub hb he hi,
      reserved hx hs hi,product_read hy hq hi] at h
    omega
  rw [affordable,Nat.sub_eq_zero_of_le (le_of_not_ge hb)] at h
  simp [high] at h

def ok (p : Word) (m s b q x y : ℕ) :=
  affordable m s q x y &&& (top m ^^^ conflict p m b)

theorem pass {q b : ℕ} (hw : w.length = m) (hm : p.length+m < 15)
    (hk : k ≤ p.length+m+1) (hb : b < 2^63)
    (hx : small m x) (hy : small m y) (hs : s < 2^32) (hq : q < 2^32)
    (h : high (index w) (ok p m s b q x y)) :
    Matches (p++w) k b ∧ q * lane 64 (index w) y ≤ s * lane 64 (index w) x := by
  have hi : index w < 6^m := hw ▸ index_lt w
  rw [ok,high,lane_and,Nat.testBit_and,Bool.and_eq_true,lane_xor,Nat.testBit_xor] at h
  refine ⟨conflict_clear hw hm hk hb ?_,paid hx hy hs hq hi h.1⟩
  have ht := top_high hi
  unfold high at *
  simpa [ht] using h.2

end Mott.Walk.Plan.Grid
