module

public import Mott.Counting

/-! The entire event-ordering denominator on 120-bit lanes, with explicit bounds on every input including the overlap rate. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

variable {C : Type} [DecidableEq C] {r : Rates} {s : Fin n → C} {v : ℕ}

def width : ℕ := 120
def rangeMax : ℕ := 2^47
def common : ℕ := 360360
def den : ℕ := 10000 * 10000 * common

theorem width_pos : 0 < width := by decide

structure Sized (n : ℕ) (r : Rates) (v : ℕ) : Prop where
  len : n ≤ 15
  pair : r.γ ≤ 10000
  size : fit width (2^(n+1)) 47 v

theorem Sized.bound (h : Sized n r v) (S : Done n) : col width v S ≤ rangeMax :=
  (fit_bound width_pos (addr_lt S) (by decide : 47 ≤ width) h.size).le

theorem rate_max (h : Sized n r v) (s : Fin n → C) (S : Done n) :
    rate r s S ≤ 10000*15 + 10000*15 + 10000*(15*15) := by
  unfold rate
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul r.lt.le ((count_le _).trans h.len))
    (Nat.mul_le_mul (Nat.sub_le _ _) ((count_le _).trans h.len)))
    (Nat.mul_le_mul h.pair ((overlap_le _ _).trans (Nat.mul_le_mul h.len h.len)))

def rateTimes (r : Rates) (s : Fin n → C) (v : ℕ) :=
  r.p * timesCount (upMask (n := n) width) v +
    (10000-r.p)*timesCount (downMask (n := n) width) v + r.γ * overlapTimes width s v

def denominator (r : Rates) (s : Fin n → C) (v : ℕ) :=
  (den * 6) * rateTimes r s v

theorem Sized.rateLimit (h : Sized n r v) (s : Fin n → C) (S : Done n) :
    (den*6) * (rate r s S * col width v S) < 2^width := by
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (rate_max h _ _) (h.bound S)))
    (by decide)

theorem Sized.read_rate (h : Sized n r v) (s : Fin n → C) :
    Read width (rateTimes r s v) (fun S => rate r s S * col width v S) := by
  have hn (S : Done n) : n * col width v S < 2^width :=
    lt_of_le_of_lt (Nat.mul_le_mul h.len (h.bound S)) (by decide)
  have hn' (S : Done n) : n*n*col width v S < 2^width :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul h.len h.len) (h.bound S)) (by decide)
  have hl (S : Done n) : r.p*((up S).card*col width v S) +
      (10000-r.p)*((down S).card*col width v S) +
      r.γ*(overlap s S*col width v S) < 2^width := by
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← add_mul,← add_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul (rate_max h s S) (h.bound S)) (by decide)
  have hu := read_count (up_ok (n := n) width_pos) (Read.refl width v)
    (fun S => lt_of_le_of_lt (Nat.mul_le_mul_right _ (count_le _)) (hn S))
  have hd := read_count (down_ok (n := n) width_pos) (Read.refl width v)
    (fun S => lt_of_le_of_lt (Nat.mul_le_mul_right _ (count_le _)) (hn S))
  have ho := read_overlap width_pos s (Read.refl width v) hn hn'
  have hu' := hu.scale (a := r.p) (by intro S; have := hl S; omega)
  have hd' := hd.scale (a := 10000-r.p) (by intro S; have := hl S; omega)
  have ho' := ho.scale (a := r.γ) (by intro S; have := hl S; omega)
  exact ((hu'.add hd' (by intro S; have := hl S; omega)).add ho' hl).congr
    (by intro S; unfold rate; ring)

theorem Sized.read_den (h : Sized n r v) (s : Fin n → C) :
    Read width (denominator r s v) (fun S => den*6 * (rate r s S * col width v S)) :=
  (h.read_rate s).scale (h.rateLimit s)

end Mott.Walk.Lanes
