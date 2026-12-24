module

public import Mott.Cheque

/-! Deferred suffixes, positive packets and disjunctive coverage of all direction choices. -/

@[expose] public section
noncomputable section

open Classical Finset Mott.Walk.Lanes Mott.Walk.Plan.Envelope

namespace Mott.Walk.Plan.Grid

variable {a b d : Dir} {p u v w : Word} {n m i j k x y g s : ℕ} {r : Rates} {G : ℝ}

variable {F : Word → ℕ} {z : ℕ}

/-- The cost of a block of k sites leaves a suffix shorter by k.
If k is larger than the fixed prefix, leading free directions disappear. -/
def After (F : Word → ℕ) (p : Word) (m k y : ℕ) :=
  ∀ w : Word, w.length = m → F ((p++w).drop k) ≤ lane 64 (index w) y

theorem front (hk : k ≤ p.length) (h : Bounded F (p.drop k) m y) : After F p m k y := by
  intro w hw
  rw [List.drop_append_of_le_length hk]
  exact h w hw

def repeatTail (m j y : ℕ) := spread (64*6^j) y (m-j)

theorem back (hk : p.length ≤ k) (hj : j = m-(k-p.length)) (hy : small j y)
    (h : Bounded F [] j y) : After F p m k (repeatTail m j y) := by
  intro w hw
  have ht : (w.drop (k-p.length)).length = j := by rw [List.length_drop,hw,hj]
  have hz := h _ ht
  rw [List.nil_append] at hz
  have hs := small_range hy
  rw [← pow_mul] at hs
  have hi : index w < 6^j * 6^(m-j) := by
    rw [← pow_add,Nat.add_sub_cancel' (show j ≤ m by omega),← hw]
    exact index_lt w
  have he : (p++w).drop k = w.drop (k-p.length) := by
    have hd : (p++w).drop p.length = w := List.drop_left
    rw [← show ((p++w).drop p.length).drop (k-p.length) = w.drop (k-p.length) by rw [hd],
      List.drop_drop,Nat.add_sub_cancel' hk]
  rw [he,repeatTail,spread_mod (by positivity) hs hi,
    hj,← hw,index_drop]
  exact hz

def Covered (F : Word → ℕ) (p : Word) (m x bits : ℕ) :=
  ∀ w : Word, w.length = m → high (index w) bits → F (p++w) ≤ lane 64 (index w) x

theorem Covered.union {u v : ℕ} (a : Covered F p m x u) (b : Covered F p m x v) :
    Covered F p m x (u ||| v) := by
  intro w hw h
  rw [high,lane_or,Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (a w hw) (b w hw)

def allHigh (m z : ℕ) := (z &&& top m) == top m

theorem Covered.full (a : Covered F p m x z) (hc : allHigh m z) : Bounded F p m x := by
  intro w hw
  have hi : index w < 6^m := hw ▸ index_lt w
  apply a w hw
  have he := top_high hi
  have he' : z &&& top m = top m := eq_of_beq hc
  have h : high (index w) (z &&& top m) := he'.symm ▸ he
  rw [high,lane_and,Nat.testBit_and,Bool.and_eq_true] at h
  exact h.1

/-- A complete positive packet, suitable for the zeroth iteration. -/
def bright (m x : ℕ) := small m x && allHigh m (pulse m x)

theorem start (r : Rates) (G : ℝ) (n : ℕ) (p : Word) (h : bright m x) :
    Bounded (run r G n 0) p m x := by
  obtain ⟨hx,hz⟩ := (Bool.and_eq_true _ _).mp h
  refine Covered.full (z := pulse m x) ?_ hz
  intro w hw hp
  have hi : index w < 6^m := hw ▸ index_lt w
  have hh (j) (hj : j < 6^m) : lane 64 j x < 2^63 :=
    (fit_bound (by decide) hj (by decide) hx).trans (by decide)
  exact Nat.one_le_iff_ne_zero.mpr ((pulse_high hi hh).mp hp)

end Mott.Walk.Plan.Grid
