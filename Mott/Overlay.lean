module

public import Mott.DigitSteps

/-! Mark every forbidden identification of two visited sites without assuming converse tests. -/

@[expose] public section
noncomputable section

open Classical Finset Mott.Walk.Lanes Mott.Walk.Plan.Envelope

namespace Mott.Walk.Plan.Grid

variable {a b d : Dir} {p u v w : Word} {n m i j k x y g s : ℕ} {r : Rates} {G : ℝ}

def high (i x : ℕ) := (lane 64 i x).testBit 63

theorem high_value {x : ℕ} (hx : x < 2^64) :
    x.testBit 63 = true ↔ 2^63 ≤ x := by
  by_cases h : x < 2^63
  · rw [Nat.testBit_eq_false_of_lt h,iff_false_right (not_le.mpr h)]; decide
  have hd : x / 2^63 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [Nat.testBit_eq_decide_div_mod_eq,hd,iff_true_right (le_of_not_gt h)]; decide

def top (m : ℕ) := repeatValue m (2^63)
def pulse (m x : ℕ) := repeatValue m (2^63-1) + x

theorem top_high (hi : i < 6^m) : high i (top m) := by
  rw [high,top,repeat_read hi (by decide)]
  decide

theorem pulse_high (hi : i < 6^m) (hx : ∀ j < 6^m, lane 64 j x < 2^63) :
    high i (pulse m x) = true ↔ lane 64 i x ≠ 0 := by
  have he (j) (hj : j < 6^m) :
      lane 64 j (repeatValue m (2^63-1)) + lane 64 j x < 2^64 := by
    rw [repeat_read hj (by decide)]
    have := hx j hj
    omega
  rw [high,pulse,high_value (lane_lt 64 _ _),lane_add he hi,repeat_read hi (by decide)]
  omega

theorem bit_extract (h : k ≤ 63) (i x : ℕ) :
    (lane 64 i (x >>> (63-k))).testBit k = high i x := by
  rw [high,lane_right,lane_right,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  simp [show k < 64 by omega,show 63-k+(64*i+k) = 64*i+63 by omega]

theorem bit_in_union {f : Fin n → ℕ} (a : Fin n) (h : (lane 64 i (f a)).testBit k) :
    (lane 64 i (unite f)).testBit k := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    change (lane 64 i (unite (fun j : Fin n => f j.castSucc) ||| f (Fin.last n))).testBit k = _
    rw [lane_or,Nat.testBit_or,Bool.or_eq_true]
    induction a using Fin.lastCases with
    | last => exact Or.inr h
    | cast a => exact Or.inl (ih (f := fun j => f j.castSucc) a h)

def alert (p : Word) (m a b : ℕ) :=
  (pulse m (places p m a ^^^ places p m b) &&& top m) >>> (63-slot a b)

def deny (p : Word) (m : ℕ) :=
  unite fun a : Fin (p.length+m+1) => unite fun b : Fin (p.length+m+1) =>
    if b.val < a.val ∧ b.val%2 = a.val%2 then alert p m a.val b.val else 0

theorem alert_set (h : w.length = m) (hm : p.length+m < 15)
    (hi : i ≤ p.length + m) (hj : j ≤ p.length+m) (hs : slot i j ≤ 63)
    (hn : finish ((p++w).take i) ≠ finish ((p++w).take j)) :
    (lane 64 (index w) (alert p m i j)).testBit (slot i j) := by
  have hw : index w < 6^m := h ▸ index_lt w
  have hl (z : ℕ) (hz : z < 6^m) :
      lane 64 z (places p m i ^^^ places p m j) < 2^63 := by
    rw [lane_xor]
    exact Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow (places_bound hi hm.le hz)
      (places_bound hj hm.le hz)) (by decide)
  rw [alert,bit_extract hs,high,lane_and,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨(pulse_high hw hl).mpr ?_,top_high hw⟩
  rw [lane_xor,places_read p h hi hm.le,places_read p h hj hm.le,Ne,Nat.xor_eq_zero_iff]
  exact fun he => hn (decode (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) he)

theorem identifies {b : ℕ} (h : w.length = m) (hm : p.length+m < 15)
    (hk : k ≤ p.length+m+1) (he : lane 64 (index w) (deny p m) &&& b = 0) :
    Matches (p++w) k b := by
  intro i j ht
  obtain ⟨hji,hpar,hb⟩ := ht
  by_contra hn
  have hs := slot_fits ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ hji hpar
  change slot i.val j.val < 49 at hs
  have hb' : (lane 64 (index w) (deny p m)).testBit (slot i.val j.val) := by
    apply bit_in_union (f := fun a : Fin (p.length+m+1) =>
      unite fun c : Fin (p.length+m+1) =>
        if c.val < a.val ∧ c.val%2 = a.val%2 then alert p m a.val c.val else 0)
      ⟨i.val,by omega⟩
    refine bit_in_union ⟨j.val,by omega⟩ ?_
    rw [ite_eq_left (And.intro hji hpar)]
    exact alert_set (i := i.val) (j := j.val) h hm (by omega) (by omega) (by omega) hn
  have hz := congrArg (fun q => Nat.testBit q (slot i.val j.val)) he
  simp only [Nat.testBit_and,hb,hb',Bool.true_and,Nat.zero_testBit] at hz
  contradiction

def conflict (p : Word) (m b : ℕ) :=
  pulse m (deny p m &&& repeatValue m b)

theorem conflict_clear {b : ℕ} (h : w.length = m) (hm : p.length+m < 15)
    (hk : k ≤ p.length+m+1) (hb : b < 2^63)
    (hc : high (index w) (conflict p m b) = false) : Matches (p++w) k b := by
  have hi : index w < 6^m := h ▸ index_lt w
  have hb' : b < 2^64 := by omega
  have hl (j : ℕ) (hj : j < 6^m) :
      lane 64 j (deny p m &&& repeatValue m b) < 2^63 := by
    rw [lane_and,repeat_read hj hb']
    exact Nat.and_le_right.trans_lt hb
  apply identifies h hm hk
  by_contra hn
  have ht := (pulse_high hi hl).mpr (by rwa [lane_and,repeat_read hi hb'])
  exact Bool.false_ne_true (hc.symm.trans ht)

end Mott.Walk.Plan.Grid
