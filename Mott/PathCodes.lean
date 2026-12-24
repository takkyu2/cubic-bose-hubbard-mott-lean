module

public import Mott.Reorient

/-! An injective biased radix-32 code for positions on a short cubic-lattice walk. -/

@[expose] public section
noncomputable section

open Classical Finset Mott.Walk.Lanes Mott.Walk.Plan.Envelope

namespace Mott.Walk.Plan.Grid

variable {a b d : Dir} {p u v w : Word} {n m i j k x y g s : ℕ} {r : Rates} {G : ℝ}

/-- For at most 15 steps the three coordinates lie strictly
within half the radix 32. The bias permits unsigned addition. -/
def hopCode (d : Dir) : ℕ :=
  match d.val with
  | 0 => 1025
  | 1 => 1023
  | 2 => 1056
  | 3 => 992
  | 4 => 2048
  | _ => 0

theorem hop_max : ∀ d : Dir, hopCode d ≤ 2048 := by decide +kernel

def number (w : Word) := (w.map hopCode).sum

def position (w : Word) := number w + 1024*(15-w.length)

theorem number_snoc (w : Word) (d : Dir) :
    number (w++[d]) = number w + hopCode d := by simp [number]

theorem number_max (w : Word) : number w ≤ 2048*w.length := by
  induction w using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton w d ih =>
    rw [number_snoc,List.length_append,List.length_singleton]
    have := hop_max d
    omega

theorem position_max (h : w.length ≤ 15) : position w < 2^15 := by
  have := number_max w
  unfold position
  omega

theorem hop_value : ∀ d : Dir, (hopCode d:ℤ) = 1024 + Walk.step d 0 +
    32*Walk.step d 1 + 1024*Walk.step d 2 := by
  decide +kernel

theorem number_value (w : Word) :
    (number w:ℤ) = 1024*w.length + finish w 0 + 32*finish w 1 + 1024*finish w 2 := by
  induction w with
  | nil => simp [number,finish]
  | cons d w ih =>
    have h : finish (d::w) = Walk.step d + finish w := by simp [finish]
    have he : number (d::w) = hopCode d + number w := by simp [number]
    rw [he,h,Nat.cast_add,ih,hop_value,List.length_cons]
    simp only [Pi.add_apply,Nat.cast_add,Nat.cast_one]; ring

theorem position_value (h : w.length ≤ 15) :
    (position w:ℤ) = 15360 + finish w 0 + 32*finish w 1 + 1024*finish w 2 := by
  rw [position,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h,number_value]
  push_cast; ring

theorem coordinate (w : Word) (a : Fin 3) :
    -(w.length:ℤ) ≤ finish w a ∧ finish w a ≤ w.length := by
  induction w with
  | nil => simp [finish]
  | cons d w ih =>
    have h : finish (d::w) = Walk.step d + finish w := by simp [finish]
    have hb : ∀ (d : Dir) (i : Fin 3), -1 ≤ Walk.step d i ∧ Walk.step d i ≤ 1 :=
      by decide +kernel
    rw [h,List.length_cons,Pi.add_apply]
    have := hb d a
    omega

theorem decode (hu : u.length ≤ 15) (hv : v.length ≤ 15) (h : position u = position v) :
    finish u = finish v := by
  have he : (position u:ℤ) = (position v:ℤ) := by exact_mod_cast h
  rw [position_value hu,position_value hv] at he
  have := coordinate u 0
  have := coordinate v 0
  have := coordinate u 1
  have := coordinate v 1
  funext a
  fin_cases a
  · change finish u 0 = finish v 0; omega
  · change finish u 1 = finish v 1; omega
  · change finish u 2 = finish v 2; omega

theorem decode_index (hi : i < 6^m) : ∃ w : Word, w.length = m ∧ index w = i := by
  induction m generalizing i with
  | zero =>
    rw [pow_zero] at hi
    exact ⟨[],rfl,by rw [index_nil]; omega⟩
  | succ m ih =>
    have h6 : i / 6^m < 6 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
      rwa [pow_succ'] at hi)
    obtain ⟨w,hw,he⟩ := ih (Nat.mod_lt i (by positivity))
    refine ⟨⟨_,h6⟩::w,by simp [hw],?_⟩
    rw [index_cons,hw,he,mul_comm,add_comm]
    exact Nat.mod_add_div _ _

def repeatValue (m x : ℕ) := spread 64 x m

theorem repeat_read (hi : i < 6^m) (hx : x < 2^64) :
    lane 64 i (repeatValue m x) = x := by
  rw [repeatValue,spread_eq (by decide),lane_tile (by decide) hi hx]

def stepValue (p : Word) (m t : ℕ) :=
  if h : t < p.length then repeatValue m (hopCode p[t])
  else fillDigit m (p.length+m-1-t) (fun d => repeatValue m (hopCode d))

theorem hop_read (hi : i < 6^m) (a : Dir) :
    lane 64 i (repeatValue m (hopCode a)) = hopCode a :=
  repeat_read hi (by have := hop_max a; omega)

end Mott.Walk.Plan.Grid
