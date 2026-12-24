module

public import Mott.Radix

/-! Radix-six tiling and selectors for whole digits of a packet. -/

@[expose] public section
noncomputable section

open Classical Finset Mott.Walk.Lanes Mott.Walk.Plan.Envelope

namespace Mott.Walk.Plan.Grid

variable {a b d : Dir} {p u v w : Word} {n m i j k x y g s : ℕ} {r : Rates} {G : ℝ}

def stretch (b x : ℕ) :=
  let y := x + (x <<< b) + (x <<< (2*b))
  y + (y <<< (3*b))

def spread (b x : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) x fun i y => stretch (b*6^i) y

theorem tile_mul {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (x a : ℕ) :
    tile (b*c) a (tile b c x) = tile b (c*a) x := by
  unfold tile
  rw [mul_assoc]
  congr 1
  have he := ones_mul hb c
  have ha := ones_mul (Nat.mul_pos hb hc) a
  rw [pow_mul] at ha
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^b-1 by have := base_gt hb; omega)
  apply Nat.add_right_cancel (m := 1)
  rw [ones_mul hb (c*a),pow_mul,← ha,mul_right_comm]
  have ho : (2^b)^c - 1 = ones b c * (2^b - 1) := by omega
  rw [ho,mul_comm (ones _ a)]

theorem stretch_eq {b : ℕ} (hb : 0 < b) (x : ℕ) : stretch b x = tile b 6 x := by
  have h : ones b 0 = 0 := by simp [ones]
  simp only [stretch,tile,Nat.shiftLeft_eq,mul_comm 2 b,mul_comm 3 b,pow_mul]
  rw [ones_step hb 5,ones_step hb 4,ones_step hb 3,ones_step hb 2,
    ones_step hb 1,ones_step hb 0,h]
  ring

theorem spread_eq {b : ℕ} (hb : 0 < b) (x n : ℕ) : spread b x n = tile b (6^n) x := by
  induction n with
  | zero =>
    have h : ones b 0 = 0 := by simp [ones]
    have ht : ones b 1 = 1 := by simpa only [h,mul_zero,add_zero] using ones_step hb 0
    simp [spread,tile,ht]
  | succ n ih =>
    change stretch (b*6^n) (spread b x n) = _
    rw [stretch_eq (by positivity),ih,tile_mul hb (by positivity),pow_succ]

theorem spread_mod {b : ℕ} (hb : 0 < b) (hx : x < 2^(64*b)) (hi : i < b*6^n) :
    lane 64 i (spread (64*b) x n) = lane 64 (i%b) x := by
  rw [spread_eq (by positivity),← lane_block hb,lane_tile (by positivity)
    ((Nat.div_lt_iff_lt_mul hb).mpr (by rwa [mul_comm])) hx]

def bar (m j : ℕ) (a : Dir) :=
  spread (64*6^(j+1)) (((1 <<< (64*6^j))-1) <<< (64*(a.val*6^j))) (m-(j+1))

theorem bar_size (j : ℕ) (a : Dir) :
    ((1 <<< (64*6^j))-1) <<< (64*(a.val*6^j)) < 2^(64*6^(j+1)) := by
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul]
  have hn := Nat.mul_le_mul_right (6^j) a.isLt
  rw [Nat.succ_mul] at hn
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide))
    (by positivity)) ?_
  rw [← pow_add,← mul_add,pow_succ']
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem bar_at (hj : j < m) (hi : i < 6^m) (a : Dir) :
    Shows 64 i (bar m j a) (i / 6^j % 6 = a.val) := by
  have hp : 0 < (6:ℕ)^j := by positivity
  have hu : i < 6^(j+1)*6^(m-(j+1)) := by
    rw [← pow_add,Nat.add_sub_cancel' hj]; exact hi
  apply Shows.of_flag
  rw [bar,spread_mod (by positivity) (bar_size j a) hu,lane_up,lane_low_mask,
    pow_succ,← Nat.mod_mul_right_div_self,flag]
  have he : i % (6^j*6) / 6^j = a.val ↔
      a.val*6^j ≤ i % (6^j*6) ∧ i % (6^j*6) < a.val*6^j + 6^j := by
    rw [← Nat.succ_mul,← Nat.div_lt_iff_lt_mul hp,← Nat.le_div_iff_mul_le hp]
    omega
  split_ifs <;> omega

def fillDigit (m j : ℕ) (f : Dir → ℕ) :=
  acc fun d : Dir => f d &&& bar m j d

theorem fillDigit_at (hj : j < m) (hi : i < 6^m) (f : Dir → ℕ) (a : Dir)
    (ha : i / 6^j % 6 = a.val) : lane 64 i (fillDigit m j f) = lane 64 i (f a) := by
  have he (t : ℕ) (ht : t < 6^m) (d : Dir) (hd : t / 6^j % 6 = d.val) :
      (∑ b : Dir, lane 64 t (f b &&& bar m j b)) = lane 64 t (f d) := by
    rw [sum_eq_single d]
    · rw [(bar_at hj ht d).select,ite_eq_left hd]
    · intro b _ hb
      rw [(bar_at hj ht b).select,ite_eq_right (by simpa [hd,Fin.val_inj] using Ne.symm hb)]
    · simp
  rw [fillDigit,lane_acc _ hi,he _ hi a ha]
  intro t ht
  rw [he t ht ⟨_,Nat.mod_lt (t / 6^j) (by decide)⟩ rfl]
  exact lane_lt _ _ _

theorem pick_digit (u v : Word) (a : Dir) :
    index (u ++ a::v) / 6^v.length % 6 = a.val := by
  rw [show u ++ a::v = (u++[a]) ++ v by simp,index_cut,index_snoc,
    mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt a.isLt]

theorem fillDigit_word (u v : Word) (a : Dir) (f : Dir → ℕ) (hm : (u ++ a::v).length = m) :
    lane 64 (index (u ++ a::v)) (fillDigit m v.length f) =
      lane 64 (index (u ++ a::v)) (f a) := by
  exact fillDigit_at (by simp at hm; omega) (hm ▸ index_lt _) _ _ (pick_digit u v a)

end Mott.Walk.Plan.Grid
