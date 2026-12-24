module

public import Mott.TotalRate

/-! Compute a four-bit threshold comparison and choose a value in each lane independently. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

variable {P : Done n → Prop} {F G : Done n → ℕ}

def mux (bits x y : ℕ) := ((x ^^^ y) &&& bits) ^^^ y

theorem mux_ok {p : Prop} (h : Shows w i z p) [Decidable p] (x y : ℕ) :
    lane w i (mux z x y) = if p then lane w i x else lane w i y := by
  rw [mux,lane_xor,h.select,lane_xor]
  split <;> simp

theorem Valid.mux [DecidablePred P] (h : Valid w z P)
    (hx : Read w x F) (hy : Read w y G) :
    Read w (Lanes.mux z x y) (fun S => if P S then F S else G S) := by
  intro S
  dsimp only [col]
  rw [mux_ok (h S)]
  split
  · exact hx S
  exact hy S

def atLeast (n c k : ℕ) :=
  ((1 <<< width)-1) * chunk width (2^(n+1)) 4 1 (c + tile width (2^(n+1)) (16-k))

theorem threshold (a k : ℕ) (ha : a ≤ 15) (hk : k ≤ 15) :
    ((a+(16-k)) >>> 4) % 2^1 = if k ≤ a then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  norm_num
  split <;> omega

theorem Read.atLeast (h : Read width x F) (hb : ∀ S, F S ≤ 15) (hk : a ≤ 15) :
    Valid (n := n) width (Lanes.atLeast n x a) (fun S => a ≤ F S) := by
  have he : Read width (tile width (2^(n+1)) (16-a)) (fun _ : Done n => 16-a) :=
    fun S => lane_tile width_pos (addr_lt S) (lt_of_le_of_lt (Nat.sub_le 16 _) (by decide))
  have h₁ := h.add he (by intro S; have := hb S; unfold width; omega)
  have h₂ : Read width (chunk width (2^(n+1)) 4 1 (x + tile width (2^(n+1)) (16-a)))
      (fun S => if a ≤ F S then 1 else 0) := by
    intro S
    have hh := h₁ S
    unfold col at hh ⊢
    rw [lane_chunk width_pos (addr_lt S) (by decide),hh]
    exact threshold _ _ (hb S) hk
  have h₃ := h₂.scale (a := (1 <<< width)-1) (by intro S; split <;> decide)
  intro S
  have hh := h₃ S
  rw [Nat.shiftLeft_eq 1 width,one_mul] at hh
  unfold Shows flag
  change col width (((1 <<< width)-1)*_) S = _
  rw [Nat.shiftLeft_eq 1 width,one_mul,hh]
  by_cases hS : a ≤ F S <;> simp [hS]

/-- Piecewise linear update indexed by the count in each lane. -/
def byCount (n c : ℕ) (f : ℕ → ℕ) (k : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun j t => mux (atLeast n c (j+1)) (f (j+1)) t) k

theorem byCount_ok {f : ℕ → ℕ} {a : ℕ} {H : ℕ → Done n → ℕ}
    (h : Read width x F) (hb : ∀ S, F S ≤ 15) (ha : a ≤ 15)
    (hh : ∀ k ≤ a, Read width (f k) (H k)) :
    Read width (byCount n x f a) (fun S => H (min a (F S)) S) := by
  induction a with
  | zero => simpa [byCount] using hh 0 le_rfl
  | succ a ih =>
    have he := ih (by omega) (fun k hk => hh k (by omega))
    apply ((h.atLeast hb ha).mux (hh (a+1) le_rfl) he).congr
    intro S
    split
    · next h => rw [min_eq_left h]
    · next h => rw [min_eq_right (by omega : F S ≤ a),min_eq_right (by omega : F S ≤ a+1)]

end Mott.Walk.Lanes
