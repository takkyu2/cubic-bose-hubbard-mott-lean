module

public import Mott.Quotes
public import Mott.Range

/-! Assembly of packet witnesses into a uniform bound at the empty word. -/

@[expose] public section
noncomputable section

open Classical Finset Mott.Walk.Lanes Mott.Walk.Plan.Envelope

namespace Mott.Walk.Plan.Grid

variable {a b d : Dir} {p u v w : Word} {n m i j k x y g s : ℕ} {r : Rates} {G : ℝ}

variable {F : Word → ℕ}

def slice (m x : ℕ) (d : Dir) :=
  (x >>> (64*(d.val*6^m))) &&& ((1 <<< (64*6^m))-1)

theorem unslice (d : Dir) (h : Bounded F (p++[d]) m (slice m x d)) :
    Bounded F (p++[d]) m (x >>> (64*(d.val*6^m))) := by
  intro w hw
  have ht := h w hw
  have hi : index w < 6^m := hw ▸ index_lt w
  rw [slice,lane_and,lane_low_mask,ite_eq_left hi,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (lane_lt _ _ _)] at ht
  exact ht

theorem together
    (h0 : Bounded F (p++[0]) m (slice m x 0))
    (h1 : Bounded F (p++[1]) m (slice m x 1))
    (h2 : Bounded F (p++[2]) m (slice m x 2))
    (h3 : Bounded F (p++[3]) m (slice m x 3))
    (h4 : Bounded F (p++[4]) m (slice m x 4))
    (h5 : Bounded F (p++[5]) m (slice m x 5)) :
    Bounded F p (m+1) x := by
  apply Bounded.join
  intro d
  apply unslice
  fin_cases d
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem close {P : ℕ → Prop} (h : P 0) (hs : ∀ i, P i → P (i+1))
    (hx : ∀ i, P i → Bounded (run r G n i) [] 0 x) : Certified r G := by
  apply certified (n := n) (x := lane 64 0 x)
  intro i
  exact hx i (Nat.rec h hs i) [] rfl

end Mott.Walk.Plan.Grid
