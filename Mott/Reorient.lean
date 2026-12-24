module

public import Mott.RepeatSix

/-! Pull back packet upper bounds along a signed permutation of all unobserved directions. -/

@[expose] public section
noncomputable section

open Classical Finset Mott.Walk.Lanes Mott.Walk.Plan.Envelope

namespace Mott.Walk.Plan.Grid

variable {a b d : Dir} {p u v w : Word} {n m i j k x y g s : ℕ} {r : Rates} {G : ℝ}

def turnDigit (m j : ℕ) (f : Frame) (x : ℕ) :=
  fillDigit m j fun d =>
    (x >>> (64*((f.letter d).val*6^j))) <<< (64*(d.val*6^j))

theorem index_edit (u v : Word) (a b : Dir) :
    index (u++a::v) - a.val*6^v.length + b.val*6^v.length =
      index (u++b::v) := by
  simp only [index_append,index_cons,List.length_cons]
  omega

theorem turnDigit_word (u v : Word) (a : Dir) (f : Frame) (x : ℕ)
    (hm : (u ++ a::v).length = m) :
    lane 64 (index (u ++ a::v)) (turnDigit m v.length f x) =
      lane 64 (index (u ++ f.letter a::v)) x := by
  have hl : ¬ index (u ++ a::v) < a.val*6^v.length := by
    rw [index_append,index_cons]
    omega
  rw [turnDigit,fillDigit_word _ _ _ _ hm,lane_up,ite_eq_right hl,lane_down,index_edit]

def turnWords (m : ℕ) (f : Frame) (x : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) x fun j y => turnDigit m j f y

theorem turnWords_suffix (u v : Word) (f : Frame) (x : ℕ) (h : (u++v).length = m) :
    lane 64 (index (u++v)) (turnWords m f x v.length) =
      lane 64 (index (u++f.act v)) x := by
  induction v generalizing u with
  | nil => rfl
  | cons a v ih =>
    change lane 64 _ (turnDigit m v.length f (turnWords m f x v.length)) = _
    rw [turnDigit_word _ _ _ _ _ h]
    simpa [Frame.act] using ih (u++[f.letter a]) (by simp at h ⊢; omega)

theorem turnWords_at (w : Word) (f : Frame) (x : ℕ) (hw : w.length = m) :
    lane 64 (index w) (turnWords m f x m) = lane 64 (index (f.act w)) x := by
  simpa [hw] using turnWords_suffix [] w f x (by simpa using hw)

theorem Bounded.turn (f : Frame) (h : Bounded (run r G n i) (f.act p) m x) :
    Bounded (run r G n i) p m (turnWords m f x m) := by
  intro w hw
  rw [turnWords_at w f _ hw,← symmetric r G n i f,Frame.act_append]
  apply h
  simpa using hw

/-- Applying a frame needs a single equality on the transformed prefix.
All suffixes are reindexed by whole digits. -/
theorem rewire (f : Frame) (he : f.act p = u) (h : Bounded (run r G n i) u m x)
    (hy : turnWords m f x m = y) : Bounded (run r G n i) p m y := by
  subst y u
  exact h.turn f

end Mott.Walk.Plan.Grid
