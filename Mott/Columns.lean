module

public import Mott.Mask

/-! Simultaneous arithmetic on the complete event cube, with explicit bounds on every intermediate field. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

def col (w x : ℕ) (S : Done n) := lane w (addr S) x

def Read (w x : ℕ) (f : Done n → ℕ) := ∀ S, col w x S = f S
def Valid (w x : ℕ) (P : Done n → Prop) := ∀ S, Shows w (addr S) x (P S)

theorem all_lanes {P : ℕ → Prop} (h : ∀ S : Done n, P (addr S)) :
    ∀ i < 2^(n+1), P i := by
  intro i hi
  obtain ⟨S,hS⟩ := (address_bij (n+1)).surjective ⟨i,hi⟩
  rw [← show addr S = i from congrArg Fin.val hS]
  exact h S

variable {f g : Done n → ℕ} {P Q : Done n → Prop}

theorem Read.refl (w x : ℕ) : Read (n := n) w x (col w x) := fun _ => rfl

theorem Read.zero (w : ℕ) : Read (n := n) w 0 (fun _ => 0) := fun _ => lane_zero _ _

theorem Read.congr (h : Read w x f) (e : ∀ S, f S = g S) : Read w x g :=
  fun S => (h S).trans (e S)

theorem Read.add (h : Read w x f) (k : Read w y g) (hb : ∀ S, f S + g S < 2^w) :
    Read w (x+y) (fun S => f S + g S) := by
  intro S
  dsimp only
  rw [col,lane_add _ (addr_lt S)]
  · rw [← h S,← k S]; rfl
  exact all_lanes (n := n) (fun T => by
    change col w x T + col w y T < _
    rw [h,k]; exact hb T)

theorem Read.scale (h : Read w x f) (hb : ∀ S, a * f S < 2^w) :
    Read w (a*x) (fun S => a * f S) := by
  intro S
  dsimp only
  rw [col,lane_mul _ (addr_lt S)]
  · rw [← h S]; rfl
  exact all_lanes (n := n) (fun T => by
    change a * col w x T < _
    rw [h]; exact hb T)

theorem Read.sub (h : Read w x f) (k : Read w y g) (hx : y ≤ x) (hb : ∀ S, g S ≤ f S) :
    Read w (x-y) (fun S => f S - g S) := by
  intro S
  dsimp only
  rw [col,lane_sub hx _ (addr_lt S)]
  · rw [← h S,← k S]; rfl
  exact all_lanes (n := n) (fun T => by
    change col w y T ≤ col w x T
    rw [h,k]; exact hb T)

theorem Read.sum {k : ℕ} {X : Fin k → ℕ} {F : Fin k → Done n → ℕ}
    (h : ∀ j, Read w (X j) (F j)) (hb : ∀ S, (∑ j, F j S) < 2^w) :
    Read w (acc X) (fun S => ∑ j, F j S) :=
  read_acc (F := fun S j => F j S) (fun S j => h j S) hb

theorem Read.covers {w x y : ℕ} (h : Read w x f) (k : Read w y g)
    (hw : 0 < w) (hg : ∀ S, g S < 2^(w-1)) (hc : Lanes.covers w (2^(n+1)) x y) :
    ∀ S, g S ≤ f S := by
  intro S
  rw [← h S,← k S]
  exact lane_covers hw (addr_lt S) (all_lanes (n := n) (fun T => (k T).trans_lt (hg T))) hc

theorem Valid.and (h : Valid w x P) (k : Valid w y Q) :
    Valid w (x &&& y) (fun S => P S ∧ Q S) := fun S => (h S).and (k S)

theorem Valid.or (h : Valid w x P) (k : Valid w y Q) :
    Valid w (x ||| y) (fun S => P S ∨ Q S) := fun S => (h S).or (k S)

theorem Valid.not (h : Valid w x P) (hw : 0 < w) :
    Valid w (mask w (2^(n+1)) w ^^^ x) (fun S => ¬ P S) :=
  fun S => (h S).not hw (addr_lt S)

theorem Valid.select [DecidablePred P] (h : Valid w x P) (k : Read w y f) :
    Read w (y &&& x) (fun S => if P S then f S else 0) := by
  intro S
  dsimp only
  rw [col,(h S).select,← k S]; rfl

theorem Valid.iff (h : Valid w x P) (e : ∀ S, P S ↔ Q S) : Valid w x Q :=
  fun S => (h S).iff (e S)

theorem present_ok (hw : 0 < w) (j : Event n) :
    Valid w (present w (n+1) j.val) (fun S : Done n => j ∈ S) :=
  fun S => Shows.of_flag (read_present hw S j)

theorem up_ok (hw : 0 < w) (j : Fin n) :
    Valid w (upMask w j) (fun S : Done n => j ∈ up S) := fun S => shows_up hw S _

theorem down_ok (hw : 0 < w) (j : Fin n) :
    Valid w (downMask w j) (fun S : Done n => j ∈ down S) := fun S => shows_down hw S _

end Mott.Walk.Lanes
