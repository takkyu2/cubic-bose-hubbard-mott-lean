module

public import Mott.BitEvent

/-! Selectors for upward and downward segments simultaneously across all event-ordering cuts. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

/-- Pointwise correctness of a Boolean selector for lane i. -/
def Shows (w i x : ℕ) (p : Prop) := lane w i x = flag w p

variable {p q : Prop}

theorem Shows.zero (w i : ℕ) : Shows w i 0 False := by simp [Shows,flag]

theorem Shows.and (h : Shows w i x p) (e : Shows w i y q) :
    Shows w i (x &&& y) (p ∧ q) := by
  unfold Shows at *
  rw [lane_and,h,e]
  by_cases hp : p <;> by_cases hq : q <;> simp [flag,hp,hq]

theorem Shows.or (h : Shows w i x p) (e : Shows w i y q) :
    Shows w i (x ||| y) (p ∨ q) := by
  unfold Shows at *
  rw [lane_or,h,e]
  by_cases hp : p <;> by_cases hq : q <;> simp [flag,hp,hq]

theorem Shows.iff (h : Shows w i x p) (e : p ↔ q) : Shows w i x q := (propext e) ▸ h

theorem Shows.not (h : Shows w i x p) (hw : 0 < w) (hi : i < n) :
    Shows w i (mask w n w ^^^ x) (¬p) := by
  unfold Shows at *
  rw [lane_xor,lane_mask hw hi le_rfl,h]
  by_cases hp : p <;> simp [flag,hp]

theorem Shows.guard (p : Prop) [Decidable p] (h : Shows w i x q) :
    Shows w i (if p then x else 0) (p ∧ q) := by
  by_cases hp : p
  · simpa [hp] using h
  simpa [hp] using Shows.zero w i

theorem Shows.select (h : Shows w i x p) [Decidable p] (y : ℕ) :
    lane w i (y &&& x) = if p then lane w i y else 0 := by
  unfold Shows at h
  rw [lane_and,h]
  by_cases hp : p <;> simp [hp,flag,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (lane_lt w i y)]

theorem Shows.of_flag [Decidable p] (h : lane w i x = flag w p) : Shows w i x p := by
  by_cases hp : p <;> simpa [Shows,flag,hp] using h

def unite {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  Nat.rec (motive := fun n => (Fin n → ℕ) → ℕ) (fun _ => 0)
    (fun k u g => u (fun i => g i.castSucc) ||| g (Fin.last k)) n f

theorem shows_unite {f : Fin n → ℕ} {P : Fin n → Prop}
    (h : ∀ j, Shows w i (f j) (P j)) : Shows w i (unite f) (∃ j, P j) := by
  induction n with
  | zero => simpa [unite] using Shows.zero w i
  | succ n ih =>
    change Shows w i (unite (fun j : Fin n => f j.castSucc) ||| f (Fin.last n)) _
    refine ((ih (fun j : Fin n => h j.castSucc)).or (h _)).iff ?_
    constructor
    · rintro (⟨j,hj⟩|hj)
      · exact ⟨_,hj⟩
      exact ⟨_,hj⟩
    rintro ⟨j,hj⟩
    induction j using Fin.lastCases with
    | last => exact Or.inr hj
    | cast j => exact Or.inl ⟨_,hj⟩

def upMask (w : ℕ) (i : Fin n) :=
  present w (n+1) i.val &&& stripe w (n+1) (i.val+1)

def downMask (w : ℕ) (i : Fin n) :=
  stripe w (n+1) i.val &&& present w (n+1) (i.val+1)

theorem shows_up (hw : 0 < w) (S : Done n) (i : Fin n) :
    Shows w (addr S) (upMask w i) (i ∈ up S) := by
  rw [mem_up]
  apply Shows.and
  · exact Shows.of_flag (read_present hw S i.castSucc)
  exact Shows.of_flag (read_stripe hw S i.succ)

theorem shows_down (hw : 0 < w) (S : Done n) (i : Fin n) :
    Shows w (addr S) (downMask w i) (i ∈ down S) := by
  rw [mem_down]
  apply Shows.and
  · exact Shows.of_flag (read_stripe hw S i.castSucc)
  exact Shows.of_flag (read_present hw S i.succ)

end Mott.Walk.Lanes
