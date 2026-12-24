module

public import Mott.Flags

/-! All-cut exclusion, marking, and exact lane-wise finite summation for the event-ordering recurrence. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

variable {C : Type} [DecidableEq C]

/-- Downward lines cannot share their site with any other active line. -/
def bad (w : ℕ) (s : Fin n → C) : ℕ :=
  unite fun i : Fin n => downMask w i &&& unite fun j : Fin n =>
    if i ≠ j ∧ s j = s i then upMask w j ||| downMask w j else 0

def accept (w : ℕ) (s : Fin n → C) := mask w (2^(n+1)) w ^^^ bad w s

theorem shows_bad (hw : 0 < w) (s : Fin n → C) (S : Done n) :
    Shows w (addr S) (bad w s) (¬ allowed s S) := by
  have h := shows_unite (fun i : Fin n => (shows_down hw S i).and
    (shows_unite (fun j : Fin n => Shows.guard (i ≠ j ∧ s j = s i)
      ((shows_up hw S j).or (shows_down hw S j)))))
  apply h.iff
  simp only [allowed,decide_eq_true_eq,mem_union]
  grind

theorem shows_accept (hw : 0 < w) (s : Fin n → C) (S : Done n) :
    Shows w (addr S) (accept w s) (allowed s S) :=
  ((shows_bad hw s S).not hw (addr_lt S)).iff not_not

def activeBefore (w : ℕ) (s : Fin n → C) (i : Fin n) :=
  unite fun j : Fin n => if j < i ∧ s j = s i then upMask w j else 0

def activeAfter (w : ℕ) (s : Fin n → C) (i : Fin n) :=
  unite fun j : Fin n => if i < j ∧ s j = s i then upMask w j else 0

theorem shows_before (hw : 0 < w) (s : Fin n → C) (S : Done n) (i : Fin n) :
    Shows w (addr S) (activeBefore w s i) (∃ j ∈ group s S i, j < i) := by
  refine (shows_unite (fun j : Fin n =>
    Shows.guard (j < i ∧ s j = s i) (shows_up hw S j))).iff ?_
  simp only [group,mem_filter]
  grind

theorem shows_after (hw : 0 < w) (s : Fin n → C) (S : Done n) (i : Fin n) :
    Shows w (addr S) (activeAfter w s i) (∃ j ∈ group s S i, i < j) := by
  refine (shows_unite (fun j : Fin n =>
    Shows.guard (i < j ∧ s j = s i) (shows_up hw S j))).iff ?_
  simp only [group,mem_filter]
  grind

def acc {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  Nat.rec (motive := fun n => (Fin n → ℕ) → ℕ) (fun _ => 0)
    (fun k v g => v (fun i => g i.castSucc) + g (Fin.last k)) n f

theorem lane_acc {f : Fin n → ℕ}
    (h : ∀ i < a, (∑ j, lane w i (f j)) < 2^w) (hi : i < a) :
    lane w i (acc f) = ∑ j, lane w i (f j) := by
  induction n generalizing i with
  | zero => simp [acc]
  | succ n ih =>
    have hf (k) (hk : k < a) : (∑ j : Fin n, lane w k (f j.castSucc)) < 2^w := by
      have hh := h k hk
      rw [Fin.sum_univ_castSucc] at hh; omega
    change lane w i (acc (fun j : Fin n => f j.castSucc) + f (Fin.last n)) = _
    rw [Fin.sum_univ_castSucc,lane_add (n := a) _ hi,ih hf hi]
    intro k hk
    rw [ih hf hk]
    have hh := h k hk
    rwa [Fin.sum_univ_castSucc] at hh

theorem read_acc {k : ℕ} {f : Fin k → ℕ} {F : Done n → Fin k → ℕ}
    (he : ∀ S j, lane w (addr S) (f j) = F S j)
    (h : ∀ S, (∑ j, F S j) < 2^w) (S : Done n) :
    lane w (addr S) (acc f) = ∑ j, F S j := by
  rw [lane_acc _ (addr_lt S)]
  · exact sum_congr rfl fun j _ => he _ j
  intro i hi
  obtain ⟨T,hT⟩ := (address_bij (n+1)).surjective ⟨i,hi⟩
  have hh : addr T = i := congrArg Fin.val hT
  rw [← hh]
  simpa only [he] using h T

end Mott.Walk.Lanes
