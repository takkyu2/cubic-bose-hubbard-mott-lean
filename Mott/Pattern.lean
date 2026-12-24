module

public import Mott.Table

/-! The event-ordering integral depends only on the equality pattern; spatial symmetries preserve every labeled conditional average. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

variable {C D : Type} [DecidableEq C] [DecidableEq D] {n : ℕ}
variable {x : Fin n → C} {y : Fin n → D}

def Pattern (x : Fin n → C) (y : Fin n → D) : Prop :=
  ∀ i j, x i = x j ↔ y i = y j

theorem Pattern.same_group (h : Pattern x y) (S : Done n) (i : Fin n) :
    group x S i = group y S i := by
  ext j
  simp only [group,mem_filter,h j i]

theorem Pattern.same_allowed (h : Pattern x y) (S : Done n) :
    allowed x S = allowed y S := by
  apply decide_eq_decide.mpr
  simp only [h _ _]

theorem Pattern.same_rate (h : Pattern x y) (r : Rates) (S : Done n) :
    rate r x S = rate r y S := by simp only [rate,overlap,h.same_group]

theorem Pattern.same_begin (h : Pattern x y) (r : Rates) (S : Done n) (j : Event n) :
    beginCost r x S j = beginCost r y S j := by
  simp only [beginCost,rise,startMark,h.same_group]

theorem Pattern.same_end (h : Pattern x y) (r : Rates) (S : Done n) (j : Event n) :
    endCost r x S j = endCost r y S j := by simp only [endCost,endMark,h.same_group]

theorem Pattern.same_integral (h : Pattern x y) (r : Rates) :
    integral r x = integral r y := by
  have he : rowR r x = rowR r y := by
    funext v S
    simp only [rowR,h.same_allowed,h.same_begin,h.same_end,h.same_rate]
  rw [integral,integral,exactRow,exactRow,he]

theorem Pattern.same_estimate (h : Pattern x y) (r : Rates) :
    estimate r x = estimate r y := by
  have he : rowN r x = rowN r y := by
    funext v S
    simp only [rowN,h.same_allowed,h.same_begin,h.same_end,h.same_rate]
  rw [estimate,estimate,upperRow,upperRow,he]

/-- Canonical name of a site is its first visit in the word. -/
def first (x : Fin n → C) (i : Fin n) :=
  (univ.filter (fun j => x j = x i)).min' ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem first_label (x : Fin n → C) (i : Fin n) : x (first x i) = x i :=
  (mem_filter.mp (min'_mem (univ.filter (fun j => x j = x i))
    ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)).2

theorem first_pattern (x : Fin n → C) : Pattern x (first x) := by
  intro i j
  constructor
  · intro h
    simp [first,h]
  intro h
  exact (first_label x i).symm.trans ((congrArg x h).trans (first_label x j))

def path (n : ℕ) (w : Word) (i : Fin n) := finish (w.take i.val)

structure Symmetry where
  letter : Equiv.Perm Dir
  space : Point →+ Point
  inj : Function.Injective space
  step_eq : ∀ a, step (letter a) = space (step a)

namespace Symmetry

def act (s : Symmetry) (w : Word) := w.map s.letter

theorem finish_eq (s : Symmetry) (w : Word) : finish (s.act w) = s.space (finish w) := by
  induction w with
  | nil => simp [act,finish]
  | cons a w ih =>
    change step (s.letter a) + finish (s.act w) = s.space (step a + finish w)
    rw [ih,s.step_eq,map_add]

theorem pattern (s : Symmetry) (n : ℕ) (w : Word) : Pattern (path n (s.act w)) (path n w) := by
  have he (i : Fin n) : path n (s.act w) i = s.space (path n w i) := by
    rw [path,act,← List.map_take]
    exact s.finish_eq _
  intro i j
  rw [he,he,s.inj.eq_iff]

theorem integral_eq (s : Symmetry) (n : ℕ) (w : Word) (r : Rates) :
    integral r (path n (s.act w)) = integral r (path n w) :=
  (s.pattern n w).same_integral r

theorem avg_eq (s : Symmetry) (f : Dir → ℝ) : avg (fun a => f (s.letter a)) = avg f := by
  rw [avg,avg,Equiv.sum_comp s.letter]

theorem fill_eq (s : Symmetry) (f : Val) (h : ∀ w, f (s.act w) = f w)
    (w : Word) (k : ℕ) : fill k f (s.act w) = fill k f w := by
  induction k generalizing w with
  | zero => exact h w
  | succ k ih =>
    rw [fill_step,fill_step,← s.avg_eq (fun a => fill k f (s.act w ++ [a]))]
    exact avg_congr fun a => by simpa [act] using ih (w++[a])

theorem mean_eq (s : Symmetry) (f : Val) (h : ∀ w, f (s.act w) = f w)
    (w : Word) (k : ℕ) : meanAt k f (s.act w) = meanAt k f w := by
  rw [meanAt,meanAt,s.fill_eq f h]
  simp [act]
end Symmetry

end Mott.Walk
