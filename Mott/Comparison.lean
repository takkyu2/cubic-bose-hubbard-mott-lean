module

public import Mott.Sandwich
public import Mott.Consequences

/-! The physical line comparison follows from the canonical background inequality. No open-line estimate is assumed. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching Refined

theorem single_filling (hn : N = sites L) : ∃ Ω : Fock L N, ∀ c, occ Ω c = 1 := by
  have hs : ∑ _c : Site L, 1 = N := by simp [hn,sites]
  obtain ⟨Ω,hΩ⟩ := (exact_sector (fun _ => 1) N).mpr hs
  exact ⟨Ω,fun c => congrFun hΩ c⟩

theorem adjacent {g μ : ℝ} (hn : N+1 = sites L) (hc : 0 ≤ corridor L g)
    (hm : μ ∈ Set.Icc (left g) (right g)) :
    E L (N+1) g + μ ≤ E L (N+1+1) g ∧ E L (N+1) g - μ ≤ E L N g := by
  rw [corridor,← hn,Nat.add_sub_cancel,le_min_iff,addCost,addCost] at hc
  constructor <;> linarith only [hm.1,hm.2,hc.1,hc.2]

/-- Canonical background lower bound at parameters where the
unconstrained background is known to have a unit-filling minimum. -/
def Background : Prop := ∀ (L : ℕ) (g : ℝ), gm ≤ g → 0 ≤ corridor L g → B1 L (sites L) g

/-- Regulated two-insertion comparison shared by both the enumeration-free
and finite-window regimes; the chemical inequalities are non-strict to include poles. -/
theorem insertions {z : Bool} {g μ : ℝ} {a : Costs} (hn : N+1 = sites L)
    (hb : Stable z L (N+1) g) (ha : Covered z g μ a)
    (hp : E L (N+1) g + μ ≤ E L (N+1+1) g) (hh : E L (N+1) g - μ ≤ E L N g)
    (x y : Site L) (hs : Summable (series z a x y)) :
    ∃ w : Fock L (N+1), ∀ t : ℝ, 0 < t →
      finiteTest g w (upperInsert (N+1) g μ t x y) (boundAll z a x y) ∧
      finiteTest g w (lowerInsert N g μ t x y) (boundAll z a x y) := by
  obtain ⟨Ω,ho⟩ := single_filling hn
  refine ⟨Ω,fun τ hτ => ⟨fun ε hε => ?_,fun ε hε => ?_⟩⟩
  · exact sandwich hb ha (insert_up x y (N+1)) (insert_down x y (N+1))
      hp hε hτ (bill_above g μ ε τ) ho hs
  exact sandwich hb ha (insert_down x y N) (insert_up x y N)
    hh hε hτ (bill_below g μ ε τ) ho hs

theorem full_series (a : Costs) (x y : Site L) : series true a x y = lineSum a x y := by
  funext n
  simp only [series,dial,ite_true,lineSum]

theorem Background.compare (h : Background) : LineComparison := by
  intro L N hn g μ hc hm a ha x y hs
  have hb : B1 L (N+1) g := by rw [hn]; exact h L g ha.pos hc
  obtain ⟨hp,hh⟩ := adjacent hn hc hm
  rw [← full_series] at hs
  have hi := insertions hn (stable_full hb) (paid_full ha) hp hh x y hs
  simpa only [boundAll,full_series,lineBound] using hi

theorem Background.strip (h : Background) (hw : Windows) :
    ∃ K : ℝ, 0 < K ∧ StripBound K := h.compare.strip hw

end Mott.Bath
