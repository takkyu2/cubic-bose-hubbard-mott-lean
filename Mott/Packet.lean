module

public import Mott.Restore

/-! Compare a complete physical record with its distinct encoded histories; all multiplicities have canceled. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ} {z : Bool}

open Walk Walk.Advance Switching

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ} {w : Wiring V} {p : V} {x : Route L n}
namespace Bonds
variable {M : ℕ} (B : Bonds D p) (C : Complete D p M) {a y : Site L}
  {g μ ε τ : ℝ} (b : Stable z L N g) (hε : 0 < ε) (hτ : 0 < τ)
  (Ω : Fock L N) {u : Costs} (f : Covered z g μ u)

/-- Integrated weight of the dwell intervals of the whole history. -/
def waits (g μ ε τ : ℝ) (N M : ℕ) (h : ℕ → Site L → ℕ) :=
  ∏ t ∈ range (M+1), (bill g μ ε τ N (h t))⁻¹

def packet (B : Bonds D p) (C : Complete D p M) :=
  (assignments D.board).image (B.issue C)

theorem restored (q : Ticket L) (hq : q ∈ B.packet C)
    {z : Fin M → Act L} (hz : B.Displays z) (ha : D.site (.inl p) = a) :
    restore a q = List.ofFn z := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
  exact B.restore_issue C hz (mem_assignments.mp hw) ha

include f hτ

theorem individual (r : D.Runs h) (he : h M = occ Ω) (ho : ∀ c, occ Ω c = 1)
    (ha : D.site (.inl p) = a) (hy : D.site (.inr p) = y) (hw : Good D.board w) :
    waits g μ ε τ N M h * (∏ e, D.combined z p w e) ≤ price b hε Ω u a y (B.issue C w) := by
  have hp : period p w = period p w - 1 + 1 := (Nat.sub_add_cancel (period_pos p w)).symm
  rw [B.fromGood_eq C hw hp ha,price]
  simp only [fromGood,(B.endpoint hw hp ha).trans hy,ite_true]
  let R := B.traverse hw hp ha
  exact R.ticket_bound B b hε hτ Ω u r f (R.program B C) he ho

theorem compare (r : D.Runs h) (he : h M = occ Ω) (ho : ∀ c, occ Ω c = 1)
    (ha : D.site (.inl p) = a) (hy : D.site (.inr p) = y)
    (hd : ∀ t ≤ M, 0 < bill g μ ε τ N (h t)) :
    waits g μ ε τ N M h * (∏ e, bose (D.level e)) ≤
      ∑ q ∈ B.packet C, price b hε Ω u a y q := by
  refine indexed (z := z) r p _ (price_nn b hε Ω u a y) (B.issue C) _ ?_ ?_ (B.recover_line C)
  · exact prod_nonneg fun _ ht => inv_nonneg.mpr (hd _ (Nat.le_of_lt_succ (mem_range.mp ht))).le
  exact fun w hw => B.individual C b hε hτ Ω f r he ho ha hy hw

end Bonds

end Mott.Bath
