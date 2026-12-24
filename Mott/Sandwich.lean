module

public import Mott.GreenWords

/-! A full two-insertion resolvent inequality at fixed positive regulators, for either intervening sector. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ} {z : Bool}

open Walk Walk.Advance Switching Refined Filter Topology

variable {M : ℕ} {g μ ε τ e : ℝ} {a : Costs} {x y : Site L} {s : Bool}
  {U : Matrix (Fock L N) (Fock L M) ℝ} {V : Matrix (Fock L M) (Fock L N) ℝ}
  {Ω : Fock L N}

theorem bill_center (g μ ε τ : ℝ) (m : Fock L N) :
    bill g μ ε τ N (occ m) = denom g (E L N g) ε m := by
  simp [bill,physicalCut,surplus_occ,twins_occ,denom]

theorem bill_above (g μ ε τ : ℝ) (m : Fock L (N+1)) :
    bill g μ ε τ N (occ m) = denom g (E L N g + μ) τ m := by
  simp [bill,physicalCut,surplus_occ,twins_occ,denom]
  ring

theorem bill_below (g μ ε τ : ℝ) (m : Fock L N) :
    bill g μ ε τ (N+1) (occ m) = denom g (E L (N+1) g - μ) τ m := by
  simp [bill,physicalCut,surplus_occ,twins_occ,denom,show (N:ℝ)-(N+1) = -1 by ring]
  ring

variable (b : Stable z L N g) (ha : Covered z g μ a) (hu : Insert x y (.inl s) U)
  (hv : Insert x y (.inl (!s)) V) (he : e ≤ E L M g)
  (hε : 0 < ε) (hτ : 0 < τ)
  (hd : ∀ m : Fock L M, bill g μ ε τ N (occ m) = denom g e τ m)

include hu hv he hε hτ hd in
theorem represents (t : Triple L) :
    Segment x y (bill g μ ε τ N) (inject s t) (matrixTerm g (E L N g) e ε τ U V t) :=
  (mono_segment le_rfl hε (bill_center _ _ _ _) t.1).connect hu
    ((mono_segment he hτ hd t.2.1).connect hv
      (mono_segment le_rfl hε (bill_center _ _ _ _) t.2.2))

include b ha hu hv he hε hτ hd

theorem box (ho : ∀ c, occ Ω c = 1) (hs : Summable (series z a x y)) (T : Finset (Triple L)) :
    (∑ t ∈ T, matrixTerm g (E L N g) e ε τ U V t Ω Ω) ≤
      boundAll z a x y * total g ε Ω := by
  have produce (t : Triple L) :
      ∃ S : Finset (Ticket L), (∀ q ∈ S, restore x q = inject s t) ∧
        matrixTerm g (E L N g) e ε τ U V t Ω Ω ≤ ∑ q ∈ S, price b hε Ω a x y q := by
    by_cases hz : matrixTerm g (E L N g) e ε τ U V t Ω Ω = 0
    · exact ⟨∅,by simp,by simp [hz]⟩
    exact Track.bound b hε hτ ha ho (choose_layout s t).some
      (represents hu hv he hε hτ hd t Ω Ω hz)
  choose S restoreS boundS using produce
  refine packets b hε Ω a x y hs T _ S ?_ (fun t _ => boundS t)
  intro i _ j _ hij
  refine disjoint_left.mpr fun q hq hq' => hij ?_
  exact inject_inj s ((restoreS i q hq).symm.trans (restoreS j q hq'))

theorem sandwich (ho : ∀ c, occ Ω c = 1) (hs : Summable (series z a x y)) :
    let R := resolvent L N g (E L N g) ε
    (R * (U * resolvent L M g e τ * V) * R) Ω Ω ≤ boundAll z a x y * (R * R) Ω Ω := by
  have hx := converge (g := g) (L := L) (N := N) le_rfl hε
  have hm := ((Converges.const U).mul (converge he hτ)).mul (Converges.const V)
  have h := (hx.mul hm).mul hx Ω Ω
  refine le_of_tendsto h (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [three_words,Matrix.sum_apply]
  exact box b ha hu hv he hε hτ hd ho hs _

end Mott.Bath
