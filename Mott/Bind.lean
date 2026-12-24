module

public import Mott.Perform

/-! Reconstructible records and their upper bound from a physical trace, in either insertion order. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ} {z : Bool}

open Walk Walk.Advance Switching

variable {x y : Site L} {f : Fin n → Act L} {d : Config L → ℝ}
  {u v : Config L} {c : ℝ} {h : ℕ → Config L}

namespace Layout

variable (F : Layout f)

theorem factors (x y : Site L) (h : ℕ → Config L) :
    actions x y f h = ∏ e, bose ((F.film x y h).level e) := by
  let a (i : Fin n) := factorAt x y (f i) (h i) (h (i.val+1))
  have he (i : F.V) :
      (a i.val) * (if i = F.p then a F.sub else 1) =
      bose ((F.film x y h).level (.inl i)) * bose ((F.film x y h).level (.inr i)) := by
    by_cases hi : i = F.p
    · subst i
      have hp : f F.p.val = .inl true := (F.raise _).mpr rfl
      simp [a,hp,(F.drop _).mpr rfl,factorAt,film,level,place]
    simp [a,hi,F.label hi,factorAt,film,level,place,F.sink_ne hi]
  rw [Fintype.prod_sum_type,← prod_mul_distrib]
  change (∏ i, a i) = _
  calc
    _ = (∏ i : F.V, a i.val) * a F.sub := by
      rw [prod_coe_sort,vertices,prod_erase_mul _ _ (mem_univ _)]
    _ = ∏ i : F.V, (a i.val * if i = F.p then a F.sub else 1) := by
      rw [prod_mul_distrib]
      simp
    _ = _ := prod_congr rfl fun i _ => he i

end Layout

/-- A complete trace owns a finite set of codes. Decoding any of them
gives back the exact original labeled string. -/
theorem Track.bound {g μ ε τ : ℝ} {a : Costs} (b : Stable z L N g) (hε : 0 < ε) (hτ : 0 < τ)
    (ha : Covered z g μ a) {Ω : Fock L N} (ho : ∀ c, occ Ω c = 1) {l : List (Act L)}
    (F : Layout l.get)
    (t : Track x y (bill g μ ε τ N) l (occ Ω) (occ Ω) c) :
    ∃ S : Finset (Ticket L), (∀ q ∈ S, restore x q = l) ∧
      c ≤ ∑ q ∈ S, price b hε Ω a x y q := by
  obtain ⟨h,r⟩ := t.trace
  have hr := F.runs r ho ho
  let B := F.bonds x y h
  let C := F.complete x y h
  have hu : (F.film x y h).site (.inl F.p) = x := by simp [Layout.film,Layout.place]
  have hv : (F.film x y h).site (.inr F.p) = y := by simp [Layout.film,Layout.place]
  refine ⟨B.packet C,fun q hq => ?_,?_⟩
  · simpa using B.restored C q hq (F.displays x y h) hu
  rw [r.value,F.factors]
  exact B.compare C b hε hτ Ω ha hr (r.rest _ le_rfl) ho hu hv r.positive

end Mott.Bath
