module

public import Mott.CutGreen
public import Mott.Envelope

/-! Every finite set of chronological records is dominated by the sum over open lengths and directions. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ} {z : Bool}

open Walk Walk.Advance Refined Switching

/-- Open directions in path order and all transitions in chronological
order. A parallel lattice bond is still a distinct label. -/
abbrev Ticket (L : ℕ) := Σ n : ℕ, Steps n × List (Event (n+1) ⊕ Edge L)

variable {g ε : ℝ} (b : Stable z L N g) (hε : 0 < ε) (Ω : Fock L N) (a : Costs) (x y : Site L)

def price (q : Ticket L) :=
  if route x q.2.1 (Fin.last q.1) = y then
    (system b hε Ω a (route x q.2.1)).rules.score q.2.2 (∅,Ω)
  else 0

theorem price_nn (q : Ticket L) : 0 ≤ price b hε Ω a x y q := by
  unfold price
  split
  · exact Stream.Rules.score_nn _ _ _
  exact le_rfl

def total (g ε : ℝ) (Ω : Fock L N) :=
  let R := resolvent L N g (E L N g) ε
  (R * R) Ω Ω

theorem total_nn (g ε : ℝ) (Ω : Fock L N) : 0 ≤ total g ε Ω := by
  rw [total,← column_dot g ε Ω]
  exact sum_nonneg fun i _ => mul_self_nonneg _

theorem single_route (w : Steps n) (T : Finset (List (Event (n+1) ⊕ Edge L))) :
    (∑ l ∈ T, price b hε Ω a x y ⟨n,w,l⟩) ≤
    (if route x w (Fin.last n) = y then (dial z a (route x w)).value else 0) * total g ε Ω := by
  by_cases he : route x w (Fin.last n) = y
  · have h := Stream.System.finite_bound (boundaries b hε Ω a (route x w))
      (quadratic b hε Ω a (route x w)) T
    rw [column_dot] at h
    simp only [price,he,ite_true]
    exact h
  simp [price,he]

def catalog (L n M : ℕ) : Finset (Steps n × List (Event (n+1) ⊕ Edge L)) :=
  univ ×ˢ Stream.Rules.strings _ M

theorem at_length (n M : ℕ) :
    (∑ q ∈ catalog L n M, price b hε Ω a x y ⟨n,q⟩) ≤ series z a x y n * total g ε Ω := by
  rw [catalog,sum_product,series,sum_mul]
  exact sum_le_sum fun w _ => single_route b hε Ω a x y w _

theorem price_bound (h : Summable (series z a x y)) (T : Finset (Ticket L)) :
    (∑ q ∈ T, price b hε Ω a x y q) ≤ boundAll z a x y * total g ε Ω := by
  let r := T.image Sigma.fst
  let M := T.sup (fun q => q.2.2.length) + 1
  have hs : T ⊆ r.sigma (fun n => catalog L n M) := by
    intro q hq
    rw [mem_sigma,catalog,mem_product,Stream.Rules.mem_strings]
    exact ⟨mem_image_of_mem _ hq,mem_univ _,Nat.lt_succ_of_le
      (le_sup (f := fun q : Ticket L => q.2.2.length) hq)⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => price_nn b hε Ω a x y q)).trans ?_
  rw [sum_sigma]
  refine (sum_le_sum (fun n _ => at_length b hε Ω a x y n M)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h.sum_le_tsum r (fun _ _ => series_nn z _ _ _ _))
    (total_nn _ _ _)

end Mott.Bath
