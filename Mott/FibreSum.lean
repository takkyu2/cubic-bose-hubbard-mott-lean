module

public import Mott.Ticket

/-! A fiber bound merges the erased matching inequality with the chronological summation. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ} {z : Bool}

open Walk Walk.Advance Refined Switching

/-- Divide by the number of available extensions, even if the partial
sum being bounded contains only part of a fiber. -/
theorem sum_once {α β : Type} [DecidableEq β] (s : Finset α) (f : α → β) (mass : α → ℝ) (bound : β → ℝ)
    (weight : α → ℕ) (hnn : ∀ y, 0 ≤ bound y)
    (hw : ∀ x ∈ s, (s.filter fun z => f z = f x).card ≤ weight x)
    (hm : ∀ x ∈ s, mass x ≤ bound (f x)) :
    (∑ x ∈ s, mass x / weight x) ≤ ∑ y ∈ s.image f, bound y := by
  rw [← sum_fiberwise_of_maps_to (g := f) (t := s.image f) (fun _ h => mem_image_of_mem _ h)]
  refine sum_le_sum fun y hy => ?_
  let T := s.filter fun z => f z = y
  have hp : 0 < T.card := by
    obtain ⟨x,hx,he⟩ := mem_image.mp hy
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
  calc
    _ ≤ ∑ _x ∈ T, bound y / T.card := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hs,he⟩ := mem_filter.mp hx
      have hh := hw _ hs
      rw [he] at hh
      exact div_le_div₀ (hnn y) ((hm _ hs).trans_eq (congrArg bound he))
        (by exact_mod_cast hp) (by exact_mod_cast hh)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ}

/-- Reconstructibility of the open orbit suffices. Neither the order of
closed loops nor their individual pairings have to be encoded. -/
theorem indexed (r : D.Runs h) (p : V) (cost : Ticket L → ℝ) (hc : ∀ q, 0 ≤ cost q)
    (enc : Wiring V → Ticket L) (u : ℝ) (hu : 0 ≤ u)
    (hs : ∀ w, Good D.board w → u * (∏ e, D.combined z p w e) ≤ cost (enc w))
    (hi : ∀ w z, Good D.board w → Good D.board z → enc z = enc w →
      ∀ i, live p w i → z i = w i) :
    u * (∏ e, bose (D.level e)) ≤ ∑ q ∈ (assignments D.board).image enc, cost q := by
  refine (mul_le_mul_of_nonneg_left (r.erase z p) hu).trans ?_
  rw [mul_sum]
  simp only [← mul_div_assoc]
  refine sum_once _ enc _ _ (fun w => (extensions D.board (closed p w) w).card) hc (fun w hw => ?_) (fun w hw => hs _ (mem_assignments.mp hw))
  refine card_le_card ?_
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact (fix_live (mem_assignments.mp hw)).mpr
    ⟨mem_assignments.mp hz,hi _ _ (mem_assignments.mp hw) (mem_assignments.mp hz) he⟩

/-- A finite family of physical histories with distinct records is
bounded by the same series, independently of the length cutoff. -/
theorem packets {g ε : ℝ} (b : Stable z L N g) (hε : 0 < ε) (Ω : Fock L N) (a : Costs)
    (x y : Site L) (h : Summable (series z a x y)) {α : Type} (T : Finset α)
    (p : α → ℝ) (S : α → Finset (Ticket L))
    (hd : Set.PairwiseDisjoint (↑T) S)
    (hle : ∀ i ∈ T, p i ≤ ∑ q ∈ S i, price b hε Ω a x y q) :
    (∑ i ∈ T, p i) ≤ boundAll z a x y * total g ε Ω := by
  refine (sum_le_sum hle).trans ?_
  rw [← sum_biUnion hd]
  exact price_bound b hε Ω a x y h _

end Mott.Bath
