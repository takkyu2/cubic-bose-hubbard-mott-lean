module

public import Mott.Residual

/-! On every chronological cut the upward and downward populations are exactly the excess and the vacancy. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {i j k p : V} {w z : Wiring V}

namespace Film

variable (D : Film V C)

def particles (w : Wiring V) (t : ℕ) (x : C) :=
  univ.filter fun i => D.high (.inl i) ∧ D.site (.inl i) = x ∧
    D.time (.inl i) < t ∧ t ≤ D.time (.inr (w i))

def holes (w : Wiring V) (t : ℕ) (x : C) :=
  univ.filter fun i => ¬D.high (.inl i) ∧ D.site (.inl i) = x ∧
    D.time (.inr (w i)) < t ∧ t ≤ D.time (.inl i)

variable {D} {t : ℕ} {x : C} {h : ℕ → C → ℕ}

omit [DecidableEq V] in
@[simp] theorem mem_particles : i ∈ D.particles w t x ↔
    D.high (.inl i) ∧ D.site (.inl i) = x ∧
    D.time (.inl i) < t ∧ t ≤ D.time (.inr (w i)) := by simp [particles]

omit [DecidableEq V] in
@[simp] theorem mem_holes : i ∈ D.holes w t x ↔
    ¬D.high (.inl i) ∧ D.site (.inl i) = x ∧
    D.time (.inr (w i)) < t ∧ t ≤ D.time (.inl i) := by simp [holes]

omit [Fintype V] [DecidableEq V] in
theorem good_high (hw : Good D.board w) (hi : D.high (.inl i)) :
    D.time (.inl i) < D.time (.inr (w i)) := by
  have hg : D.allows i (w i) := hw i
  simpa [hg.2.1.mp hi] using hg.2.2

omit [Fintype V] [DecidableEq V] in
theorem good_low (hw : Good D.board w) (hi : ¬ D.high (.inl i)) :
    D.time (.inr (w i)) < D.time (.inl i) := by
  have hg : D.allows i (w i) := hw i
  simpa [mt hg.2.1.mpr hi] using hg.2.2

theorem particle_split (hw : Good D.board w) (t : ℕ) (x : C) :
    (D.particles w t x).card + (D.crossing Sum.inr upper x t).card =
      (D.crossing Sum.inl upper x t).card := by
  let S := D.crossing Sum.inl upper x t
  let P (i : V) := t ≤ D.time (.inr (w i))
  have he : S.filter P = D.particles w t x := by
    ext i
    simp [S,P,high,upper,and_assoc,and_left_comm,and_comm]
  have he' : (S.filter (fun i => ¬ P i)).image w = D.crossing Sum.inr upper x t := by
    ext j
    obtain ⟨i,rfl⟩ := w.surjective j
    have hh : D.allows i (w i) := hw i
    simp only [mem_image,w.injective.eq_iff,exists_eq_right,mem_filter,P,S,mem_crossing,not_le]
    change (_ ∧ D.high _ ∧ _) ∧ _ ↔ _ ∧ D.high _ ∧ _
    rw [← hh.1,← hh.2.1]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,
      fun h => ⟨⟨h.1,h.2.1,(good_high hw h.2.1).trans h.2.2⟩,h.2.2⟩⟩
  rw [← he,← he',card_image_of_injective _ w.injective]
  exact card_filter_add_card_filter_not P

theorem hole_split (hw : Good D.board w) (t : ℕ) (x : C) :
    (D.holes w t x).card + (D.crossing Sum.inl lower x t).card =
      (D.crossing Sum.inr lower x t).card := by
  let S := univ.filter fun i => ¬D.high (.inl i) ∧ D.site (.inl i) = x ∧ D.time (.inr (w i)) < t
  let P (i : V) := t ≤ D.time (.inl i)
  have he : S.filter P = D.holes w t x := by
    ext i; simp [S,P,and_assoc]
  have he' : S.filter (fun i => ¬ P i) = D.crossing Sum.inl lower x t := by
    ext i
    simp only [S,P,mem_filter,mem_univ,true_and,not_le,mem_crossing]
    exact ⟨fun h => ⟨h.1.2.1,h.1.1,h.2⟩,
      fun h => ⟨⟨h.2.1,h.1,(good_low hw h.2.1).trans h.2.2⟩,h.2.2⟩⟩
  have hS : S.image w = D.crossing Sum.inr lower x t := by
    ext j
    obtain ⟨i,rfl⟩ := w.surjective j
    have hh : D.allows i (w i) := hw i
    simp only [mem_image,w.injective.eq_iff,exists_eq_right,S,mem_filter,mem_univ,true_and,mem_crossing]
    change _ ↔ _ ∧ ¬ D.high (.inr (w i)) ∧ _
    rw [← hh.1,← hh.2.1,and_left_comm]
  rw [← he,← he',← hS,card_image_of_injective _ w.injective]
  exact card_filter_add_card_filter_not P

theorem Runs.particles (r : D.Runs h) (hw : Good D.board w) (t : ℕ) (x : C) :
    (D.particles w t x).card = h t x - 1 := by
  have he := r.prefix_count upper (fun k => k-1) upper_step x t
  have := particle_split hw t x
  dsimp at he
  omega

theorem Runs.holes (r : D.Runs h) (hw : Good D.board w) (t : ℕ) (x : C) :
    (D.holes w t x).card = 1 - h t x := by
  have he := r.prefix_count lower (fun k => min k 1) lower_step x t
  have := hole_split hw t x
  omega

end Film

end Mott.Switching
