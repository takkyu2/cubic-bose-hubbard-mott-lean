module

public import Mott.Crossing

/-! Unrestricted matching multiplicity, including backward lines through vacancies and nonemptiness. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {i j k p : V} {w z : Wiring V}

namespace Film

variable {D : Film V C} {h : ℕ → C → ℕ}

def upper (k : ℕ) := 0 < k
def lower (k : ℕ) := ¬0 < k

theorem upper_step (k : ℕ) : k+1-1 = (k-1) + if upper k then 1 else 0 := by
  unfold upper; split <;> omega

theorem lower_step (k : ℕ) : min (k+1) 1 = min k 1 + if lower k then 1 else 0 := by
  unfold lower; split <;> omega

theorem count_high (D : Film V C) (w : Wiring V) (hj : D.high (.inr j)) :
    D.queue.count univ w j =
      (D.crossing Sum.inl upper (D.site (.inr j)) (D.time (.inr j))).card -
      (D.crossing Sum.inr upper (D.site (.inr j)) (D.time (.inr j))).card := by
  have ho : options D.board univ w j =
      D.crossing Sum.inl upper (D.site (.inr j)) (D.time (.inr j)) := by
    ext i
    simp only [mem_options,mem_univ,true_and,mem_crossing,show D.board.allowed i j = D.allows i j from rfl,allows,hj,iff_true,ite_true]
    rfl
  have ha : D.queue.ahead univ j =
      D.crossing Sum.inr upper (D.site (.inr j)) (D.time (.inr j)) := by
    ext i
    simp only [Queue.mem_ahead,mem_univ,true_and,mem_crossing,queue,stamp,hj,ite_true,
      iff_true]
    change _ ↔ _ ∧ D.high (.inr i) ∧ _
    by_cases hi : D.high (.inr i) <;> simp [hi,and_comm]
  rw [Queue.count,ho,ha]

def remaining (D : Film V C) (a : V → Port V) (x : C) (t : ℕ) :=
  D.allAt a lower x \ D.crossing a lower x (t+1)

theorem remaining_card (D : Film V C) (a : V → Port V) (x : C) (t : ℕ) :
    (D.remaining a x t).card + (D.crossing a lower x (t+1)).card = (D.allAt a lower x).card := by
  have hs : D.crossing a lower x (t+1) ⊆ D.allAt a lower x := fun i hi => by
    obtain ⟨h,h',_⟩ := mem_crossing.mp hi
    exact mem_allAt.mpr ⟨h,h'⟩
  rw [remaining,card_sdiff_of_subset hs,Nat.sub_add_cancel (card_le_card hs)]

theorem mem_remaining {a : V → Port V} {x : C} {t : ℕ} :
    i ∈ D.remaining a x t ↔ D.site (a i) = x ∧ ¬ D.high (a i) ∧ t < D.time (a i) := by
  simp only [remaining,mem_sdiff,mem_allAt,mem_crossing,lower,high,Nat.lt_succ_iff,not_and]
  constructor
  · rintro ⟨⟨hs,h⟩,hc⟩
    exact ⟨hs,h,lt_of_not_ge (hc hs h)⟩
  rintro ⟨hs,h,h'⟩
  exact ⟨⟨hs,h⟩,fun _ _ => h'.not_ge⟩

theorem count_low (D : Film V C) (w : Wiring V) (hj : ¬D.high (.inr j)) :
    D.queue.count univ w j =
      (D.remaining Sum.inl (D.site (.inr j)) (D.time (.inr j))).card -
      (D.remaining Sum.inr (D.site (.inr j)) (D.time (.inr j))).card := by
  have ho : options D.board univ w j =
      D.remaining Sum.inl (D.site (.inr j)) (D.time (.inr j)) := by
    ext i
    simp only [mem_options,mem_univ,true_and,mem_remaining,show D.board.allowed i j =
      D.allows i j from rfl,allows,hj,iff_false,ite_false]
  have ha : D.queue.ahead univ j =
      D.remaining Sum.inr (D.site (.inr j)) (D.time (.inr j)) := by
    ext i
    simp only [Queue.mem_ahead,mem_univ,true_and,mem_remaining,queue,stamp,hj,ite_false,iff_false]
    by_cases hi : D.high (.inr i) <;> simp [hi,and_comm]
  rw [Queue.count,ho,ha]

theorem Runs.multiplicity (r : D.Runs h) (w : Wiring V) (j : V) :
    D.queue.count univ w j = max 1 (D.level (.inr j)) := by
  by_cases hj : D.high (.inr j)
  · rw [count_high _ _ hj]
    have he := r.prefix_count upper (fun k => k-1) upper_step
      (D.site (.inr j)) (D.time (.inr j))
    rw [(r.down j).1] at he
    unfold high at hj
    dsimp at he
    omega
  rw [count_low _ _ hj]
  have he := r.prefix_count lower (fun k => min k 1) lower_step
    (D.site (.inr j)) (D.time (.inr j)+1)
  rw [(r.down j).2] at he
  have h1 := D.remaining_card Sum.inl (D.site (.inr j)) (D.time (.inr j))
  have h2 := D.remaining_card Sum.inr (D.site (.inr j)) (D.time (.inr j))
  have h3 := r.totals lower (fun k => min k 1) lower_step (D.site (.inr j))
  unfold high at hj
  omega

theorem Runs.matchings (r : D.Runs h) :
    (assignments D.board).card = ∏ j, max 1 (D.level (.inr j)) := by
  rw [D.queue.all_card (Equiv.refl V)]
  exact prod_congr rfl fun j _ => r.multiplicity _ j

theorem Runs.exists_good (r : D.Runs h) : ∃ w, Good D.board w := by
  have hp : 0 < (assignments D.board).card := by
    rw [r.matchings]
    exact prod_pos fun j _ => by omega
  obtain ⟨w,hw⟩ := card_pos.mp hp
  exact ⟨w,mem_assignments.mp hw⟩

end Film

end Mott.Switching
