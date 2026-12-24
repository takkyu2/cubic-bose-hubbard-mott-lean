module

public import Mott.Film

/-! Crossing counts on every time cut by telescoping an arbitrary discrete occupation potential. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {i j k p : V} {w z : Wiring V}

namespace Film

variable (D : Film V C)

def crossing (a : V → Port V) (P : ℕ → Prop) (x : C) (t : ℕ) :=
  univ.filter fun i => D.site (a i) = x ∧ P (D.level (a i)) ∧ D.time (a i) < t

def allAt (a : V → Port V) (P : ℕ → Prop) (x : C) :=
  univ.filter fun i => D.site (a i) = x ∧ P (D.level (a i))

variable {D} {P : ℕ → Prop} {a : V → Port V} {x : C} {t : ℕ}

omit [DecidableEq V] in
@[simp] theorem mem_crossing :
    i ∈ D.crossing a P x t ↔ D.site (a i) = x ∧ P (D.level (a i)) ∧ D.time (a i) < t := by
  simp [crossing]

omit [DecidableEq V] in
@[simp] theorem mem_allAt :
    i ∈ D.allAt a P x ↔ D.site (a i) = x ∧ P (D.level (a i)) := by simp [allAt]

omit [DecidableEq V] in
theorem no_crossing (ha : ∀ i, D.time (a i) = t → D.site (a i) ≠ x) :
    D.crossing a P x (t+1) = D.crossing a P x t := by
  ext i
  simp only [mem_crossing]
  exact ⟨fun h => ⟨h.1,h.2.1,(Nat.lt_succ_iff.mp h.2.2).lt_of_ne
    fun e => ha i e h.1⟩,fun h => ⟨h.1,h.2.1,Nat.lt_succ_of_lt h.2.2⟩⟩

omit [DecidableEq V] in
theorem crossing_step (ha : Function.Injective (fun i => D.time (a i))) (P : ℕ → Prop) (i : V) :
    (D.crossing a P (D.site (a i)) (D.time (a i)+1)).card =
    (D.crossing a P (D.site (a i)) (D.time (a i))).card + if P (D.level (a i)) then 1 else 0 := by
  classical
  let S := D.crossing a P (D.site (a i)) (D.time (a i))
  have he : D.crossing a P (D.site (a i)) (D.time (a i)+1) =
      if P (D.level (a i)) then insert i S else S := by
    ext j
    have hne : j ≠ i → D.time (a j) ≠ D.time (a i) := mt (@ha j i)
    by_cases hj : j = i
    · subst j; split <;> simp_all [S]
    have h0 := hne hj
    split <;> simp [S,hj,show D.time (a j) < D.time (a i)+1 ↔ D.time (a j) < D.time (a i)
      from by omega]
  rw [he]
  have hn : i ∉ S := by simp [S]
  split
  · rw [card_insert_of_notMem hn]
  simp [S]

variable {h : ℕ → C → ℕ}

omit [DecidableEq V] in
theorem Runs.prefix_count (r : D.Runs h) (P : ℕ → Prop) (f : ℕ → ℕ)
    (hf : ∀ k, f (k+1) = f k + if P k then 1 else 0) (x : C) (t : ℕ) :
    (D.crossing Sum.inl P x t).card + f 1 =
      (D.crossing Sum.inr P x t).card + f (h t x) := by
  induction t with
  | zero => simp [crossing,r.start]
  | succ t ih =>
    by_cases he : ∃ e, D.time e = t ∧ D.site e = x
    · obtain ⟨i|j,rfl,rfl⟩ := he
      · have hn : ∀ j, D.time (.inr j) = D.time (.inl i) → D.site (.inr j) ≠ D.site (.inl i) :=
          fun j heq hst => D.apart i j hst.symm heq.symm
        rw [crossing_step (a := Sum.inl) (D := D) D.up_inj,no_crossing (a := Sum.inr) hn,
          (r.up i).2,hf (D.level (.inl i))]
        rw [(r.up i).1] at ih
        omega
      have hn : ∀ i, D.time (.inl i) = D.time (.inr j) → D.site (.inl i) ≠ D.site (.inr j) :=
        fun i heq hst => D.apart i j hst heq
      rw [crossing_step (a := Sum.inr) (D := D) D.down_inj,no_crossing (a := Sum.inl) hn,
        (r.down j).2]
      rw [(r.down j).1,hf (D.level (.inr j))] at ih
      omega
    push Not at he
    rw [no_crossing (a := Sum.inl) (fun i => he (.inl i)),
      no_crossing (a := Sum.inr) (fun i => he (.inr i)),r.still t x he]
    exact ih

omit [DecidableEq V] in
theorem Runs.totals (r : D.Runs h) (P : ℕ → Prop) (f : ℕ → ℕ)
    (hf : ∀ k, f (k+1) = f k + if P k then 1 else 0) (x : C) :
    (D.allAt Sum.inl P x).card = (D.allAt Sum.inr P x).card := by
  obtain ⟨b,hb,hf'⟩ := r.finish
  have he (a : V → Port V) : D.crossing a P x b = D.allAt a P x := by
    ext i; simp [hb]
  have e := r.prefix_count P f hf x b
  rw [he,he,hf'] at e
  exact Nat.add_right_cancel e

end Film

end Mott.Switching
