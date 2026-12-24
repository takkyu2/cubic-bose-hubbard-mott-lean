module

public import Mott.Side

/-! Crossing rules for every collection of lines, including the background left by the open orbit. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {i j k p : V} {w z : Wiring V}

namespace Film

variable {D : Film V C} {h : ℕ → C → ℕ} {e : Port V} {t : ℕ} {x : C}

omit [DecidableEq V] in
/-- Outside a line's own two ends, its presence is identical across the jump. -/
theorem steady (hw : Good D.board w) (ha : D.time (.inl i) = t → D.site (.inl i) ≠ x)
    (hb : D.time (.inr (w i)) = t → D.site (.inr (w i)) ≠ x) :
    (i ∈ D.particles w (t+1) x ↔ i ∈ D.particles w t x) ∧
    (i ∈ D.holes w (t+1) x ↔ i ∈ D.holes w t x) := by
  simp only [mem_particles,mem_holes]
  by_cases hs : D.site (.inl i) = x
  · have hn : D.time (.inl i) ≠ t := fun he => ha he hs
    have hn' : D.time (.inr (w i)) ≠ t := fun he => hb he ((hw i).1.symm.trans hs)
    simp only [hs,true_and]
    constructor <;> apply and_congr_right <;> intro <;> omega
  simp [hs]

omit [Fintype V] [DecidableEq V] in
theorem port_unique (D : Film V C) {a b : Port V} (ht : D.time a = D.time b)
    (hs : D.site a = D.site b) : a = b := by
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (D.up_inj ht)
    | inr j => exact (D.apart _ _ hs ht).elim
  | inr i =>
    cases b with
    | inl j => exact (D.apart _ _ hs.symm ht.symm).elim
    | inr j => exact congrArg Sum.inr (D.down_inj ht)

omit [DecidableEq V] in
theorem unchanged (hw : Good D.board w) (hi : i ≠ owner w e) :
    (i ∈ D.particles w (D.top e) (D.site e) ↔ i ∈ D.particles w (D.bot e) (D.site e)) ∧
    (i ∈ D.holes w (D.top e) (D.site e) ↔ i ∈ D.holes w (D.bot e) (D.site e)) := by
  have ha : D.time (.inl i) = D.time e → D.site (.inl i) ≠ D.site e := fun ht hs =>
    hi (congrArg (owner w) (D.port_unique ht hs))
  have hb : D.time (.inr (w i)) = D.time e → D.site (.inr (w i)) ≠ D.site e := by
    intro ht hs
    apply hi
    simpa using congrArg (owner w) (D.port_unique ht hs)
  have h := steady hw ha hb
  cases e with
  | inl _ => exact h
  | inr _ => exact ⟨h.1.symm,h.2.symm⟩

theorem growing (hw : Good D.board w) (_he : D.high e) :
    D.particles w (D.bot e) (D.site e) = (active D.board w e).erase (owner w e) := by
  ext i
  rw [mem_erase,active_top hw]
  by_cases hi : i = owner w e
  · subst i
    simp only [ne_eq,not_true_eq_false,false_and,iff_false,mem_particles]
    cases e with
    | inl j => simp [bot]
    | inr j => simp [bot]
  simp only [hi,ne_eq,not_false_eq_true,true_and]
  exact (unchanged hw hi).1.symm

omit [DecidableEq V] in
theorem Runs.vanish (r : D.Runs h) (hw : Good D.board w) (he : ¬ D.high e) :
    active D.board w e = ∅ := by
  rw [← card_eq_zero,r.active_card hw]; unfold high at he; omega

def side (D : Film V C) (w : Wiring V) (J : V → Prop) (e : Port V) :=
  ((active D.board w e).filter J).card

def stock (D : Film V C) (w : Wiring V) (J : V → Prop) (t : ℕ) (x : C) :=
  1 + ((D.particles w t x).filter J).card - ((D.holes w t x).filter J).card

omit [DecidableEq V] in
theorem Runs.stock_top (r : D.Runs h) (hw : Good D.board w) (J : V → Prop) (e : Port V) :
    D.stock w J (D.top e) (D.site e) = D.side w J e + 1 := by
  simp [stock,side,active_top hw,r.top_no_holes hw,add_comm]

theorem Runs.stock_bot (r : D.Runs h) (hw : Good D.board w) (J : V → Prop) (e : Port V) :
    D.stock w J (D.bot e) (D.site e) = D.side w J e + if J (owner w e) then 0 else 1 := by
  rw [stock,side]
  by_cases he : D.high e
  · rw [r.no_vacancy hw he,growing hw he,filter_erase,filter_empty,card_empty,Nat.sub_zero]
    split
    next ho =>
      have hm := mem_filter.mpr (show owner w e ∈ active D.board w e ∧ J (owner w e) from
        ⟨mem_active.mpr (hw.owner_hit he),ho⟩)
      have := card_pos.mpr ⟨_,hm⟩
      rw [card_erase_of_mem hm]; omega
    next ho =>
      rw [erase_eq_of_notMem (fun h => ho (mem_filter.mp h).2),add_comm]
  rw [r.low_no_particles hw he,r.bottom_hole hw he,r.vanish hw he]
  split <;> simp_all only [filter_empty,card_empty,filter_singleton] <;> simp_all

end Film

end Mott.Switching
