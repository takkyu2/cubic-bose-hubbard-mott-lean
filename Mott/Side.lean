module

public import Mott.Zones

/-! Recover occupancy on both sides of each jump, including the unique line through a vacancy. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {i j k p : V} {w z : Wiring V}

namespace Film

variable {D : Film V C} {h : ℕ → C → ℕ}

/-- High occupation side of the jump, whether it raises or lowers. -/
def top (D : Film V C) : Port V → ℕ := Sum.elim (fun i => D.time (.inl i)+1)
  (fun j => D.time (.inr j))

def bot (D : Film V C) : Port V → ℕ := Sum.elim (fun i => D.time (.inl i))
  (fun j => D.time (.inr j)+1)

omit [Fintype V] [DecidableEq V] in
theorem Runs.top (r : D.Runs h) (e : Port V) :
    h (D.top e) (D.site e) = D.level e + 1 := by
  cases e with
  | inl i => exact (r.up i).2
  | inr i => exact (r.down i).1

omit [Fintype V] [DecidableEq V] in
theorem Runs.bot (r : D.Runs h) (e : Port V) :
    h (D.bot e) (D.site e) = D.level e := by
  cases e with
  | inl i => exact (r.up i).1
  | inr i => exact (r.down i).2

omit [DecidableEq V] in
theorem active_top (hw : Good D.board w) (e : Port V) :
    active D.board w e = D.particles w (D.top e) (D.site e) := by
  ext i
  rw [mem_active,mem_particles]
  change D.high _ ∧ D.site _ = _ ∧ D.time _ ≤ D.time _ ∧ D.time _ ≤ D.time _ ↔ _
  refine and_congr_right fun _ => and_congr_right fun hs => ?_
  cases e with
  | inl j =>
    have hn := D.apart j (w i) (hs.symm.trans (hw i).1)
    dsimp [top]; omega
  | inr j =>
    have hn := D.apart i j hs
    dsimp [top]; omega

omit [DecidableEq V] in
theorem Runs.active_card (r : D.Runs h) (hw : Good D.board w) (e : Port V) :
    (active D.board w e).card = D.level e := by
  rw [active_top hw,r.particles hw,r.top,Nat.add_sub_cancel]

omit [DecidableEq V] in
theorem Runs.top_no_holes (r : D.Runs h) (hw : Good D.board w) (e : Port V) :
    D.holes w (D.top e) (D.site e) = ∅ := by
  rw [← card_eq_zero,r.holes hw,r.top]; omega

omit [DecidableEq V] in
theorem Runs.low_no_particles (r : D.Runs h) (hw : Good D.board w)
    {e : Port V} (he : ¬ D.high e) : D.particles w (D.bot e) (D.site e) = ∅ := by
  rw [← card_eq_zero,r.particles hw,r.bot]
  unfold high at he; omega

omit [DecidableEq V] in
theorem Runs.no_vacancy (r : D.Runs h) (hw : Good D.board w)
    {e : Port V} (he : D.high e) : D.holes w (D.bot e) (D.site e) = ∅ := by
  rw [← card_eq_zero,r.holes hw,r.bot]
  unfold high at he; omega

omit [DecidableEq V] in
theorem Runs.bottom_hole (r : D.Runs h) (hw : Good D.board w)
    {e : Port V} (he : ¬ D.high e) : D.holes w (D.bot e) (D.site e) = {owner w e} := by
  have hc : (D.holes w (D.bot e) (D.site e)).card = 1 := by
    rw [r.holes hw,r.bot]; unfold high at he; omega
  apply eq_of_subset_of_card_le _ (show _ ≤ ({owner w e} : Finset V).card from by simp [hc]) |>.symm
  rw [singleton_subset_iff,mem_holes]
  cases e with
  | inl i => exact ⟨he,rfl,good_low hw he,le_rfl⟩
  | inr j =>
    obtain ⟨i,rfl⟩ := w.surjective j
    have hi : ¬ D.high (.inl i) := mt (hw i).2.1.mp he
    rw [owner_sink']
    exact ⟨hi,(hw i).1,Nat.lt_succ_self _,good_low hw hi⟩

end Film

end Mott.Switching
