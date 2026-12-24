module

public import Mott.Slice

/-! Every height is crossed equally often in both directions, also for the trajectories after erasure. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {i j p : V} {w : Wiring V}

namespace Film

variable {D : Film V C} {h : ℕ → C → ℕ} {T : Finset V}

omit [DecidableEq V] in
theorem Runs.at_level (r : D.Runs h) (x : C) (k : ℕ) :
    (D.allAt Sum.inl (· = k) x).card = (D.allAt Sum.inr (· = k) x).card := by
  refine r.totals (· = k) (fun n => if k < n then 1 else 0) ?_ x
  intro i
  split_ifs <;> omega

def keys (D : Film V C) (a : V → Port V) := fun i => (D.site (a i),D.level (a i))

omit [DecidableEq V] in
theorem Runs.fibres (r : D.Runs h) (y : C × ℕ) :
    (univ.filter fun i => D.keys Sum.inl i = y).card =
    (univ.filter fun i => D.keys Sum.inr i = y).card := by
  obtain ⟨x,k⟩ := y
  simpa only [keys,Prod.mk.injEq,allAt] using r.at_level x k

omit [DecidableEq V] in
theorem Runs.paired {M : Type} [CommMonoid M] (r : D.Runs h) (f : ℕ → M) :
    (∏ i, f (D.level (.inl i))) = ∏ j, f (D.level (.inr j)) := by
  let S := (univ.image (D.keys Sum.inl)) ∪ (univ.image (D.keys Sum.inr))
  have hu : ∀ i ∈ univ, D.keys Sum.inl i ∈ S :=
    fun i hi => mem_union_left _ (mem_image_of_mem _ hi)
  have hd : ∀ j ∈ univ, D.keys Sum.inr j ∈ S :=
    fun j hj => mem_union_right _ (mem_image_of_mem _ hj)
  have prod (a : V → Port V) (y : C × ℕ) :
      (∏ i ∈ univ.filter (fun i => D.keys a i = y), f (D.level (a i))) =
        f y.2 ^ (univ.filter fun i => D.keys a i = y).card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => congrArg f (congrArg Prod.snd (mem_filter.mp hi).2)
  rw [← prod_fiberwise_of_maps_to hu,← prod_fiberwise_of_maps_to hd]
  exact prod_congr rfl fun y _ => by rw [prod,prod,r.fibres]

theorem Runs.paired_closed {M : Type} [CommMonoid M] (r : D.Runs h) (hw : Good D.board w)
    (p : V) (f : ℕ → M) :
    (∏ i ∈ closed p w, f (spare D.board p w (.inl i)).card) =
      ∏ j ∈ closed p w, f (spare D.board p w (.inr j)).card := by
  rw [← prod_coe_sort (closed p w),← prod_coe_sort (closed p w)]
  have he (e : Port V) : D.side w (· ∈ closed p w) e = (spare D.board p w e).card := by
    simp [side,spare,closed]
  have h' := (r.back hw p).paired f
  have he' (a : Port (closed p w)) : (D.slice w (closed p w)).level a =
      (spare D.board p w (liftPort _ a)).card := he _
  simp only [he'] at h'
  exact h'

omit [DecidableEq V] in
theorem Runs.residue_def (r : D.Runs h) (hw : Good D.board w) (p : V) (e : Port V) :
    D.residue p w e = max 1 (spare D.board p w e).card ∨ live p w (owner w e) := by
  by_cases hl : live p w (owner w e)
  · exact Or.inr hl
  left
  rw [residue]
  split
  next he =>
    have hp : owner w e ∈ spare D.board p w e := mem_spare.mpr ⟨hw.owner_hit he,hl⟩
    exact (max_eq_right (show 1 ≤ (spare D.board p w e).card from card_pos.mpr ⟨_,hp⟩)).symm
  next he => simp [spare,r.vanish hw he]

theorem Runs.back_card (r : D.Runs h) (hw : Good D.board w) (p : V) :
    (extensions D.board (closed p w) w).card =
      ∏ j ∈ closed p w, max 1 (spare D.board p w (.inr j)).card := by
  rw [r.completions hw p]
  refine prod_congr rfl fun j hj => (r.residue_def hw _ _).resolve_right ?_
  rw [owner_sink]
  intro hl
  apply mem_closed.mp hj
  simpa using (live_step p w (w.symm j)).mpr hl

end Film

end Mott.Switching
