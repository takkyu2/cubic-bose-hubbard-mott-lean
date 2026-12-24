module

public import Mott.Dynamics

/-! Removing any union of orbits gives a genuine occupation history from one particle per site back to one. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {i j p : V} {w : Wiring V}

namespace Film

variable (D : Film V C)

def liftPort (T : Finset V) : Port T → Port V := Sum.map Subtype.val Subtype.val

def slice (w : Wiring V) (T : Finset V) : Film T C where
  site := D.site ∘ liftPort T
  time := D.time ∘ liftPort T
  level := D.side w (· ∈ T) ∘ liftPort T
  up_inj := fun _ _ h => Subtype.ext (D.up_inj h)
  down_inj := fun _ _ h => Subtype.ext (D.down_inj h)
  apart := fun _ _ => D.apart _ _

variable {D} {h : ℕ → C → ℕ} {T : Finset V}


omit [DecidableEq V] in
theorem stock_still (hw : Good D.board w) {J : V → Prop} {x : C} {t : ℕ}
    (ha : ∀ i, J i → D.time (.inl i) = t → D.site (.inl i) ≠ x)
    (hb : ∀ i, J i → D.time (.inr (w i)) = t → D.site (.inr (w i)) ≠ x) :
    D.stock w J (t+1) x = D.stock w J t x := by
  have hp : (D.particles w (t+1) x).filter J = (D.particles w t x).filter J := by
    ext i
    simp only [mem_filter]
    exact and_congr_left fun hi => (steady hw (ha i hi) (hb i hi)).1
  have hd : (D.holes w (t+1) x).filter J = (D.holes w t x).filter J := by
    ext i
    simp only [mem_filter]
    exact and_congr_left fun hi => (steady hw (ha i hi) (hb i hi)).2
  rw [stock,stock,hp,hd]

omit [DecidableEq V] in
theorem Runs.stock_one (r : D.Runs h) (hw : Good D.board w) (J : V → Prop)
    {t : ℕ} {x : C} (he : h t x = 1) : D.stock w J t x = 1 := by
  have hp : D.particles w t x = ∅ := by rw [← card_eq_zero,r.particles hw,he]
  have hd : D.holes w t x = ∅ := by rw [← card_eq_zero,r.holes hw,he]
  simp [stock,hp,hd]

theorem Runs.slice (r : D.Runs h) (hw : Good D.board w) (hs : ∀ i, w i ∈ T ↔ i ∈ T) :
    (D.slice w T).Runs (D.stock w (· ∈ T)) where
  start := fun x => r.stock_one hw _ (r.start x)
  finish := by
    obtain ⟨b,hb,hb'⟩ := r.finish
    exact ⟨b,fun e => hb (liftPort T e),fun x => r.stock_one hw _ (hb' x)⟩
  up := by
    intro i
    refine ⟨?_,r.stock_top hw _ (.inl i.val)⟩
    have hh := r.stock_bot hw (· ∈ T) (.inl i.val)
    rw [owner_source,ite_eq_left i.property,Nat.add_zero] at hh
    exact hh
  down := by
    intro j
    refine ⟨r.stock_top hw _ (.inr j.val),?_⟩
    have hj : owner w (.inr j.val) ∈ T := by
      rw [owner_sink,← hs,w.apply_symm_apply]; exact j.property
    have hh := r.stock_bot hw (· ∈ T) (.inr j.val)
    rw [ite_eq_left hj,Nat.add_zero] at hh
    exact hh
  still := fun _ _ h' => stock_still hw
    (fun i hi => h' (.inl ⟨i,hi⟩))
    (fun i hi => h' (.inr ⟨w i,(hs i).mpr hi⟩))

omit [DecidableEq V] in
theorem closed_stable (p : V) (w : Wiring V) (i : V) :
    w i ∈ closed p w ↔ i ∈ closed p w := by simp [live_step]

def back (D : Film V C) (p : V) (w : Wiring V) := D.stock w (fun i => ¬ live p w i)

omit [DecidableEq V] in
theorem back_eq (D : Film V C) (p : V) (w : Wiring V) :
    D.back p w = D.stock w (· ∈ closed p w) := by
  have he : (fun i => ¬ live p w i) = (· ∈ closed p w) := by ext; simp
  rw [back,he]

theorem Runs.back (r : D.Runs h) (hw : Good D.board w) (p : V) :
    (D.slice w (closed p w)).Runs (D.back p w) := by
  rw [back_eq]
  exact r.slice hw (closed_stable _ _)

end Film

end Mott.Switching
