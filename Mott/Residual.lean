module

public import Mott.Multiplicity

/-! The multiplicity of the remaining wirings after a prescribed open line has been removed. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {i j k p : V} {w z : Wiring V}

namespace Film

variable {D : Film V C} {h : ℕ → C → ℕ}

theorem pending_high (hw : Good D.board w) (hj : D.high (.inr j)) (T : Finset V) :
    D.queue.pending T w j = (active D.board w (.inr j)).filter fun i => w i ∈ T := by
  ext i
  rw [Queue.mem_pending,mem_filter,mem_active]
  have hw' : D.allows i (w i) := hw i
  have hq (hi : D.high (.inl i)) : D.queue.stamp j ≤ D.queue.stamp (w i) ↔
      D.time (.inr j) ≤ D.time (.inr (w i)) := by
    simp [queue,stamp,hj,hw'.2.1.mp hi]
  constructor
  · rintro ⟨⟨hi,he⟩,hq'⟩
    have he' : D.allows i j := he
    have hg := he'.2.1.mpr hj
    exact ⟨⟨hg,he'.1,(D.board.order _ _ he hg),(hq hg).mp hq'⟩,hi⟩
  rintro ⟨⟨hi,hl,ha,hb⟩,ht⟩
  exact ⟨⟨ht,hl,iff_of_true hi hj,by rw [ite_eq_left hj]; exact lt_of_le_of_ne ha (D.apart _ _ hl)⟩,(hq hi).mpr hb⟩

def residue (D : Film V C) (p : V) (w : Wiring V) (e : Port V) :=
  if D.high e then (spare D.board p w e).card else 1

theorem Runs.residual (r : D.Runs h) (hw : Good D.board w) (hj : j ∈ closed p w) :
    (D.queue.pending (closed p w) w j).card = D.residue p w (.inr j) := by
  rw [residue]
  split
  next he =>
    rw [pending_high hw he,spare]
    congr 1
    exact filter_congr fun i _ => by simp [live_step]
  next he =>
    have hs : D.queue.pending (closed p w) w j ⊆ D.queue.pending univ w j := by
      intro i hi
      obtain ⟨⟨_,hij⟩,hs⟩ := Queue.mem_pending.mp hi
      exact Queue.mem_pending.mpr ⟨⟨mem_univ _,hij⟩,hs⟩
    have hn : w.symm j ∈ D.queue.pending (closed p w) w j := by
      rw [Queue.mem_pending,w.apply_symm_apply]
      exact ⟨⟨hj,by simpa using hw (w.symm j)⟩,le_rfl⟩
    have ha := card_le_card hs
    rw [← D.queue.count_eq hw univ,r.multiplicity] at ha
    have := card_pos.mpr ⟨_,hn⟩
    unfold high at he
    omega

theorem Runs.completions (r : D.Runs h) (hw : Good D.board w) (p : V) :
    (extensions D.board (closed p w) w).card =
      ∏ j ∈ closed p w, D.residue p w (.inr j) := by
  rw [D.queue.fixed_card hw]
  exact prod_congr rfl fun _ hj => r.residual hw hj

end Film

end Mott.Switching
