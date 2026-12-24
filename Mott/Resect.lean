module

public import Mott.Ports

/-! Exchange two overlapping upward lines. At every port the total number present stays constant. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {p a b v : V} {w : Wiring V} {F : Board V C} {e f : Port V}

structure Change (F : Board V C) (p : V) (w : Wiring V) (e : Port V) (a b : V) : Prop extends
    Cut p w a b where
  first_hit : hit F w a e
  last_hit : hit F w b e

namespace Change


variable (c : Change F p w e a b)
include c

omit [Fintype V] in
theorem valid (hw : Good F w) : Good F (shorten w a b) :=
  hw.exchanged c.first_hit c.last_hit

omit [Fintype V] in
theorem common : hit F (shorten w a b) a e ∧ hit F (shorten w a b) b e := by
  obtain ⟨h,h',k,k'⟩ := c.first_hit
  obtain ⟨u,u',v,v'⟩ := c.last_hit
  simp only [hit,shorten_at,shorten_last]
  exact ⟨⟨h,h',k,v'⟩,⟨u,u',v,k'⟩⟩

omit [Fintype V] c in
theorem off (hva : v ≠ a) (hvb : v ≠ b) (f : Port V) :
    hit F (shorten w a b) v f ↔ hit F w v f := by
  simp only [hit,shorten_other hva hvb]

omit [Fintype V] in
theorem at_or_before (hf : F.time f ≤ F.time e) (v : V) :
    hit F (shorten w a b) v f ↔ hit F w v f := by
  by_cases hva : v = a
  · subst v
    simp only [hit,shorten_at,show F.time f ≤ F.time (.inr (w a)) from hf.trans c.first_hit.2.2.2,
      show F.time f ≤ F.time (.inr (w b)) from hf.trans c.last_hit.2.2.2]
  by_cases hvb : v = b
  · subst v
    simp only [hit,shorten_last,show F.time f ≤ F.time (.inr (w a)) from hf.trans c.first_hit.2.2.2,
      show F.time f ≤ F.time (.inr (w b)) from hf.trans c.last_hit.2.2.2]
  exact off hva hvb f

omit [Fintype V] in
theorem later (hf : F.time e ≤ F.time f) (v : V) :
    hit F (shorten w a b) v f ↔ hit F w (Equiv.swap a b v) f := by
  obtain ⟨h,h',k,k'⟩ := c.first_hit
  obtain ⟨u,u',j,j'⟩ := c.last_hit
  by_cases hva : v = a
  · subst v
    simp only [hit,shorten_at,Equiv.swap_apply_left,h,h',u,u',k.trans hf,j.trans hf]
  by_cases hvb : v = b
  · subst v
    simp only [hit,shorten_last,Equiv.swap_apply_right,h,h',u,u',k.trans hf,j.trans hf]
  rw [off hva hvb,Equiv.swap_apply_of_ne_of_ne hva hvb]

theorem active_card (f : Port V) :
    (active F (shorten w a b) f).card = (active F w f).card := by
  rcases le_total (F.time f) (F.time e) with h|h
  · have he : active F (shorten w a b) f = active F w f := by
      ext; rw [mem_active,mem_active,c.at_or_before h]
    rw [he]
  have he : (active F (shorten w a b) f).map (Equiv.swap a b).toEmbedding = active F w f := by
    ext i
    obtain ⟨v,rfl⟩ := (Equiv.swap a b).surjective i
    simp [c.later h]
  exact (card_map _).symm.trans (congrArg card he)

theorem spare_sub (f : Port V) : spare F p w f ⊆ spare F p (shorten w a b) f := by
  intro i hi
  obtain ⟨hu,hv⟩ := mem_spare.mp hi
  obtain ⟨hn,hx⟩ := c.toCut.stays_closed hv
  exact mem_spare.mpr ⟨by rw [hit,hx]; exact hu,hn⟩

end Change

end Mott.Switching
