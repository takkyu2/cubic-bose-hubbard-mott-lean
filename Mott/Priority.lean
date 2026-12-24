module

public import Mott.Focus
public import Mott.Resect

/-! Debit an end at its first visit. At a start use the last remaining visit as its exchange partner. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {p a b v : V} {w : Wiring V} {F : Board V C} {e f : Port V}
omit [DecidableEq V]

def key (F : Board V C) (p : V) (w : Wiring V) (e : Port V) :=
  toLex (focus F p w e,subTime F e)

def tick (i : ℕ) (F : Board V C) (e : Port V) := toLex (i,subTime F e)

theorem key_inj (he : relevant F p w e) (hf : relevant F p w f)
    (hk : key F p w e = key F p w f) : e = f := by
  have h1 : focus F p w e = focus F p w f := congrArg (fun t => (ofLex t).1) hk
  have h2 : subTime F e = subTime F f := congrArg (fun t => (ofLex t).2) hk
  cases e with
  | inl a =>
    cases f with
    | inl b => exact congrArg Sum.inl (rank_inj he.2 hf.2 h1)
    | inr b => simp [subTime] at h2
  | inr a =>
    cases f with
    | inl b => simp [subTime] at h2
    | inr b =>
      simp only [subTime,Sum.elim_inr,Nat.add_right_cancel_iff] at h2
      exact congrArg Sum.inr (F.end_inj h2)

omit [Fintype V] in
theorem tick_lt {i j : ℕ} :
    tick i F f < tick j F e ↔ i < j ∨ i = j ∧ subTime F f < subTime F e :=
  Prod.Lex.lt_iff

theorem priority_end (hw : Good F w) {i : ℕ} (y : V) (hy : relevant F p w (.inr y)) :
    key F p w (.inr y) < tick i F e ↔
      ∃ v ∈ line F p w (.inr y), tick (rank p w v) F (.inr y) < tick i F e := by
  constructor
  · intro h
    obtain ⟨v,hv,hk⟩ := first_mem (show (line F p w (.inr y)).Nonempty from ⟨_,hw.mem hy⟩)
    exact ⟨v,hv,by rw [hk]; exact h⟩
  rintro ⟨v,hv,ht⟩
  have he : tick (firstIndex F p w (.inr y)) F (.inr y) ≤ tick (rank p w v) F (.inr y) := by
    rcases (first_le hv).eq_or_lt with h|h
    · rw [h]
    exact (tick_lt.mpr (Or.inl h)).le
  exact he.trans_lt ht

/-- Choose the two lines to be exchanged at a marked endpoint. -/
structure Selection (F : Board V C) (p : V) (w : Wiring V) (e : Port V) (a b : V) : Prop
    extends Change F p w e a b where
  high : F.high e
  start : ∀ x, e = .inl x → a = x ∧ ∀ v ∈ line F p w e, rank p w v ≤ rank p w b
  stop : ∀ y, e = .inr y → w b = y ∧ ∀ v ∈ line F p w e, rank p w a ≤ rank p w v

theorem select (hw : Good F w) (he : relevant F p w e) (hm : marked F p w e) :
    ∃ a b, Selection F p w e a b := by
  have h0 : (line F p w e).Nonempty := ⟨_,hw.mem he⟩
  cases e with
  | inl x =>
    obtain ⟨b,hb,hmax⟩ := last_mem h0
    obtain ⟨i,hi,he'⟩ := (show ∃ i ∈ line F p w (.inl x), rank p w x < rank p w i from hm)
    obtain ⟨h1,h2⟩ := mem_line.mp hb
    refine ⟨x,b,⟨⟨⟨h2,he'.trans_le (hmax _ hi)⟩,hw.owner_hit he.1,h1⟩,he.1,?_,?_⟩⟩
    · rintro _ h; exact ⟨Sum.inl.inj h,hmax⟩
    · simp
  | inr y =>
    obtain ⟨a,ha,hr⟩ := first_mem h0
    obtain ⟨h1,h2⟩ := mem_line.mp ha
    refine ⟨a,w.symm y,⟨⟨⟨he.2,hr.trans_lt hm⟩,h1,hw.owner_hit he.1⟩,he.1,?_,?_⟩⟩
    · simp
    rintro _ h
    exact ⟨(w.apply_symm_apply y).trans (Sum.inr.inj h),fun _ hv => hr.le.trans (first_le hv)⟩

end Mott.Switching
