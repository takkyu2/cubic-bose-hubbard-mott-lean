module

public import Mott.Shorten
public import Mott.Switch

/-! Port incidence for upward lines, including common high-side cuts for both types of endpoint. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Port (V : Type) := V ⊕ V

/-- Port inl a raises the occupation, port inr b lowers it. "High" refers
to transitions above one. The two ports of a hop are at different sites.
Only the downward timestamps need to be injective here. -/
structure Board (V C : Type) where
  site : Port V → C
  time : Port V → ℕ
  high : Port V → Prop
  allowed : V → V → Prop
  end_inj : Function.Injective (fun b => time (.inr b))
  kind : ∀ a b, allowed a b → (high (.inl a) ↔ high (.inr b))
  location : ∀ a b, allowed a b → site (.inl a) = site (.inr b)
  order : ∀ a b, allowed a b → high (.inl a) → time (.inl a) ≤ time (.inr b)
  exchange : ∀ a b c d, allowed a c → allowed b d → high (.inl a) →
    site (.inl a) = site (.inl b) → high (.inl b) →
    time (.inl a) ≤ time (.inr d) → time (.inl b) ≤ time (.inr c) → allowed a d

variable {C : Type} {p a b v : V} {w : Wiring V} {F : Board V C} {e f : Port V}

def Good (F : Board V C) (w : Wiring V) := ∀ i, F.allowed i (w i)

/-- The line starting at v is present at the high-side cut of port e. -/
def hit (F : Board V C) (w : Wiring V) (v : V) (e : Port V) :=
  F.high (.inl v) ∧ F.site (.inl v) = F.site e ∧
    F.time (.inl v) ≤ F.time e ∧ F.time e ≤ F.time (.inr (w v))

def owner (w : Wiring V) : Port V → V := Sum.elim id w.symm

omit [Fintype V] [DecidableEq V] in
@[simp] theorem owner_source (w : Wiring V) (a : V) : owner w (.inl a) = a := rfl
omit [Fintype V] [DecidableEq V] in
@[simp] theorem owner_sink (w : Wiring V) (a : V) : owner w (.inr a) = w.symm a := rfl
omit [Fintype V] [DecidableEq V] in
@[simp] theorem owner_sink' (w : Wiring V) (a : V) : owner w (.inr (w a)) = a := w.symm_apply_apply _

def relevant (F : Board V C) (p : V) (w : Wiring V) (e : Port V) :=
  F.high e ∧ live p w (owner w e)

def active (F : Board V C) (w : Wiring V) (e : Port V) :=
  univ.filter fun v => hit F w v e

def line (F : Board V C) (p : V) (w : Wiring V) (e : Port V) :=
  (active F w e).filter (live p w)

def spare (F : Board V C) (p : V) (w : Wiring V) (e : Port V) :=
  (active F w e).filter fun v => ¬live p w v

omit [DecidableEq V] in
@[simp] theorem mem_active : v ∈ active F w e ↔ hit F w v e := by simp [active]

omit [DecidableEq V] in
@[simp] theorem mem_line : v ∈ line F p w e ↔ hit F w v e ∧ live p w v := by simp [line]

omit [DecidableEq V] in
@[simp] theorem mem_spare : v ∈ spare F p w e ↔ hit F w v e ∧ ¬live p w v := by simp [spare]

omit [DecidableEq V] in
theorem balance (F : Board V C) (p : V) (w : Wiring V) (e : Port V) :
    (line F p w e).card + (spare F p w e).card = (active F w e).card :=
  card_filter_add_card_filter_not (live p w)

omit [Fintype V] [DecidableEq V] in
theorem Good.owner_hit (h : Good F w) (he : F.high e) : hit F w (owner w e) e := by
  cases e with
  | inl i => exact ⟨he,rfl,le_rfl,F.order _ _ (h i) he⟩
  | inr i =>
    obtain ⟨j,rfl⟩ := w.surjective i
    rw [owner_sink']
    have hj := (F.kind _ _ (h _)).mpr he
    exact ⟨hj,F.location _ _ (h j),F.order _ _ (h j) hj,le_rfl⟩

omit [DecidableEq V] in
theorem Good.mem (h : Good F w) (he : relevant F p w e) :
    owner w e ∈ line F p w e := mem_line.mpr ⟨h.owner_hit he.1,he.2⟩

omit [Fintype V] in
theorem Good.exchanged (h : Good F w) (ha : hit F w a e) (hb : hit F w b e) :
    Good F (shorten w a b) := by
  have he (i j : V) (hi : hit F w i e) (hj : hit F w j e) : F.allowed i (w j) :=
    F.exchange i j _ _ (h i) (h j) hi.1 (hi.2.1.trans hj.2.1.symm) hj.1
      (hi.2.2.1.trans hj.2.2.2) (hj.2.2.1.trans hi.2.2.2)
  intro i
  by_cases hia : i = a
  · subst i; rw [shorten_at]; exact he _ _ ha hb
  by_cases hib : i = b
  · subst i; rw [shorten_last]; exact he _ _ hb ha
  rw [shorten_other hia hib]; exact h i

end Mott.Switching
