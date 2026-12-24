module

public import Mott.Pending

/-! A finite diagram of occupation crossings and its forward and backward matching queues. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Time t indexes a jump and the cut immediately before it. A port of
level k crosses between occupation k and occupation k+1. Times need only
be distinct on each site, except that all arrivals and all departures
each have distinct times. -/
structure Film (V C : Type) where
  site : Port V → C
  time : Port V → ℕ
  level : Port V → ℕ
  up_inj : Function.Injective (fun i => time (.inl i))
  down_inj : Function.Injective (fun i => time (.inr i))
  apart : ∀ i j, site (.inl i) = site (.inr j) → time (.inl i) ≠ time (.inr j)

variable {C : Type} {i j k p : V} {w z : Wiring V}

namespace Film

variable (D : Film V C)

def high (e : Port V) := 0 < D.level e

def allows (i j : V) :=
  D.site (.inl i) = D.site (.inr j) ∧ (D.high (.inl i) ↔ D.high (.inr j)) ∧
    if D.high (.inr j) then D.time (.inl i) < D.time (.inr j)
    else D.time (.inr j) < D.time (.inl i)

def board : Board V C where
  site := D.site
  time := D.time
  high := D.high
  allowed := D.allows
  end_inj := D.down_inj
  kind := fun _ _ h => h.2.1
  location := fun _ _ h => h.1
  order := fun _ _ h ha => le_of_lt (by simpa [(h.2.1.mp ha)] using h.2.2)
  exchange := by
    intro a b c d hac hbd ha he hb had _
    have e := he.trans hbd.1
    have hd := hbd.2.1.mp hb
    refine ⟨e,iff_of_true ha hd,?_⟩
    rw [ite_eq_left hd]
    exact lt_of_le_of_ne had (D.apart a d e)

def stamp (j : V) : ℤ :=
  if D.high (.inr j) then D.time (.inr j) else -(D.time (.inr j) : ℤ) - 1

omit [Fintype V] [DecidableEq V] in
theorem stamp_injective : Function.Injective D.stamp := by
  intro i j h
  apply D.down_inj
  simp only [stamp] at h
  split_ifs at h <;> dsimp <;> omega

def queue : Queue D.board where
  stamp := D.stamp
  unique := D.stamp_injective
  same := fun j k => D.site (.inr j) = D.site (.inr k) ∧
    (D.high (.inr j) ↔ D.high (.inr k))
  group := fun _ _ _ h h' => ⟨h.1.symm.trans h'.1,h.2.1.symm.trans h'.2.1⟩
  nested := by
    intro i j k h ⟨he,hb⟩ hij
    refine ⟨hij.1.trans he,hij.2.1.trans hb,?_⟩
    have hv := hij.2.2
    change (if D.high (.inr j) then _ else _) at hv
    by_cases hk : D.high (.inr k)
    · simp only [stamp,hb,hk,ite_true] at h hv ⊢
      omega
    simp only [stamp,hb,hk,ite_false] at h hv ⊢
    omega

/-- The cut occupations agree with the recorded crossings, are stationary
elsewhere, and return to unit filling. -/
structure Runs (h : ℕ → C → ℕ) : Prop where
  start : ∀ x, h 0 x = 1
  finish : ∃ b, (∀ e, D.time e < b) ∧ ∀ x, h b x = 1
  up : ∀ i, let e : Port V := .inl i
            h (D.time e) (D.site e) = D.level e ∧ h (D.time e+1) (D.site e) = D.level e+1
  down : ∀ i, let e : Port V := .inr i
              h (D.time e) (D.site e) = D.level e+1 ∧ h (D.time e+1) (D.site e) = D.level e
  still : ∀ t x, (∀ e, D.time e = t → D.site e ≠ x) → h (t+1) x = h t x

end Film

end Mott.Switching
