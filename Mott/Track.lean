module

public import Mott.Packet

/-! Exact occupation histories with a dwell denominator at every cut. Concatenation joins two such histories by an insertion. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

abbrev Config (L : ℕ) := Site L → ℕ

def Jumps (x y : Site L) (a : Act L) (u v : Config L) : Prop :=
  match a with
  | .inl true => ∀ c, v c = u c + if c = x then 1 else 0
  | .inl false => ∀ c, u c = v c + if c = y then 1 else 0
  | .inr e => ∀ c, u c + (if c = dst e then 1 else 0) =
      v c + (if c = src e then 1 else 0)

def factorAt (x y : Site L) (a : Act L) (u v : Config L) : ℝ :=
  match a with
  | .inl true => bose (u x)
  | .inl false => bose (v y)
  | .inr e => bose (u (dst e)) * bose (v (src e))

/-- A history with regulator d on all cuts, including the first and last.
Insertions are actual changes of occupation. -/
inductive Track (x y : Site L) (d : Config L → ℝ) :
    List (Act L) → Config L → Config L → ℝ → Prop
  | nil (u : Config L) (hd : 0 < d u) : Track x y d [] u u (d u)⁻¹
  | cons {a : Act L} {l : List (Act L)} {u v w : Config L} {c : ℝ}
      (hd : 0 < d u) (h : Jumps x y a u v) (t : Track x y d l v w c) :
      Track x y d (a::l) u w (factorAt x y a u v * c / d u)

variable {x y : Site L} {d : Config L → ℝ}
  {l k : List (Act L)} {a : Act L} {u v w z : Config L} {c e : ℝ}

theorem Jumps.unique (h : Jumps x y a u v) (h' : Jumps x y a u w) : v = w := by
  funext i
  rcases a with b|t
  · cases b <;> specialize h i <;> specialize h' i <;> omega
  specialize h i; specialize h' i; omega

theorem Track.connect (hl : Track x y d l u v c) (hh : Jumps x y a v w)
    (hk : Track x y d k w z e) :
    Track x y d (l ++ (a::k)) u z (c * factorAt x y a v w * e) := by
  induction hl with
  | nil us hd =>
    rw [List.nil_append,show (d us)⁻¹ * factorAt x y a us w * e =
      factorAt x y a us w * e / d us by ring]
    exact .cons hd hh hk
  | @cons b l us vs ws cost hd h _ ih =>
    rw [List.cons_append,show factorAt x y b us vs * cost / d us * factorAt x y a ws w * e =
      factorAt x y b us vs * (cost * factorAt x y a ws w * e) / d us by ring]
    exact .cons hd h (ih hh)

theorem Track.unique (hl : Track x y d l u v c) (hk : Track x y d l u w e) :
    v = w ∧ c = e := by
  induction hl generalizing e with
  | nil => cases hk; exact ⟨rfl,rfl⟩
  | cons _ h _ ih =>
    cases hk with
    | cons _ h' hk =>
      obtain rfl := h.unique h'
      obtain ⟨rfl,rfl⟩ := ih hk
      exact ⟨rfl,rfl⟩

def actions (x y : Site L) (f : Fin n → Act L) (h : ℕ → Config L) :=
  ∏ i, factorAt x y (f i) (h i) (h (i.val+1))

structure Trace (x y : Site L) (d : Config L → ℝ) (f : Fin n → Act L)
    (u v : Config L) (c : ℝ) (h : ℕ → Config L) : Prop where
  first : h 0 = u
  rest : ∀ t ≥ n, h t = v
  positive : ∀ t ≤ n, 0 < d (h t)
  step : ∀ i : Fin n, Jumps x y (f i) (h i) (h (i.val+1))
  value : c = (∏ t ∈ range (n+1), (d (h t))⁻¹) * actions x y f h

theorem Track.trace (hl : Track x y d l u v c) :
    ∃ h, Trace x y d l.get u v c h := by
  induction hl with
  | nil u hd =>
    refine ⟨fun _ => u,rfl,fun _ _ => rfl,fun _ _ => hd,fun i => Fin.elim0 i,?_⟩
    simp [actions]
  | @cons a l u v w c hd hj _ ih =>
    obtain ⟨h,hh⟩ := ih
    let g : ℕ → Config L := fun t => Nat.casesOn t u h
    have h0 : g 0 = u := rfl
    have hs (t : ℕ) : g (t+1) = h t := rfl
    refine ⟨g,h0,?_,?_,?_,?_⟩
    · intro t ht
      cases t with
      | zero => simp at ht
      | succ t => exact hh.rest _ (Nat.le_of_succ_le_succ ht)
    · intro t ht
      cases t with
      | zero => exact hd
      | succ t => exact hh.positive _ (Nat.le_of_succ_le_succ ht)
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [List.get_cons_zero,Fin.val_zero,h0,hs,hh.first] using hj
      | succ i => exact hh.step i
    rw [actions]
    change _ = (∏ t ∈ range (l.length+1+1), (d (g t))⁻¹) *
      ∏ i : Fin (l.length+1), factorAt x y ((a::l).get i) (g i) (g (i.val+1))
    rw [Fin.prod_univ_succ,prod_range_succ',hh.value,actions]
    have hg (i : Fin l.length) : (a::l).get i.succ = l.get i := rfl
    simp only [List.get_cons_zero,hg,Fin.val_zero,Fin.val_succ,h0,hs,hh.first]
    ring

end Mott.Bath
