module

public import Mott.Track

/-! Index the two insertions as the ports of a single vertex. All other vertices retain their hop labels. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

variable {x y : Site L} {f : Fin n → Act L} {d : Config L → ℝ}
  {u v : Config L} {c : ℝ} {h : ℕ → Config L}

/-- A string of labeled hops interrupted by a raise and a drop, in
either order. -/
structure Layout (f : Fin n → Act L) where
  add : Fin n
  sub : Fin n
  raise : ∀ i, f i = .inl true ↔ i = add
  drop : ∀ i, f i = .inl false ↔ i = sub

namespace Layout

variable (F : Layout f)

theorem apart : F.add ≠ F.sub := by
  intro he
  have h1 := (F.raise F.add).mpr rfl
  rw [(F.drop F.add).mpr he] at h1
  simp at h1

def vertices := univ.erase F.sub
abbrev V := ↥F.vertices

@[simp] theorem mem {i : Fin n} : i ∈ F.vertices ↔ i ≠ F.sub := by simp [vertices]

def p : F.V := ⟨F.add,(F.mem).mpr F.apart⟩

theorem ne_sub (i : F.V) : i.val ≠ F.sub := F.mem.mp i.property
theorem ne_add {i : F.V} (hi : i ≠ F.p) : i.val ≠ F.add := fun e => hi (Subtype.ext e)

def sink (i : F.V) := if i = F.p then F.sub else i.val

@[simp] theorem sink_p : F.sink F.p = F.sub := by simp [sink]

theorem sink_ne {i : F.V} (hi : i ≠ F.p) : F.sink i = i.val := ite_eq_right hi

theorem inj : Function.Injective F.sink := by
  intro i j he
  by_cases hi : i = F.p
  · subst i
    by_contra hn
    rw [F.sink_p,F.sink_ne (Ne.symm hn)] at he
    exact F.ne_sub j he.symm
  by_cases hj : j = F.p
  · subst j
    rw [F.sink_ne hi,F.sink_p] at he
    exact (F.ne_sub i he).elim
  rw [F.sink_ne hi,F.sink_ne hj] at he
  exact Subtype.ext he

def edge (i : F.V) : Edge L := Sum.elim (fun _ => (0,true,0)) id (f i.val)

theorem label {i : F.V} (hi : i ≠ F.p) : f i.val = .inr (F.edge i) := by
  have h₁ := mt (F.raise _).mp (F.ne_add hi)
  have h₂ := mt (F.drop _).mp (F.ne_sub i)
  unfold edge
  cases he : f i.val with
  | inl b => cases b <;> contradiction
  | inr e => rfl

def place (x y : Site L) : Port F.V → Site L :=
  Sum.elim (fun i => if i = F.p then x else dst (F.edge i))
    (fun i => if i = F.p then y else src (F.edge i))

def moment : Port F.V → ℕ := Sum.elim (fun i => i.val.val) (fun i => (F.sink i).val)

def level (x y : Site L) (h : ℕ → Config L) : Port F.V → ℕ :=
  Sum.elim (fun i => h i.val (F.place x y (.inl i)))
    (fun i => h ((F.sink i).val+1) (F.place x y (.inr i)))

def film (x y : Site L) (h : ℕ → Config L) : Film F.V (Site L) where
  site := F.place x y
  time := F.moment
  level := F.level x y h
  up_inj := fun _ _ he => Subtype.ext (Fin.ext he)
  down_inj := fun _ _ he => F.inj (Fin.ext he)
  apart := by
    intro i j hs ht
    have he : i.val = F.sink j := Fin.ext ht
    by_cases hj : j = F.p
    · rw [hj,F.sink_p] at he; exact F.ne_sub _ he
    rw [F.sink_ne hj] at he
    obtain rfl := Subtype.ext he
    simp [place,hj,(src_ne_dst _).symm] at hs

def bonds (x y : Site L) (h : ℕ → Config L) : Bonds (F.film x y h) F.p where
  edge := F.edge
  out := by intro i hi; simp [film,place,hi]
  into := by intro i hi; simp [film,place,hi]
  together := by intro i hi; simp [film,moment,F.sink_ne hi]
  apart := by
    change F.add.val ≠ (F.sink F.p).val
    rw [F.sink_p]
    exact fun he => F.apart (Fin.ext he)

theorem complete (x y : Site L) (h : ℕ → Config L) :
    Complete (F.film x y h) F.p n where
  bound := by
    rintro (i|i)
    · exact i.val.isLt
    exact (F.sink i).isLt
  cover := by
    intro t ht
    by_cases he : (⟨t,ht⟩ : Fin n) = F.sub
    · left
      change (F.sink F.p).val = t
      rw [F.sink_p,← he]
    exact Or.inr ⟨⟨⟨t,ht⟩,F.mem.mpr he⟩,rfl⟩

theorem displays (x y : Site L) (h : ℕ → Config L) : (F.bonds x y h).Displays f where
  take i hi := (F.raise _).mpr (Fin.ext hi.symm)
  drop i hi := by
    change (F.sink F.p).val = i.val at hi
    rw [F.sink_p] at hi
    exact (F.drop _).mpr (Fin.ext hi.symm)
  move i j hj hi := by
    have he : j.val = i := Fin.ext hi
    exact he ▸ F.label hj

end Layout

end Mott.Bath
