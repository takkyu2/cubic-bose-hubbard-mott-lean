module

public import Mathlib

/-!
# Finite sampling laws, crossing probabilities and detours
-/

@[expose] public section
noncomputable section

/-!
## A minimal periodic Lipschitz height avoiding unavailable sites
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

def Near (r : ℕ) (i j : ZMod b) : Prop :=
  ∃ a : ℤ, |a| ≤ (r:ℤ) ∧ j = i + a

variable {r s : ℕ}

theorem near_self (r : ℕ) (i : ZMod b) : Near r i i := ⟨0,by simp,by simp⟩

theorem Near.rev (h : Near r i j) : Near r j i := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨-a,by simpa,?_⟩
  rw [Int.cast_neg,add_neg_cancel_right]

theorem Near.step (h : Near r i j) (h' : Near s j k) : Near (r+s) i k := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := h'
  exact ⟨a+c,by push_cast; exact (abs_add_le a c).trans (add_le_add ha hc),
    by rw [Int.cast_add,add_assoc]⟩

theorem Near.enlarge (h : Near r i j) (hr : r ≤ s) : Near s i j := by
  obtain ⟨a,ha,hj⟩ := h
  exact ⟨a,ha.trans (by exact_mod_cast hr),hj⟩

theorem next (i : ZMod b) : Near 1 i (i+1) := ⟨1,by simp,by simp⟩
theorem prev (i : ZMod b) : Near 1 i (i-1) := ⟨-1,by simp,by simp [sub_eq_add_neg]⟩

theorem near_one (h : Near 1 i j) : j = i ∨ j = i+1 ∨ j = i-1 := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [abs_le] at ha
  have : a = 0 ∨ a = 1 ∨ a = -1 := by omega
  rcases this with rfl|rfl|rfl <;> simp [sub_eq_add_neg]

def hood (i : ZMod b) (r : ℕ) : Finset (ZMod b) :=
  (Icc (-(r:ℤ)) (r:ℤ)).image (fun a : ℤ => i+a)

theorem in_hood : j ∈ hood i r ↔ Near r i j := by
  simp only [hood,Near,mem_image,mem_Icc,abs_le,eq_comm]

theorem hood_size (i : ZMod b) (r : ℕ) : (hood i r).card ≤ 2*r+1 := by
  apply card_image_le.trans
  rw [Int.card_Icc]
  omega

def Lipschitz (H : ZMod b → ℕ) : Prop := ∀ i, H i ≤ H (i+1)+1 ∧ H (i+1) ≤ H i+1

theorem Lipschitz.step {H : ZMod b → ℕ} (h : Lipschitz H) (e : Near 1 i j) :
    H i ≤ H j+1 := by
  rcases near_one e with rfl|rfl|rfl
  · omega
  · exact (h i).1
  · simpa using (h (i-1)).2

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

abbrev Node (b : ℕ) := ZMod b × ℕ
abbrev Field (b : ℕ) := Node b → Prop

def Climb (P : Field b) : ℕ → ZMod b → ℕ → Prop :=
  Nat.rec (motive := fun _ => ZMod b → ℕ → Prop)
    (fun _ l => l = 0) fun _ prev x l =>
      (∃ m, l = m+1 ∧ P (x,m) ∧ prev x m) ∨ prev (x+1) (l+1) ∨ prev (x-1) (l+1)

theorem climb_start (P : Field b) (i : ZMod b) (l : ℕ) : Climb P 0 i l ↔ l = 0 := Iff.rfl

theorem climb_step (P : Field b) (d : ℕ) (i : ZMod b) (l : ℕ) :
    Climb P (d+1) i l ↔ (∃ m, l = m+1 ∧ P (i,m) ∧ Climb P d i m) ∨
      Climb P d (i+1) (l+1) ∨ Climb P d (i-1) (l+1) := Iff.rfl

def Capped (P : Field b) (t : ℕ) : Prop := ∀ i l, P (i,l) → l < t

def level (P : Field b) (t : ℕ) (i : ZMod b) :=
  ((range (t+1)).filter (fun l => ∃ d, Climb P d i l)).sup id

variable {P : Field b} {l t d : ℕ}

theorem attained (P : Field b) (t : ℕ) (i : ZMod b) : ∃ d, Climb P d i (level P t i) := by
  let I := (range (t+1)).filter (fun l => ∃ d, Climb P d i l)
  have h : 0 ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),0,rfl⟩
  obtain ⟨l,hl,he⟩ := exists_mem_eq_sup I ⟨0,h⟩ id
  change level P t i = l at he
  rw [he]
  exact (mem_filter.mp hl).2

theorem limited (h : Capped P t) (hd : Climb P d i l) : l ≤ t := by
  induction d generalizing i l with
  | zero => rw [climb_start] at hd; omega
  | succ d ih =>
    rw [climb_step] at hd
    rcases hd with ⟨m,rfl,hm,_⟩|hu|hu
    · exact h i m hm
    · exact le_trans (Nat.le_succ _) (ih hu)
    · exact le_trans (Nat.le_succ _) (ih hu)

theorem level_ge (h : Capped P t) (hd : Climb P d i l) : l ≤ level P t i :=
  le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (limited h hd)),d,hd⟩)

theorem clipped (h : Capped P t) (i : ZMod b) : level P t i ≤ t := by
  obtain ⟨_,he⟩ := attained P t i
  exact limited h he

theorem safe (h : Capped P t) (i : ZMod b) : ¬P (i,level P t i) := by
  intro he
  obtain ⟨d,hd⟩ := attained P t i
  have hx : Climb P (d+1) i (level P t i+1) := Or.inl ⟨_,rfl,he,hd⟩
  exact Nat.not_succ_le_self _ (level_ge h hx)

theorem ramp (h : Capped P t) : Lipschitz (level P t) := by
  intro x
  constructor
  · obtain ⟨d,hd⟩ := attained P t x
    cases hx : level P t x with
    | zero => omega
    | succ l =>
      rw [hx] at hd
      have hx' : Climb P (d+1) (x+1) l := Or.inr (Or.inr (by simpa using! hd))
      exact Nat.add_le_add_right (level_ge h hx') _
  · obtain ⟨d,hd⟩ := attained P t (x+1)
    cases hx : level P t (x+1) with
    | zero => omega
    | succ l =>
      rw [hx] at hd
      have hx' : Climb P (d+1) x l := Or.inr (Or.inl hd)
      exact Nat.add_le_add_right (level_ge h hx') _

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

def traces : ℕ → ZMod b → ℕ → Finset (Finset (Node b)) :=
  Nat.rec (motive := fun _ => ZMod b → ℕ → Finset (Finset (Node b)))
    (fun _ _ => {∅}) fun _ prev i l =>
      {∅} ∪ ((prev i (l-1)).image (insert (i,l-1)) ∪ (prev (i+1) (l+1) ∪ prev (i-1) (l+1)))

theorem traces_start (i : ZMod b) (l : ℕ) : traces 0 i l = {∅} := rfl

theorem traces_step (d : ℕ) (i : ZMod b) (l : ℕ) :
    traces (d+1) i l = {∅} ∪ ((traces d i (l-1)).image (insert (i,l-1)) ∪
      (traces d (i+1) (l+1) ∪ traces d (i-1) (l+1))) := rfl

theorem traces_size (d : ℕ) (i : ZMod b) (l : ℕ) : (traces d i l).card ≤ 4^d := by
  induction d generalizing i l with
  | zero => simp [traces_start]
  | succ d ih =>
    rw [traces_step,pow_succ]
    refine card_union_le _ _ |>.trans ((Nat.add_le_add le_rfl
      ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (ih _ _))
      ((card_union_le _ _).trans (Nat.add_le_add (ih _ _) (ih _ _)))))).trans ?_)
    rw [card_singleton]
    have : 0 < 4^d := by positivity
    omega

def Data (P : Field b) (d : ℕ) (i : ZMod b) (l : ℕ) (S : Finset (Node b)) :=
  d+l = 2*S.card ∧ l ≤ S.card ∧ ∀ x ∈ S, P x ∧
    (∃ m ≤ d, Climb P m x.1 (x.2+1)) ∧ Near (S.card-l) i x.1

def Short (P : Field b) (d : ℕ) (i : ZMod b) (l : ℕ) :=
  Climb P d i l ∧ ∀ m, Climb P m i l → d ≤ m

variable {P : Field b} {d l : ℕ} {S : Finset (Node b)}

theorem Data.lower (hs : Data P d j (l+1) S) (hn : Near 1 i j) :
    Data P (d+1) i l S := by
  obtain ⟨he,hl,h⟩ := hs
  refine ⟨by omega,by omega,?_⟩
  intro x hx
  obtain ⟨hp,⟨m,hm,hx'⟩,hr⟩ := h x hx
  exact ⟨hp,⟨m,by omega,hx'⟩,(hn.step hr).enlarge (by omega)⟩

theorem Data.raise (hs : Data P d i l S) (hm : Short P (d+1) i (l+1))
    (ha : P (i,l)) : Data P (d+1) i (l+1) (insert (i,l) S) := by
  obtain ⟨he,hl,h⟩ := hs
  have hs' : (i,l) ∉ S := by
    intro hx
    obtain ⟨m,hh,hc⟩ := (h _ hx).2.1
    have := hm.2 m hc
    omega
  simp only [Data,card_insert_of_notMem hs']
  refine ⟨by omega,by omega,?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨ha,⟨_,le_rfl,hm.1⟩,near_self _ _⟩
  obtain ⟨hp,⟨m,hh,hx'⟩,hr⟩ := h x hx
  exact ⟨hp,⟨m,by omega,hx'⟩,hr.enlarge (by omega)⟩

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {d l t : ℕ} {P : Field b}

theorem record (hm : Short P d i l) (r : ℕ) (hr : d ≤ r) :
    ∃ S ∈ traces r i l, Data P d i l S := by
  induction r generalizing i l d with
  | zero =>
    have hd : d = 0 := by omega
    subst d
    have h : l = 0 := hm.1
    exact ⟨∅,by simp [traces_start],by simp [Data,h]⟩
  | succ r ih =>
    cases d with
    | zero =>
      have h : l = 0 := hm.1
      exact ⟨∅,by simp [traces_step],by simp [Data,h]⟩
    | succ d =>
      have hd := hm.1
      rw [climb_step] at hd
      rw [traces_step]
      rcases hd with ⟨m,rfl,hp,hc⟩|hc|hc
      · have hm' : Short P d i m := ⟨hc,fun q hq => Nat.le_of_succ_le_succ
          (hm.2 (q+1) (Or.inl ⟨_,rfl,hp,hq⟩))⟩
        obtain ⟨S,hs,h⟩ := ih hm' (by omega)
        exact ⟨_,mem_union.mpr (Or.inr (mem_union.mpr (Or.inl
          (mem_image_of_mem _ hs)))),h.raise hm hp⟩
      · have hm' : Short P d (i+1) (l+1) := ⟨hc,fun q hq => Nat.le_of_succ_le_succ
          (hm.2 (q+1) (Or.inr (Or.inl hq)))⟩
        obtain ⟨S,hs,h⟩ := ih hm' (by omega)
        exact ⟨_,mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
          (mem_union.mpr (Or.inl hs))))),h.lower (next i)⟩
      · have hm' : Short P d (i-1) (l+1) := ⟨hc,fun q hq => Nat.le_of_succ_le_succ
          (hm.2 (q+1) (Or.inr (Or.inr hq)))⟩
        obtain ⟨S,hs,h⟩ := ih hm' (by omega)
        exact ⟨_,mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
          (mem_union.mpr (Or.inr hs))))),h.lower (prev i)⟩

def possibilities (i : ZMod b) (u : ℕ) : Finset (Finset (Node b)) :=
  ((range (u+1)).biUnion (traces (2*u) i)).filter
    (fun S => S.card = u ∧ ∀ x ∈ S, Near (u-1) i x.1)

theorem poss_size (i : ZMod b) (u : ℕ) : (possibilities i u).card ≤ 32^u := by
  apply (card_filter_le _ _).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := range (u+1)) fun l _ => traces_size (2*u) i l).trans
  rw [sum_const,card_range,smul_eq_mul,pow_mul,show 32=2*4^2 by decide,mul_pow]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self

theorem support (i : ZMod b) (t : ℕ) (P : Field b) (hp : 0 < level P t i) :
    ∃ u, level P t i ≤ u ∧ ∃ S ∈ possibilities i u, ∀ x ∈ S, P x := by
  let V := {d | Climb P d i (level P t i)}
  have h : V.Nonempty := attained P t i
  have hm : Short P (sInf V) i (level P t i) :=
    ⟨Nat.sInf_mem h,fun _ hh => Nat.sInf_le hh⟩
  obtain ⟨S,_,he,hl,hs⟩ := record hm _ le_rfl
  obtain ⟨T,ht,he',hl',ht'⟩ := record hm (2*S.card) (by omega)
  have heq : S.card = T.card := by omega
  refine ⟨S.card,hl,T,mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,mem_range.mpr
    (Nat.lt_succ_of_le hl),ht⟩,heq.symm,?_⟩,fun x hx => (ht' x hx).1⟩
  exact fun x hx => (ht' x hx).2.2.enlarge (by omega)

end Roof

end

end BH

end

/-!
## Packing witnesses for high excursions on the periodic base
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

abbrev Point (b : ℕ) := Bool × Node b

def Apart (x y : Point b) :=
  ¬Near 1 x.2.1 y.2.1 ∨
    x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ (x.2.2+2 ≤ y.2.2 ∨ y.2.2+2 ≤ x.2.2)

def Spaced (x y : Node b) := ¬ Near (x.2+y.2-1) x.1 y.1

def Packed (U : Finset (Node b)) := (U : Set (Node b)).Pairwise Spaced

def weight (U : Finset (Node b)) := ∑ x ∈ U, x.2

def Selections (x : Node b) := (univ : Finset Bool) ×ˢ possibilities x.1 x.2

def sample (x : Bool × Finset (Node b)) : Finset (Point b) :=
  x.2.image (fun y => (x.1,y))

theorem sample_spec {x : Node b} {y : Bool × Finset (Node b)} (hy : y ∈ Selections x) :
    (sample y).card = x.2 ∧ ∀ p ∈ sample y, p.1 = y.1 ∧ Near (x.2-1) x.1 p.2.1 := by
  obtain ⟨he,hd⟩ := (mem_filter.mp (mem_product.mp hy).2).2
  refine ⟨(card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).trans he,?_⟩
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  exact ⟨rfl,hd a ha⟩

theorem sample_pair {x y : Node b} {p q : Point b} (hd : Spaced x y)
    (hx : 0 < x.2) (hy : 0 < y.2)
    (hp : Near (x.2-1) x.1 p.2.1) (hq : Near (y.2-1) y.1 q.2.1) :
    ¬Near 1 p.2.1 q.2.1 := by
  intro he
  exact hd (((hp.step he).step hq.rev).enlarge (by omega))

def Paint (σ : ZMod b → Bool) := ∀ i, σ i ≠ σ (i+1)

theorem Paint.coincide {σ : ZMod b → Bool} (h : Paint σ)
    (hp : σ i = σ j) (hn : Near 1 i j) : i = j := by
  rcases near_one hn with rfl|rfl|rfl
  · rfl
  · exact False.elim (h i hp)
  exact False.elim (h (i-1) (by simpa using hp.symm))

theorem pigment [NeZero b] (h : Even b) : ∃ σ : ZMod b → Bool, Paint σ := by
  use fun a => decide (a.val % 2 = 0)
  intro x
  have hx := x.val_lt
  obtain ⟨m,hm⟩ := h
  simp only [ne_eq,decide_eq_decide,ZMod.val_add,ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (show 1 < b by omega)]
  rcases (show x.val+1 ≤ b by omega).eq_or_lt with he|he
  · rw [he,Nat.mod_self];omega
  rw [Nat.mod_eq_of_lt he]
  omega

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

theorem pick (σ : ZMod b → Bool) (h : Paint σ) (x : Node b)
    (y : Bool × Finset (Node b)) (hy : y ∈ Selections x) (hx : 0 < x.2) :
    ∃ S ⊆ sample y, (S : Set (Point b)).Pairwise Apart ∧ x.2+2 ≤ 6*S.card := by
  let c : Point b → Bool × Bool := fun p => (σ p.2.1, decide (p.2.2 % 2 = 0))
  let d := (x.2-1)/4
  have hd : (univ : Finset (Bool × Bool)).card * d < (sample y).card := by
    rw [(sample_spec hy).1]
    simp only [card_univ,Fintype.card_prod,Fintype.card_bool]
    unfold d
    omega
  obtain ⟨q,_,hq⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun p _ => mem_univ (c p)) hd
  refine ⟨_,filter_subset _ _,?_,show x.2+2 ≤ 6*((sample y).filter (fun p => c p = q)).card by
    unfold d at hq; omega⟩
  intro a ha b hb hab
  obtain ⟨ha,hca⟩ := mem_filter.mp ha
  obtain ⟨hb,hcb⟩ := mem_filter.mp hb
  have he := hca.trans hcb.symm
  simp only [c,Prod.mk.injEq,decide_eq_decide] at he
  by_cases hh : Near 1 a.2.1 b.2.1
  · have heq := h.coincide he.1 hh
    have hs := ((sample_spec hy).2 a ha).1.trans ((sample_spec hy).2 b hb).1.symm
    have hn : a.2.2 ≠ b.2.2 := fun h => hab (Prod.ext hs (Prod.ext heq h))
    exact Or.inr ⟨hs,heq,by omega⟩
  exact Or.inl hh

theorem choose_set {U : Finset (Node b)} (h : Packed U) (hu : ∀ x ∈ U, 0 < x.2)
    {σ : ZMod b → Bool} (hc : Paint σ) {w : Node b → Bool × Finset (Node b)}
    (hw : ∀ x ∈ U, w x ∈ Selections x) :
    ∃ S ⊆ U.biUnion (sample ∘ w), (S : Set (Point b)).Pairwise Apart ∧
      weight U+2*U.card ≤ 6*S.card := by
  choose! V hv ha he using (fun x hx => pick σ hc x (w x) (hw x hx) (hu x hx))
  have hn {x y : Node b} (hx : x ∈ U) (hy : y ∈ U) (hd : x ≠ y)
      {p q : Point b} (hp : p ∈ V x) (hq : q ∈ V y) : ¬Near 1 p.2.1 q.2.1 :=
    sample_pair (h hx hy hd) (hu _ hx) (hu _ hy)
      ((sample_spec (hw _ hx)).2 _ (hv _ hx hp)).2
      ((sample_spec (hw _ hy)).2 _ (hv _ hy hq)).2
  refine ⟨U.biUnion V,biUnion_mono fun x hx => hv x hx,?_,?_⟩
  · intro p hp q hq hpq
    obtain ⟨x,hx,ha'⟩ := mem_biUnion.mp hp
    obtain ⟨y,hy,hb'⟩ := mem_biUnion.mp hq
    by_cases e : x = y
    · subst y;exact ha x hx ha' hb' hpq
    exact Or.inl (hn hx hy e ha' hb')
  · have hd : (U : Set (Node b)).PairwiseDisjoint V := by
      intro x hx y hy e
      exact disjoint_left.mpr fun p hp hq => hn hx hy e hp hq (near_self _ _)
    have hh := sum_le_sum (s := U) he
    rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at hh
    rw [card_biUnion hd,weight,mul_comm 2]
    exact hh

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {U : Finset (Node b)}

theorem Spaced.rev {x y : Node b} (h : Spaced x y) : Spaced y x := by
  intro he
  rw [add_comm y.2] at he
  exact h he.rev

def halo (x : Node b) := hood x.1 (2*x.2)
def surround (U : Finset (Node b)) := U.biUnion halo

theorem surround_size (h : ∀ x ∈ U, 0 < x.2) :
    (surround U).card ≤ 5*weight U := by
  apply card_biUnion_le.trans
  rw [weight,mul_sum]
  apply sum_le_sum
  intro x hx
  exact (hood_size _ _).trans (by have := h x hx; omega)

theorem select (U : Finset (Node b)) :
    ∃ V ⊆ U, Packed V ∧ ∀ x ∈ U, ∃ y ∈ V, x.2 ≤ y.2 ∧ Near (2*y.2-1) y.1 x.1 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h|h
    · subst U;exact ⟨∅,Subset.rfl,by simp [Packed],by simp⟩
    obtain ⟨x,hx,hmax⟩ := exists_max_image U Prod.snd h
    let S := U.filter (Spaced x)
    have hs := filter_subset (Spaced x) U
    have hnx : x ∉ S := fun he => (mem_filter.mp he).2 (near_self _ _)
    have hl : S ⊂ U := ⟨hs,fun hu => hnx (hu hx)⟩
    obtain ⟨V,hv,hd,hw⟩ := ih S hl
    refine ⟨insert x V,insert_subset hx (hv.trans hs),?_,?_⟩
    · intro y hy z hz h'
      rcases mem_insert.mp hy with rfl|hy₀ <;> rcases mem_insert.mp hz with rfl|hz₀
      · exact False.elim (h' rfl)
      · exact (mem_filter.mp (hv hz₀)).2
      · exact ((mem_filter.mp (hv hy₀)).2).rev
      exact hd hy₀ hz₀ h'
    · intro y hy
      by_cases he : Spaced x y
      · obtain ⟨z,hz,h',hn⟩ := hw y (mem_filter.mpr ⟨hy,he⟩)
        exact ⟨z,mem_insert_of_mem hz,h',hn⟩
      have ht := hmax y hy
      exact ⟨x,mem_insert_self _ _,ht,(not_not.mp he).enlarge (by omega)⟩

end Roof

end

end BH

end

/-!
## Finite product probability and resampling at a specified set of indices
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

structure Law (Ω : Type) [Fintype Ω] where
  pm : Ω → ℝ
  nn : ∀ a, 0 ≤ pm a
  mass : ∑ a, pm a = 1

namespace Law

variable {Ω T : Type} [Fintype Ω] [Fintype T] (p : Law Ω)

def avg (f : Ω → ℝ) := ∑ a, f a * p.pm a

theorem const (c : ℝ) : p.avg (fun _ => c) = c := by
  rw [avg,← mul_sum,p.mass,mul_one]

theorem add (f k : Ω → ℝ) :
    p.avg (fun a => f a + k a) = p.avg f + p.avg k := by
  simp only [avg,add_mul,sum_add_distrib]

theorem sub (f k : Ω → ℝ) :
    p.avg (fun a => f a - k a) = p.avg f - p.avg k := by
  simp only [avg,sub_mul,sum_sub_distrib]

theorem smul (c : ℝ) (f : Ω → ℝ) :
    p.avg (fun a => c * f a) = c * p.avg f := by
  simp only [avg,mul_assoc,← mul_sum]

theorem mul (f : Ω → ℝ) (c : ℝ) :
    p.avg (fun a => f a * c) = p.avg f * c := by
  simp only [avg,mul_right_comm _ c,← sum_mul]

theorem sum {ι : Type} (I : Finset ι) (f : ι → Ω → ℝ) :
    p.avg (fun a => ∑ i ∈ I, f i a) = ∑ i ∈ I, p.avg (f i) := by
  simp only [avg,sum_mul]
  rw [sum_comm]

theorem swap (q : Law T) (f : Ω → T → ℝ) :
    p.avg (fun a => q.avg (f a)) = q.avg (fun b => p.avg (fun a => f a b)) := by
  simp only [avg,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

variable {p} {f k : Ω → ℝ}

theorem mono (p : Law Ω) (h : ∀ a, f a ≤ k a) : p.avg f ≤ p.avg k :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h a) (p.nn a)

theorem on_support (p : Law Ω) (h : ∀ a, 0 < p.pm a → f a ≤ k a) : p.avg f ≤ p.avg k := by
  apply sum_le_sum
  intro a _
  rcases (p.nn a).eq_or_lt with ha|ha
  · simp [← ha]
  exact mul_le_mul_of_nonneg_right (h a ha) ha.le

theorem congr (p : Law Ω) (h : ∀ a, 0 < p.pm a → f a = k a) : p.avg f = p.avg k :=
  le_antisymm (p.on_support fun a ha => (h a ha).le)
    (p.on_support fun a ha => (h a ha).ge)

theorem nonneg (p : Law Ω) (hf : ∀ a, 0 ≤ f a) : 0 ≤ p.avg f :=
  sum_nonneg fun a _ => mul_nonneg (hf a) (p.nn a)

theorem witness (p : Law Ω) : ∃ a, 0 < p.pm a := by
  by_contra! h
  exact (by linarith only [p.mass,sum_nonpos (s := univ) fun a _ => h a] : False)

theorem pos (p : Law Ω) (hf : ∀ a, 0 < f a) : 0 < p.avg f := by
  obtain ⟨a,ha⟩ := p.witness
  exact lt_of_lt_of_le (mul_pos (hf a) ha)
    (single_le_sum (f := fun i => f i * p.pm i)
      (fun i _ => mul_nonneg (hf i).le (p.nn i)) (mem_univ a))

theorem jensen (p : Law Ω) (f : Ω → ℝ) :
    Real.exp (p.avg f) ≤ p.avg (fun a => Real.exp (f a)) := by
  have he := p.mono fun a => Real.add_one_le_exp (f a-p.avg f)
  simp only [p.add,p.sub,p.const,sub_self,zero_add,Real.exp_sub,div_eq_mul_inv,p.mul] at he
  rw [← div_eq_mul_inv,one_le_div (Real.exp_pos _)] at he
  exact he

end Law

end

section

namespace Law

variable {Ω T : Type} [Fintype Ω] [Fintype T]

def unit (x : Ω) : Law Ω where
  pm a := if x = a then 1 else 0
  nn _ := by split <;> simp
  mass := by simp

theorem unit_avg (x : Ω) (f : Ω → ℝ) : (unit x).avg f = f x := by
  simp [unit,avg,mul_ite]

def mix (p : Law Ω) (q : Ω → Law T) : Law T where
  pm i := p.avg fun a => (q a).pm i
  nn i := p.nonneg fun a => (q a).nn i
  mass := by rw [← p.sum univ (fun i a => (q a).pm i)];simp only [mass,p.const]

theorem mix_avg (p : Law Ω) (q : Ω → Law T) (f : T → ℝ) :
    (p.mix q).avg f = p.avg (fun a => (q a).avg f) := by
  simp only [avg,mix,mul_sum,sum_mul]
  rw [sum_comm];exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

def tilt (p : Law Ω) (f : Ω → ℝ) (hf : ∀ a, 0 < f a) : Law Ω where
  pm a := f a*p.pm a / p.avg f
  nn a := div_nonneg (mul_nonneg (hf a).le (p.nn a)) (p.pos hf).le
  mass := by rw [← sum_div]; exact div_self (p.pos hf).ne'

theorem tilt_avg (p : Law Ω) (f : Ω → ℝ) (hf : ∀ a, 0 < f a) (k : Ω → ℝ) :
    (p.tilt f hf).avg k = p.avg (fun a => f a*k a) / p.avg f := by
  simp only [tilt,avg,← mul_div_assoc,← sum_div,mul_assoc,mul_left_comm (k _)]

theorem jensen_fee (p : Law Ω) (f : Ω → ℝ) (hf : ∀ a, 0 < f a) (k : Ω → ℝ) {c : ℝ}
    (hc : p.avg (fun a => f a*k a) ≤ p.avg f*c) :
    p.avg f ≤ Real.exp c * p.avg (fun a => f a*Real.exp (-k a)) := by
  have hx := (p.tilt f hf).jensen (fun a => -k a)
  have hn (a : Law Ω) : a.avg (fun i => -k i) = -a.avg k := by simp [avg]
  rw [hn,tilt_avg,tilt_avg,Real.exp_neg,← one_div] at hx
  have he : Real.exp (p.avg (fun a => f a*k a) / p.avg f) ≤ Real.exp c :=
    Real.exp_le_exp.mpr ((div_le_iff₀' (p.pos hf)).mpr hc)
  have ht := (one_div_le_one_div_of_le (Real.exp_pos _) he).trans hx
  rw [div_le_div_iff₀ (Real.exp_pos _) (p.pos hf),one_mul,mul_comm _ (Real.exp c)] at ht
  exact ht

end Law

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

def Knows (I : Finset κ) {X : Type} (f : (κ → Ω) → X) : Prop :=
  ∀ A B, (∀ i ∈ I, A i = B i) → f A = f B

def patch (I : Finset κ) (A B : κ → Ω) := fun i => if i ∈ I then A i else B i

omit [Fintype κ] [Fintype Ω] in
theorem patch_yes {i : κ} {I : Finset κ} (hi : i ∈ I) (A B : κ → Ω) :
    patch I A B i = A i := ite_eq_left hi

omit [Fintype κ] [Fintype Ω] in
theorem patch_no {i : κ} {I : Finset κ} (hi : i ∉ I) (A B : κ → Ω) :
    patch I A B i = B i := ite_eq_right hi

omit [Fintype κ] [Fintype Ω] in
theorem Knows.patch_eq {I : Finset κ} {X : Type} {f : (κ → Ω) → X} (hf : Knows I f)
    (A B : κ → Ω) : f (patch I A B) = f A :=
  hf _ _ fun _ hi => patch_yes hi _ _

omit [Fintype κ] [Fintype Ω] in
theorem Knows.extends_to {I J : Finset κ} {X : Type} {f : (κ → Ω) → X} (hf : Knows I f)
    (h : I ⊆ J) : Knows J f :=
  fun A B hab => hf A B fun i hi => hab i (h hi)

namespace Law

def pi (p : κ → Law Ω) : Law (κ → Ω) where
  pm A := ∏ i, (p i).pm (A i)
  nn _ := prod_nonneg fun _ _ => nn _ _
  mass := by rw [← Fintype.prod_sum (fun i a => (p i).pm a)];simp only [mass,prod_const_one]

theorem pi_prod (p : κ → Law Ω) (f : κ → Ω → ℝ) :
    (pi p).avg (fun A => ∏ i, f i (A i)) = ∏ i, (p i).avg (f i) := by
  simp only [pi,avg,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => f i a * (p i).pm a)).symm

theorem pi_one (p : κ → Law Ω) (i : κ) (f : Ω → ℝ) :
    (pi p).avg (fun A => f (A i)) = (p i).avg f := by
  let v := fun j a => if j=i then f a else 1
  have hr (A : κ → Ω) : f (A i) = ∏ j, v j (A j) := by simp [v]
  have ht (j) : (p j).avg (v j) = if j=i then (p i).avg f else 1 := by
    by_cases h : j=i <;> simp [v,h,const]
  simp_rw [hr,pi_prod,ht]
  simp

theorem pi_subprod (p : κ → Law Ω) (I : Finset κ) (f : κ → Ω → ℝ) :
    (pi p).avg (fun A => ∏ i ∈ I, f i (A i)) = ∏ i ∈ I, (p i).avg (f i) := by
  let v := fun i a => if i ∈ I then f i a else 1
  have ht (i) : (p i).avg (v i) = if i ∈ I then (p i).avg (f i) else 1 := by
    by_cases h : i ∈ I <;> simp [v,h,const]
  simpa only [ht,v,← prod_filter,filter_mem_eq_inter,univ_inter] using pi_prod p v

end Law

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

omit [Fintype κ] [Fintype Ω] in
def splice (I : Finset κ) : Equiv.Perm ((κ → Ω) × (κ → Ω)) where
  toFun u := (patch I u.1 u.2,patch I u.2 u.1)
  invFun u := (patch I u.1 u.2,patch I u.2 u.1)
  left_inv u := by
    ext <;> simp only [patch] <;> split <;> rfl
  right_inv u := by
    ext <;> simp only [patch] <;> split <;> rfl

namespace Law

theorem shuffle (I : Finset κ) (p q : κ → Law Ω) (f : (κ → Ω) → (κ → Ω) → ℝ) :
    (pi p).avg (fun A => (pi q).avg (f A)) =
    (pi (patch I p q)).avg fun A => (pi (patch I q p)).avg fun B =>
      f (patch I A B) (patch I B A) := by
  let r := fun u : (κ → Ω) × (κ → Ω) => f u.1 u.2 * (pi q).pm u.2 * (pi p).pm u.1
  have hr := (Equiv.sum_comp (splice I) r).symm
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hr
  simp only [avg,sum_mul]
  apply hr.trans
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  change f (patch I A B) (patch I B A) * (pi q).pm (patch I B A) *
    (pi p).pm (patch I A B) = _
  rw [mul_assoc,mul_assoc]
  congr 1
  simp only [pi,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by by_cases h : i ∈ I <;> simp [patch,h,mul_comm]

theorem pi_mix (p : κ → Law Ω) (q : κ → Ω → Law T) (f : (κ → T) → ℝ) :
    (pi (fun i => (p i).mix (q i))).avg f =
      (pi p).avg fun A => (pi fun i => q i (A i)).avg f := by
  simp only [avg,pi,mix,sum_mul]
  rw [sum_comm]
  have he (Y : κ → T) : (∏ i, ∑ a, (q i a).pm (Y i)*(p i).pm a) =
      ∑ A : κ → Ω, ∏ i, (q i (A i)).pm (Y i) * (p i).pm (A i) :=
    Fintype.prod_sum _
  simp only [← prod_mul_distrib,he,mul_sum,mul_assoc]

end Law

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Law

variable (p q : κ → Law Ω) {I J : Finset κ} {f h : (κ → Ω) → ℝ}

theorem pi_patch (I : Finset κ) (f : (κ → Ω) → ℝ) :
    (pi (patch I p q)).avg f =
      (pi p).avg (fun A => (pi q).avg fun B => f (patch I A B)) := by
  rw [shuffle I p q (fun A B => f (patch I A B))]
  have he (A B : κ → Ω) : patch I (patch I A B) (patch I B A) = A := by
    ext i;by_cases h : i ∈ I <;> simp [patch,h]
  simp only [he,const]

theorem pi_refresh (I : Finset κ) (f : (κ → Ω) → ℝ) :
    (pi p).avg (fun A => (pi p).avg fun B => f (patch I A B)) =
      (pi p).avg f := by
  rw [← pi_patch,show patch I p p = p by ext;simp [patch]]

theorem pi_local (hf : Knows I f) (he : ∀ i ∈ I, p i = q i) :
    (pi p).avg f = (pi q).avg f := by
  have hp : patch I p q = q := by
    ext i
    by_cases h : i ∈ I
    · exact (patch_yes h p q).trans (he i h)
    exact patch_no h _ _
  rw [← hp,pi_patch]
  simp only [hf.patch_eq,const]

theorem pi_indep (hd : Disjoint I J) (hf : Knows I f) (hh : Knows J h) :
    (pi p).avg (fun A => f A*h A) = (pi p).avg f * (pi p).avg h := by
  rw [← pi_refresh p I (fun A => f A*h A)]
  have he (A B : κ → Ω) : h (patch I A B) = h B :=
    hh _ _ fun _ hi => patch_no (disjoint_left.mp hd.symm hi) _ _
  simp only [hf.patch_eq,he,smul,mul]

theorem pi_update (i : κ) (f : (κ → Ω) → ℝ) :
    (pi p).avg f = (pi p).avg fun A => (p i).avg fun a => f (Function.update A i a) := by
  rw [← pi_refresh p {i}ᶜ f]
  have he (A B : κ → Ω) : patch {i}ᶜ A B = Function.update A i (B i) := by
    ext j
    by_cases h : j=i <;> simp [patch,h]
  simp only [he]
  exact congrArg (pi p).avg (funext fun A => pi_one p i (fun a => f (Function.update A i a)))

theorem pi_fixed (A : κ → Ω) (f : (κ → Ω) → ℝ) :
    (pi (fun i => unit (A i))).avg f = f A := by
  simp [avg,pi,unit,prod_ite_zero,← funext_iff,mul_ite]

end Law

end

end BH

end

/-!
## Finite simultaneous choices and exponential bounds on exceptional events
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

namespace Law

variable {Ω ι κ : Type} [Fintype Ω] (p : Law Ω)

def prob (E : Ω → Prop) := p.avg (fun a => if E a then 1 else 0)

def restrict (E : Ω → Prop) (f : Ω → ℝ) := p.avg (fun a => if E a then f a else 0)

theorem prob_nn (E : Ω → Prop) : 0 ≤ p.prob E :=
  p.nonneg fun _ => by split <;> simp

theorem prob_le {E F : Ω → Prop} (h : ∀ a, E a → F a) : p.prob E ≤ p.prob F := by
  apply p.mono
  intro a
  split_ifs <;> first | simp | tauto

theorem prob_one (E : Ω → Prop) : p.prob E ≤ 1 := by
  apply le_trans _ (p.const 1).le
  exact p.mono fun a => by split <;> simp

theorem union_bound {E : Ω → Prop} (S : Finset ι) (G : ι → Ω → Prop)
    (h : ∀ a, E a → ∃ i ∈ S, G i a) :
    p.prob E ≤ ∑ i ∈ S, p.prob (G i) := by
  unfold prob
  rw [← p.sum S (fun i a => if G i a then 1 else 0)]
  apply p.mono
  intro a
  have hn (i) : (0:ℝ) ≤ if G i a then 1 else 0 := by split <;> simp
  split
  next ha =>
    obtain ⟨i,hi,hg⟩ := h a ha
    simpa only [hg,ite_true] using single_le_sum (s := S)
      (f := fun j => if G j a then (1:ℝ) else 0) (fun j _ => hn j) hi
  exact sum_nonneg fun i _ => hn i

theorem choose_bound [Nonempty κ] {E : Ω → Prop} (I : Finset ι) (S : ι → Finset κ)
    (G : ι → κ → Ω → Prop) (c : ℝ)
    (h : ∀ a, E a → ∀ i ∈ I, ∃ y ∈ S i, G i y a)
    (hg : ∀ y : ι → κ, (∀ i ∈ I, y i ∈ S i) → p.prob (fun a => ∀ i ∈ I, G i (y i) a) ≤ c) :
    p.prob E ≤ (∏ i ∈ I, ((S i).card:ℝ))*c := by
  let f (z : ∀ i, i ∈ I → κ) (i : ι) := if h : i ∈ I then z i h else Classical.arbitrary κ
  let X := I.pi (fun i => S i)
  have hu : p.prob E ≤ ∑ z ∈ X, p.prob (fun a => ∀ i ∈ I, G i (f z i) a) := by
    refine p.union_bound X (fun z a => ∀ i ∈ I, G i (f z i) a) ?_
    intro a ha
    choose z hz hz' using h a ha
    exact ⟨z,mem_pi.mpr hz,fun i hi => by simpa [f,hi] using hz' i hi⟩
  apply hu.trans
  apply (sum_le_sum (s := X) fun z hz => hg (f z) (fun i hi => by
    simpa [f,hi] using mem_pi.mp hz i hi)).trans
  simp [X,card_pi]

end Law

end

section

namespace Law

variable {Ω ι κ : Type} [Fintype Ω] (p : Law Ω)

theorem choose_product [Nonempty κ] (I : Finset ι) (S : ι → Finset κ)
    (G : ι → κ → Ω → ℝ) {c : ℝ}
    (h : ∀ y : ι → κ, (∀ i ∈ I, y i ∈ S i) →
      p.avg (fun a => ∏ i ∈ I, G i (y i) a) ≤ c) :
    p.avg (fun a => ∏ i ∈ I, ∑ k ∈ S i, G i k a) ≤ (∏ i ∈ I, ((S i).card:ℝ))*c := by
  let f (z : ∀ i, i ∈ I → κ) (i : ι) := if h : i ∈ I then z i h else Classical.arbitrary κ
  let X := I.pi (fun i => S i)
  let K (z : ∀ i, i ∈ I → κ) (a : Ω) := ∏ i ∈ I, G i (f z i) a
  have he (a : Ω) : (∏ i ∈ I, ∑ k ∈ S i, G i k a) = ∑ z ∈ X, K z a := by
    rw [prod_sum I (fun i => S i) (fun i k => G i k a)]
    refine sum_congr rfl fun z _ => ?_
    unfold K
    rw [← prod_attach I]
    exact prod_congr rfl fun i _ => by simp [f,i.2]
  simp_rw [he]
  rw [p.sum X K]
  apply (sum_le_sum (s := X) fun z hz => h (f z) (fun i hi => by
    simpa [f,hi] using mem_pi.mp hz i hi)).trans
  simp [X,card_pi]

theorem interpolate (f g : Ω → ℝ) {c A B : ℝ} (hc : 0 ≤ c) (hd : c ≤ 1)
    (hf : p.avg (fun a => Real.exp (f a)) ≤ Real.exp A)
    (hg : p.avg (fun a => Real.exp (g a)) ≤ Real.exp B) :
    p.avg (fun a => Real.exp ((1-c)*f a+c*g a)) ≤ Real.exp ((1-c)*A+c*B) := by
  let x := (1-c)*A+c*B
  have hp := sub_nonneg.mpr hd
  have hx (a : Ω) : Real.exp ((1-c)*f a+c*g a) ≤
      Real.exp x*((1-c)*(Real.exp (f a)/Real.exp A)+c*(Real.exp (g a)/Real.exp B)) := by
    rw [← Real.exp_sub,← Real.exp_sub,show (1-c)*f a+c*g a =
      x+((1-c)*(f a-A)+c*(g a-B)) by unfold x;ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hp hc (by ring)) (Real.exp_pos _).le
  apply (p.mono hx).trans
  simp only [p.smul,p.add,div_eq_mul_inv,p.mul]
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  rw [← div_eq_mul_inv,← div_eq_mul_inv]
  nlinarith only [mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos _)).mpr hf) hp,
    mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos _)).mpr hg) hc]

end Law

end

section

namespace Law

variable {Ω ι κ : Type} [Fintype Ω] (p : Law Ω)

theorem rare_pay (E : Ω → Prop) (f : Ω → ℝ) {c A B : ℝ} (hc : 0 ≤ c) (hd : c ≤ 1)
    (he : p.prob E ≤ Real.exp A)
    (hf : p.restrict E (fun a => Real.exp (f a)) ≤ Real.exp B) :
    p.restrict E (fun a => Real.exp (c*f a)) ≤ Real.exp ((1-c)*A+c*B) := by
  let x := (1-c)*A+c*B
  have hp := sub_nonneg.mpr hd
  have hx (a : Ω) : (if E a then Real.exp (c*f a) else 0) ≤
      Real.exp x*((1-c)*((if E a then 1 else 0)/Real.exp A)+
        c*((if E a then Real.exp (f a) else 0)/Real.exp B)) := by
    by_cases ha : E a
    · simp only [ha,ite_true]
      rw [show 1/Real.exp A = Real.exp (0-A) by simp [Real.exp_neg],← Real.exp_sub,
        show c*f a = x+((1-c)*(0-A)+c*(f a-B)) by unfold x;ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_left
        (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hp hc (by ring)) (Real.exp_pos _).le
    simp [ha]
  apply (p.mono hx).trans
  simp only [p.smul,p.add,div_eq_mul_inv,p.mul]
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  rw [← div_eq_mul_inv,← div_eq_mul_inv]
  unfold prob at he
  unfold restrict at hf
  nlinarith only [mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos _)).mpr he) hp,
    mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos _)).mpr hf) hc]

theorem restrict_le (E : Ω → Prop) (f : Ω → ℝ) (h : ∀ a, 0 ≤ f a) :
    p.restrict E f ≤ p.avg f :=
  p.mono fun a => by split <;> first | exact le_rfl | exact h a

theorem powers (I : Finset ι) (f : ι → Ω → ℝ) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ r i) (h : ∀ J ⊆ I, p.avg (fun a => ∏ i ∈ J, f i a) ≤ ∏ i ∈ J, r i) :
    p.avg (fun a => ∏ i ∈ I, (1+f i a)) ≤ Real.exp (∑ i ∈ I, r i) := by
  simp_rw [prod_one_add]
  rw [p.sum I.powerset (fun J a => ∏ i ∈ J, f i a)]
  apply (sum_le_sum fun J hJ => h J (mem_powerset.mp hJ)).trans
  rw [← prod_one_add,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i hi => add_nonneg zero_le_one (hr i hi))
  intro i _
  linarith only [Real.add_one_le_exp (r i)]

end Law

end

end BH

end

/-!
## Joint excursion and exposure costs of two periodic paths
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω : Type} [Fintype Ω]

structure Pair (b : ℕ) (Ω : Type) [Fintype Ω] where
  μ : Law Ω
  t : ℕ
  alarm : Ω → Bool → Field b
  capped : ∀ a s, Capped (alarm a s) t
  color : ZMod b → Bool
  paint : Paint color
  rare : ∀ S : Finset (Point b), (S : Set (Point b)).Pairwise Apart →
    μ.prob (fun a => ∀ x ∈ S, alarm a x.1 x.2) ≤ Real.exp (-260*S.card)

namespace Pair

variable (A : Pair b Ω)

def top (a : Ω) (s : Bool) (i : ZMod b) := level (A.alarm a s) A.t i

def high (a : Ω) (i : ZMod b) := max (A.top a false i) (A.top a true i)

theorem top_le (a : Ω) (s : Bool) (i : ZMod b) : A.top a s i ≤ A.high a i := by
  cases s
  · exact le_max_left _ _
  exact le_max_right _ _

theorem high_top (a : Ω) (i : ZMod b) : ∃ s, A.high a i = A.top a s i := by
  unfold high
  rcases le_total (A.top a false i) (A.top a true i) with h|h
  · exact ⟨true,max_eq_right h⟩
  exact ⟨false,max_eq_left h⟩

def traceAt (a : Ω) (x : Node b) :=
  A.high a x.1 ≤ x.2 ∧ ∃ y ∈ Selections x, ∀ p ∈ sample y, A.alarm a p.1 p.2

theorem bounded [NeZero b] (a : Ω) (x : Node b) (h : A.traceAt a x) :
    x.2 ≤ b*A.t := by
  obtain ⟨s,hs,hd⟩ := h.2
  have he := (mem_filter.mp (mem_product.mp hs).2).2.1
  have hu : s.2 ⊆ (univ : Finset (ZMod b)) ×ˢ range A.t := by
    intro p hp
    have hh := hd (s.1,p) (mem_image_of_mem _ hp)
    exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (A.capped _ _ _ _ hh)⟩
  simpa [he] using card_le_card hu

theorem where_high (a : Ω) (i : ZMod b) (h : 0 < A.high a i) :
    ∃ u, A.traceAt a (i,u) := by
  obtain ⟨s,hs⟩ := A.high_top a i
  rw [hs] at h
  obtain ⟨u,hu,S,hS,hp⟩ := support i A.t (A.alarm a s) h
  refine ⟨u,hs.le.trans hu,(s,S),mem_product.mpr ⟨mem_univ _,hS⟩,?_⟩
  intro p hh
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
  exact hp _ hx

end Pair

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω : Type} [Fintype Ω]

namespace Pair

variable (A : Pair b Ω)

theorem choice_weight {U : Finset (Node b)} (hu : ∀ x ∈ U, 0 < x.2) :
    (∏ x ∈ U, ((Selections x).card:ℝ)) ≤ Real.exp (5*weight U) := by
  have he : (64:ℝ) ≤ Real.exp 5 := by
    have hn := pow_le_pow_left₀ (show (0:ℝ) ≤ 27/10 by norm_num)
      (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 5
    rw [← Real.exp_nat_mul] at hn
    norm_num at hn
    linarith only [hn]
  rw [weight,Nat.cast_sum,mul_sum,Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro x hx
  have hc : (Selections x).card ≤ 64^x.2 := by
    rw [Selections,card_product,card_univ,Fintype.card_bool,show 64=2*32 by decide,mul_pow]
    exact Nat.mul_le_mul (by have := hu x hx; have := Nat.lt_two_pow_self (n := x.2);omega)
      (poss_size _ _)
  rw [mul_comm,Real.exp_nat_mul]
  exact (show ((Selections x).card:ℝ) ≤ 64^x.2 by exact_mod_cast hc).trans
    (pow_le_pow_left₀ (by norm_num) he _)

theorem trace_prob {U : Finset (Node b)} (hd : Packed U) (hu : ∀ x ∈ U, 0 < x.2) :
    A.μ.prob (fun a => ∀ x ∈ U, A.traceAt a x) ≤
      Real.exp (-38*weight U-86*U.card) := by
  let C := -(260/6:ℝ)*(weight U+2*(U.card:ℝ))
  let G (_ : Node b) (y : Bool × Finset (Node b)) (a : Ω) :=
    ∀ p ∈ sample y, A.alarm a p.1 p.2
  refine (A.μ.choose_bound U Selections G (Real.exp C)
    (fun a h x hx => (h x hx).2) ?_).trans ?_
  · intro y hy
    obtain ⟨S,hs,hp,hc⟩ := choose_set hd hu A.paint hy
    refine le_trans (A.μ.prob_le ?_) ((A.rare S hp).trans (Real.exp_le_exp.mpr ?_))
    · intro a ha p h
      obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp (hs h)
      exact ha x hx p hx'
    · have : (weight U:ℝ)+2*U.card ≤ 6*S.card := by exact_mod_cast hc
      unfold C
      linarith only [this]
  · apply (mul_le_mul_of_nonneg_right (choice_weight hu) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold C
    linarith only [Nat.cast_nonneg (α := ℝ) (weight U),Nat.cast_nonneg (α := ℝ) U.card]

end Pair

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

def digit (H : ZMod b → ℕ) (i : ZMod b) := H (i+1)+1-H i

theorem digit_lt {H : ZMod b → ℕ} (hh : Lipschitz H) (i : ZMod b) :
    digit H i < 3 := by
  have := hh i
  unfold digit
  omega

theorem recover {H K : ZMod b → ℕ} (hh : Lipschitz H) (hk : Lipschitz K)
    {r : ℕ} (he : H i = K i) (hd : ∀ j, Near r i j → digit H j = digit K j)
    (hn : Near r i j) : H j = K j := by
  have hx (x : ZMod b) (h : Near r i x) : H x = K x ↔ H (x+1) = K (x+1) := by
    have := hd x h
    have h₁ := hh x
    have h₂ := hk x
    unfold digit at this
    omega
  obtain ⟨a,ha,rfl⟩ := hn
  have hm : a.natAbs ≤ r := by exact_mod_cast (Int.natCast_natAbs a).le.trans ha
  have hp (n : ℕ) (hr : n ≤ r) :
      H (i+n) = K (i+n) ∧ H (i-(n:ZMod b)) = K (i-n) := by
    induction n with
    | zero => simp [he]
    | succ n ih =>
      have hs := ih (by omega)
      constructor
      · rw [Nat.cast_succ,← add_assoc]
        refine (hx _ ⟨n,?_,?_⟩).mp hs.1
        · rw [abs_of_nonneg (by positivity)]; omega
        simp
      rw [Nat.cast_succ]
      refine (hx _ ⟨-((n:ℤ)+1),?_,?_⟩).mpr ?_
      · rw [abs_le];omega
      · simp [sub_eq_add_neg]
      rw [← sub_sub,sub_add_cancel]
      exact hs.2
  rcases Int.natAbs_eq a with h|h
  · rw [h,Int.cast_natCast]
    exact (hp _ hm).1
  · conv_lhs => rw [h,Int.cast_neg,Int.cast_natCast,← sub_eq_add_neg]
    conv_rhs => rw [h,Int.cast_neg,Int.cast_natCast,← sub_eq_add_neg]
    exact (hp _ hm).2

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω : Type} [Fintype Ω]

namespace Pair

variable (A : Pair b Ω)

abbrev Code (U : Finset (Node b)) := (∀ x, x ∈ U → Bool → ℕ) ×
  (∀ j, j ∈ surround U → Bool → ℕ)

def marks (U : Finset (Node b)) : Finset (Code U) :=
  U.pi (fun x => Fintype.piFinset fun _ : Bool => range (x.2+1)) ×ˢ
    (surround U).pi (fun _ => Fintype.piFinset fun _ : Bool => range 3)

def sign (U : Finset (Node b)) (a : Ω) : Code U :=
  (fun x _ s => A.top a s x.1, fun j _ s => digit (A.top a s) j)

variable {U : Finset (Node b)}

theorem sign_mem {a : Ω} (h : ∀ x ∈ U, A.traceAt a x) : A.sign U a ∈ marks U := by
  apply mem_product.mpr
  constructor <;> refine mem_pi.mpr fun x hx => Fintype.mem_piFinset.mpr fun s => mem_range.mpr ?_
  · exact Nat.lt_succ_of_le ((A.top_le a s x.1).trans (h x hx).1)
  exact digit_lt (ramp (A.capped a s)) x

theorem sign_eq {a a' : Ω} (h : A.sign U a = A.sign U a') (hj : j ∈ surround U) (s : Bool) :
    A.top a s j = A.top a' s j := by
  obtain ⟨x,hx,hj⟩ := mem_biUnion.mp hj
  refine recover (ramp (A.capped a s)) (ramp (A.capped a' s))
    (congrArg (fun c : Code U => c.1 x hx s) h) ?_ (in_hood.mp hj)
  intro i hi
  have hm : i ∈ surround U := mem_biUnion.mpr ⟨x,hx,in_hood.mpr hi⟩
  exact congrArg (fun c : Code U => c.2 i hm s) h

theorem marks_size (hu : ∀ x ∈ U, 0 < x.2) :
    ((marks U).card:ℝ) ≤ Real.exp (14*weight U) := by
  have h : (marks U).card ≤ (4*9^5)^weight U := by
    simp only [marks,card_product,card_pi,Fintype.card_piFinset,card_range,prod_const,
      card_univ,Fintype.card_bool]
    rw [mul_pow,← pow_mul (9:ℕ)]
    apply Nat.mul_le_mul
    · rw [weight,← prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod
      intro x _
      rw [show 4 = 2^2 by decide,← pow_mul,mul_comm 2,pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := x.2)) _
    exact Nat.pow_le_pow_right (by decide) (surround_size hu)
  have hn := pow_le_pow_left₀ (show (0:ℝ) ≤ 27/10 by norm_num)
    (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 14
  rw [← Real.exp_nat_mul] at hn
  norm_num at hn
  rw [mul_comm,Real.exp_nat_mul]
  exact (show ((marks U).card:ℝ) ≤ (4*9^5)^weight U by exact_mod_cast h).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith only [hn]) _)

end Pair

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω : Type} [Fintype Ω]

namespace Pair

variable (A : Pair b Ω)

def noted (U : Finset (Node b)) (a : Ω) := ∀ x ∈ U, A.traceAt a x

theorem note_bound {U : Finset (Node b)} (hu : ∀ x ∈ U, 0 < x.2)
    (T : Ω → Ω → ℝ) {ε : ℝ}
    (hc : ∀ a a', (∀ j ∈ surround U, ∀ s, A.top a s j = A.top a' s j) → T a a = T a' a)
    (ht : ∀ a', A.μ.avg (fun a => Real.exp (T a' a)) ≤ Real.exp ε) :
    A.μ.restrict (A.noted U) (fun a => Real.exp (T a a)) ≤ Real.exp (14*weight U+ε) := by
  have hn : Nonempty Ω := (A.μ.witness.imp fun _ _ => trivial).nonempty
  let y (m : Code U) := if h : ∃ a, A.sign U a = m then h.choose else Classical.arbitrary Ω
  have he : A.μ.restrict (A.noted U) (fun a => Real.exp (T a a)) ≤
      A.μ.avg (fun a => ∑ m ∈ marks U, Real.exp (T (y m) a)) := by
    apply A.μ.mono
    intro a
    split
    next h =>
      have h' : A.sign U (y (A.sign U a)) = A.sign U a := by
        unfold y
        rw [dite_eq_left (show ∃ a', A.sign U a' = A.sign U a from ⟨a,rfl⟩)]
        exact (show ∃ a', A.sign U a' = A.sign U a from ⟨a,rfl⟩).choose_spec
      dsimp only
      rw [hc a _ (fun _ hj => A.sign_eq h'.symm hj)]
      exact single_le_sum (f := fun m => Real.exp (T (y m) a)) (fun _ _ => (Real.exp_pos _).le) (A.sign_mem h)
    exact sum_nonneg fun _ _ => (Real.exp_pos _).le
  rw [A.μ.sum _ (fun m a => Real.exp (T (y m) a))] at he
  apply (he.trans (sum_le_sum fun m _ => ht (y m))).trans
  rw [sum_const,nsmul_eq_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (marks_size hu) (Real.exp_pos _).le

end Pair

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω : Type} [Fintype Ω]

namespace Pair

variable (A : Pair b Ω)

def fee (x : Node b) := Real.exp (-60-5*x.2)

theorem notes_pay {U : Finset (Node b)} (hu : ∀ x ∈ U, 0 < x.2) (hd : Packed U)
    (T : Ω → Ω → ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (hc : ∀ a a', (∀ j ∈ surround U, ∀ s, A.top a s j = A.top a' s j) → T a a = T a' a)
    (ht : ∀ a', A.μ.avg (fun a => Real.exp (T a' a)) ≤
      Real.exp (ε+(weight U:ℝ)/10)) :
    A.μ.restrict (A.noted U) (fun a =>
      Real.exp (34/10*(surround U).card+3/10*T a a)) ≤
      Real.exp ε * ∏ x ∈ U, fee x := by
  have hx := A.μ.rare_pay (A.noted U) (fun a => T a a)
    (by norm_num : (0:ℝ) ≤ 3/10) (by norm_num)
    (A.trace_prob hd hu) (A.note_bound hu T hc ht)
  simp only [Law.restrict,Real.exp_add (34/10*(surround U).card),← mul_ite_zero,
    A.μ.smul] at hx ⊢
  apply (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans
  simp only [fee,← Real.exp_sum,← Real.exp_add,Real.exp_le_exp,sum_sub_distrib,sum_const,
    nsmul_eq_mul,← mul_sum,← Nat.cast_sum,show ∑ x ∈ U, x.2 = weight U from rfl]
  have hs : ((surround U).card:ℝ) ≤ 5*weight U := by exact_mod_cast surround_size hu
  linarith only [hs,he,Nat.cast_nonneg (α := ℝ) (weight U),Nat.cast_nonneg (α := ℝ) U.card]

end Pair

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω : Type} [Fintype Ω]

namespace Pair

variable (A : Pair b Ω)

theorem totals (V : Finset (Node b)) :
    (∑ U ∈ V.powerset, ∏ x ∈ U, fee x) ≤ Real.exp (∑ x ∈ V, fee x) := by
  rw [← prod_one_add,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one (Real.exp_pos _).le)
    fun x _ => by linarith only [Real.add_one_le_exp (fee x)]

theorem totals_hit (V : Finset (Node b)) (y : Node b) :
    (∑ U ∈ V.powerset with y ∈ U, ∏ x ∈ U, fee x) ≤ fee y * Real.exp (∑ x ∈ V, fee x) := by
  by_cases hy : y ∈ V
  · let W := V.erase y
    have ht : V = insert y W := (insert_erase hy).symm
    have he : (∑ U ∈ V.powerset with y ∈ U, ∏ x ∈ U, fee x) =
        fee y * ∑ U ∈ W.powerset, ∏ x ∈ U, fee x := by
      rw [ht,sum_filter,sum_powerset_insert (show y ∉ W by simp [W])]
      have hh {U} (hu : U ∈ W.powerset) : y ∉ U :=
        fun h => notMem_erase _ _ ((mem_powerset.mp hu) h)
      rw [sum_eq_zero (fun _ hu => ite_eq_right (hh hu)),zero_add,mul_sum]
      exact sum_congr rfl fun U hu => by rw [ite_eq_left (mem_insert_self _ _),prod_insert (hh hu)]
    rw [he]
    exact mul_le_mul_of_nonneg_left ((totals W).trans (Real.exp_le_exp.mpr
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => (Real.exp_pos _).le))))
      (Real.exp_pos _).le
  rw [sum_eq_zero (by
    intro U hu
    obtain ⟨h,h'⟩ := mem_filter.mp hu
    exact False.elim (hy (mem_powerset.mp h h')))]
  exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

theorem totals_some (V M : Finset (Node b)) (B : Finset (Finset (Node b)))
    (h : ∀ U ∈ B, U ⊆ V ∧ ∃ x ∈ M, x ∈ U) :
    (∑ U ∈ B, ∏ x ∈ U, fee x) ≤ (∑ x ∈ M, fee x) * Real.exp (∑ x ∈ V, fee x) := by
  let K (U : Finset (Node b)) := ∏ x ∈ U, fee x
  have hk (U) : 0 ≤ K U := prod_nonneg fun _ _ => (Real.exp_pos _).le
  rw [sum_mul]
  apply le_trans _ (sum_le_sum (fun y _ => totals_hit V y))
  simp only [sum_filter]
  rw [sum_comm]
  have hs : B ⊆ V.powerset := fun U hu => mem_powerset.mpr (h U hu).1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun U _ _ =>
    sum_nonneg fun y _ => by split <;> first | exact le_rfl | exact hk U))
  apply sum_le_sum
  intro U hu
  obtain ⟨x,hx,h'⟩ := (h U hu).2
  have he := single_le_sum (s := M) (f := fun y => if y ∈ U then K U else 0)
    (fun _ _ => by split <;> first | exact hk U | exact le_rfl) hx
  rwa [ite_eq_left h'] at he

end Pair

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω : Type} [Fintype Ω]

namespace Pair

variable (A : Pair b Ω)

def Covers (a : Ω) (W : ZMod b → Prop) (U : Finset (Node b)) :=
  ∀ i, W i → ∃ x ∈ U, A.high a i ≤ x.2 ∧ Near (2*x.2-1) x.1 i

theorem covers_halo {a : Ω} {W : ZMod b → Prop} {U : Finset (Node b)}
    (hc : A.Covers a W U) (hw : W i) (hp : 0 < A.high a i)
    (hn : Near 1 i j) : j ∈ surround U := by
  obtain ⟨x,hx,he,ht⟩ := hc i hw
  exact mem_biUnion.mpr ⟨x,hx,in_hood.mpr ((ht.step hn).enlarge (by omega))⟩

theorem covering [NeZero b] {V : Finset (Node b)} (a : Ω) (W : ZMod b → Prop)
    (hw : ∀ i, W i → 0 < A.high a i ∧
      ∀ u, A.high a i ≤ u → u ≤ b*A.t → (i,u) ∈ V) :
    ∃ U ⊆ V, Packed U ∧ A.noted U a ∧ A.Covers a W U := by
  let S := V.filter (fun x => W x.1 ∧ A.traceAt a x)
  obtain ⟨U,hu,hp,hc⟩ := select S
  refine ⟨U,hu.trans (filter_subset _ _),hp,fun x hx => (mem_filter.mp (hu hx)).2.2,?_⟩
  intro i hi
  obtain ⟨u,h⟩ := A.where_high a i (hw i hi).1
  have hs := (hw i hi).2 u h.1 (A.bounded _ _ h)
  obtain ⟨x,hx,h',hn⟩ := hc (i,u) (mem_filter.mpr ⟨hs,hi,h⟩)
  exact ⟨x,hx,h.1.trans h',hn⟩

structure Payment (V : Finset (Node b)) (E : Ω → Prop) (W : Ω → ZMod b → Prop)
    (T : Finset (Node b) → Ω → Ω → ℝ) (f : Ω → ℝ) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  extent : ∀ x ∈ V, 0 < x.2
  relevance : ∀ a, E a → ∀ i, W a i → 0 < A.high a i ∧
    ∀ u, A.high a i ≤ u → u ≤ b*A.t → (i,u) ∈ V
  same : ∀ U ⊆ V, ∀ a a', (∀ j ∈ surround U, ∀ s, A.top a s j = A.top a' s j) →
    T U a a = T U a' a
  fixed : ∀ U ⊆ V, ∀ a', A.μ.avg (fun a => Real.exp (T U a' a)) ≤
    Real.exp (ε+(weight U:ℝ)/10)
  bound : ∀ a, E a → ∀ U ⊆ V, A.Covers a (W a) U →
    f a ≤ 34/10*(surround U).card + 3/10*T U a a

end Pair

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω : Type} [Fintype Ω]

namespace Pair

variable (A : Pair b Ω)

variable [NeZero b] {A} {V : Finset (Node b)} {E : Ω → Prop} {W : Ω → ZMod b → Prop}
  {T : Finset (Node b) → Ω → Ω → ℝ} {f : Ω → ℝ} {ε : ℝ}

theorem Payment.packs (h : A.Payment V E W T f ε)
    (P : Finset (Node b) → Prop)
    (hP : ∀ a, E a → ∀ U ⊆ V, A.Covers a (W a) U → P U) :
    A.μ.restrict E (fun a => Real.exp (f a)) ≤
      Real.exp ε * ∑ U ∈ V.powerset with Packed U ∧ P U, ∏ x ∈ U, fee x := by
  let S := V.powerset.filter (fun U => Packed U ∧ P U)
  let X (U : Finset (Node b)) (a : Ω) :=
    if A.noted U a then Real.exp (34/10*(surround U).card+3/10*T U a a) else 0
  have hx (U) (a) : 0 ≤ X U a := by unfold X;split <;> positivity
  have hh : A.μ.restrict E (fun a => Real.exp (f a)) ≤ A.μ.avg (fun a => ∑ U ∈ S, X U a) := by
    apply A.μ.mono
    intro a
    split
    next ha =>
      obtain ⟨U,hu,hp,hn,hc⟩ := A.covering a (W a) (h.relevance a ha)
      have hm : U ∈ S := mem_filter.mpr ⟨mem_powerset.mpr hu,hp,hP a ha U hu hc⟩
      apply le_trans _ (single_le_sum (f := fun J => X J a) (fun J _ => hx J a) hm)
      unfold X
      rw [ite_eq_left hn]
      exact Real.exp_le_exp.mpr (h.bound a ha U hu hc)
    exact sum_nonneg fun U _ => hx U a
  rw [A.μ.sum S X] at hh
  rw [mul_sum]
  apply hh.trans
  apply sum_le_sum
  intro U hU
  obtain ⟨h',hd,_⟩ := mem_filter.mp hU
  have hs := mem_powerset.mp h'
  exact A.notes_pay (fun x hx => h.extent x (hs hx)) hd (T U) h.nonneg (h.same U hs)
    (h.fixed U hs)

omit [NeZero b] in
theorem packs_sub (P : Finset (Node b) → Prop) :
    (V.powerset.filter fun U => Packed U ∧ P U) ⊆ V.powerset := filter_subset _ _

theorem Payment.pay (h : A.Payment V E W T f ε) :
    A.μ.restrict E (fun a => Real.exp (f a)) ≤ Real.exp (ε+∑ x ∈ V, fee x) := by
  rw [Real.exp_add]
  refine (h.packs (fun _ => True) (fun _ _ _ _ _ => trivial)).trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ (totals V)) (Real.exp_pos _).le)
  exact sum_le_sum_of_subset_of_nonneg (packs_sub (fun _ => True))
    fun U _ _ => prod_nonneg fun _ _ => (Real.exp_pos _).le

omit [NeZero b] in
theorem packs_filter {P : Finset (Node b) → Prop} {U : Finset (Node b)}
    (h : U ∈ V.powerset.filter fun U => Packed U ∧ P U) : U ⊆ V ∧ P U :=
  ⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2.2⟩

theorem Payment.at_anchor (h : A.Payment V E W T f ε) (M : Finset (Node b))
    (hm : ∀ a, E a → ∀ U ⊆ V, A.Covers a (W a) U → ∃ x ∈ M, x ∈ U) :
    A.μ.restrict E (fun a => Real.exp (f a)) ≤
      (∑ x ∈ M, fee x)*Real.exp (ε+∑ x ∈ V, fee x) := by
  apply (h.packs _ hm).trans
  rw [Real.exp_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply totals_some
  intro U hU
  exact packs_filter (P := fun U => ∃ x ∈ M, x ∈ U) hU

end Pair

end Roof

end

end BH

end

/-!
## Simultaneous avoidance and exponential tolls on longitudinal blocks
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {ι κ : Type}

theorem sum_union_set {S T : Finset ι} {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) :
    ∑ i ∈ S ∪ T, f i ≤ ∑ i ∈ S, f i + ∑ i ∈ T, f i :=
  (le_add_of_nonneg_right (sum_nonneg (s := S ∩ T) fun i _ => h i)).trans_eq
    sum_union_inter

theorem collect {I : Finset ι} {S : Finset κ} {T : ι → Finset κ} {f : κ → ℝ}
    (h : ∀ i, 0 ≤ f i) (hs : ∀ k ∈ S, ∃ i ∈ I, k ∈ T i) :
    ∑ k ∈ S, f k ≤ ∑ i ∈ I, ∑ k ∈ T i, f k := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (show S ⊆ I.biUnion T from fun k hk => mem_biUnion.mpr (hs k hk))
    (fun k _ _ => h k))
  clear hs
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (sum_union_set h).trans (add_le_add le_rfl ih)

theorem collect_image {I : Finset ι} {S : Finset κ} {x : ι → κ} {f : κ → ℝ}
    (h : ∀ i, 0 ≤ f i) (hs : ∀ k ∈ S, ∃ i ∈ I, k = x i) :
    ∑ k ∈ S, f k ≤ ∑ i ∈ I, f (x i) := by
  simpa only [sum_singleton] using collect (S := S) (I := I) (T := fun i => {x i}) h
    (fun k hk => (hs k hk).imp fun _ ha => ⟨ha.1,mem_singleton.mpr ha.2⟩)

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω ι : Type} [Fintype Ω] [Nonempty ι]

structure Climate (Ω ι : Type) [Fintype Ω] where
  p : Law Ω
  far : ι → ι → Prop
  apart : ∀ j, ¬far j j
  bad : ι → Ω → Prop
  tax : Bool → ι → Ω → ℝ
  nn : ∀ s j a, 0 ≤ tax s j a
  sparse : ∀ I : Finset ι, (I : Set ι).Pairwise far →
    p.prob (fun a => ∀ j ∈ I, bad j a) ≤ Real.exp (-290*I.card)
  quiet : ∀ I : Finset ι, (I : Set ι).Pairwise far → ∀ s,
    p.avg (fun a => ∏ j ∈ I, tax s j a) ≤ Real.exp (-3700*I.card)

structure Lanes (b : ℕ) (ι : Type) (far : ι → ι → Prop) where
  t : ℕ
  scope : Point b → Finset ι
  color : ZMod b → Bool
  paint : Paint color
  size : ∀ x, (scope x).card ≤ 10^11
  full : ∀ x j, j ∈ scope x → x.2.2 < t
  clear : ∀ x y, Apart x y → ∀ j ∈ scope x, ∀ k ∈ scope y, far j k

namespace Climate

variable (C : Climate Ω ι) (M : Lanes b ι C.far)

omit [Nonempty ι] in
theorem select_clear {κ : Type} {S : Finset κ} {y : κ → ι}
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → C.far (y i) (y j)) :
    Set.InjOn y S ∧ ((S.image y) : Set ι).Pairwise C.far := by
  constructor
  · intro i hi j hj he
    by_contra hn
    exact C.apart _ (he ▸ h i hi j hj hn : C.far (y j) (y j))
  intro i hi j hj he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
  exact h x hx z hz fun e => he (congrArg _ e)

def alert (a : Ω) (s : Bool) (x : Node b) : Prop := ∃ j ∈ M.scope (s,x), C.bad j a

theorem weather (S : Finset (Point b)) (hs : (S : Set (Point b)).Pairwise Apart) :
    C.p.prob (fun a => ∀ x ∈ S, C.alert M a x.1 x.2) ≤ Real.exp (-260*S.card) := by
  apply le_trans (C.p.choose_bound S M.scope (fun _ => C.bad) (Real.exp (-290*S.card))
    (fun _ ha _ hx => ha _ hx) ?_)
  · have hu : (10:ℝ)^11 ≤ Real.exp 30 := by
      have hv := pow_le_pow_left₀ (show (0:ℝ) ≤ 27/10 by norm_num)
        (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 30
      rw [← Real.exp_nat_mul] at hv
      norm_num at hv
      linarith only [hv]
    have hc := prod_le_prod₀ (s := S) (fun x _ => Nat.cast_nonneg (α := ℝ) (M.scope x).card)
      (fun x _ => (show ((M.scope x).card:ℝ) ≤ 10^11 by exact_mod_cast M.size x).trans hu)
    apply (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans
    rw [prod_const,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    linarith
  intro y hy
  obtain ⟨hin,hp⟩ := C.select_clear (S := S) (y := y)
    (fun x hx z hz he => M.clear x z (hs hx hz he) _ (hy x hx) _ (hy z hz))
  have ht := C.sparse _ hp
  rw [card_image_of_injOn hin] at ht
  apply le_trans _ ht
  apply C.p.prob_le
  intro a ha j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact ha _ hx

def pair : Pair b Ω where
  μ := C.p
  t := M.t
  alarm := C.alert M
  capped _ _ _ _ := fun ⟨j,hj,_⟩ => M.full _ j hj
  color := M.color
  paint := M.paint
  rare := C.weather M

end Climate

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω ι : Type} [Fintype Ω] [Nonempty ι]

namespace Climate

variable (C : Climate Ω ι) (M : Lanes b ι C.far)

def toll (k : ι) (a : Ω) :=
  Real.log (1+C.tax false k a)/480000 + Real.log (1+C.tax true k a)/480000

def levy (k : ι) (a : Ω) := Real.log (1+C.tax false k a+C.tax true k a)

omit [Nonempty ι] in
theorem toll_le (k : ι) (a : Ω) : 0 ≤ C.toll k a ∧ C.toll k a ≤ 2*C.levy k a/480000 := by
  have hh := C.nn false k a
  have ht := C.nn true k a
  constructor
  · exact add_nonneg
      (div_nonneg (Real.log_nonneg (by linarith)) (by norm_num))
      (div_nonneg (Real.log_nonneg (by linarith)) (by norm_num))
  have h₁ := Real.log_le_log (show 0 < 1 + C.tax false k a by linarith)
    (show 1+C.tax false k a ≤ 1+C.tax false k a+C.tax true k a by linarith)
  have h₂ := Real.log_le_log (show 0 < 1 + C.tax true k a by linarith)
    (show 1+C.tax true k a ≤ 1+C.tax false k a+C.tax true k a by linarith)
  unfold toll levy
  linarith

theorem vanishing : Real.exp (-3700) ≤ (1/10^50:ℝ) := by
  rw [Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have ht := pow_le_pow_left₀ (show (0:ℝ) ≤ 27/10 by norm_num)
    (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 125
  rw [← Real.exp_nat_mul] at ht
  apply le_trans _ (Real.exp_le_exp.mpr (show (125:ℝ)*1 ≤ 3700 by norm_num))
  exact le_trans (by norm_num) ht

omit [Nonempty ι] in
theorem levy_bound (k : ι) :
    C.p.avg (fun a => Real.exp (C.levy k a)) ≤ Real.exp (1/10^36) := by
  have hh (s : Bool) := C.quiet {k} (by simp) s
  simp only [card_singleton,Nat.cast_one,mul_one,prod_singleton] at hh
  have he (a : Ω) : Real.exp (C.levy k a) = 1+C.tax false k a+C.tax true k a :=
    Real.exp_log (by linarith only [C.nn false k a,C.nn true k a])
  simp_rw [he,C.p.add,C.p.const]
  linarith only [hh false,hh true,vanishing,Real.add_one_le_exp (1/10^36)]

abbrev Plan (b : ℕ) := Bool → ZMod b → ℕ

def pools (H : Plan b) (i : ZMod b) :=
  M.scope (false,i,H false i) ∪ M.scope (true,i,H true i)

def burden (H : Plan b) (s : Bool) (i : ZMod b) (a : Ω) :=
  ∑ k ∈ C.pools M H i, C.tax s k a

def shade (H : Plan b) (s : Bool) (i : ZMod b) (a : Ω) :=
  Real.log (1+C.burden M H s i a)

omit [Nonempty ι] in
theorem shade_nn (H : Plan b) (s : Bool) (i : ZMod b) (a : Ω) :
    0 ≤ C.shade M H s i a := Real.log_nonneg (le_add_of_nonneg_right
      (sum_nonneg fun k _ => C.nn s k a))

omit [Nonempty ι] in
theorem shade_le (H : Plan b) (a : Ω) {k : ι} (hk : k ∈ C.pools M H i) :
    C.toll k a ≤ (C.shade M H false i a+C.shade M H true i a)/480000 := by
  have ht (s : Bool) : Real.log (1+C.tax s k a) ≤ C.shade M H s i a :=
    Real.log_le_log (by linarith only [C.nn s k a]) (add_le_add le_rfl
      (single_le_sum (f := fun j => C.tax s j a) (fun _ _ => C.nn _ _ _) hk))
  rw [toll,← add_div]
  exact div_le_div_of_nonneg_right (add_le_add (ht false) (ht true)) (by norm_num)

end Climate

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω ι : Type} [Fintype Ω] [Nonempty ι]

namespace Climate

variable (C : Climate Ω ι) (M : Lanes b ι C.far)

omit [Nonempty ι] in
theorem pools_far {H : Plan b} {x y : ZMod b} (hne : x ≠ y)
    (hc : M.color x = M.color y) (u v : ι)
    (hu : u ∈ C.pools M H x) (hv : v ∈ C.pools M H y) : C.far u v := by
  have h : ¬Near 1 x y := fun e => hne (M.paint.coincide hc e)
  rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv <;>
    exact M.clear _ _ (Or.inl h) u hu v hv

theorem burden_bound (H : Plan b) (s : Bool) (S : Finset (ZMod b))
    (hs : ∀ i ∈ S, ∀ j ∈ S, M.color i = M.color j) :
    C.p.avg (fun a => ∏ i ∈ S, C.burden M H s i a) ≤ ∏ _i ∈ S, (1/10^36:ℝ) := by
  apply le_trans (C.p.choose_product S (C.pools M H) (fun _ => C.tax s)
    (c := Real.exp (-3700*S.card)) ?_)
  · rw [mul_comm (-3700:ℝ),Real.exp_nat_mul,← prod_const,← prod_mul_distrib]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro x _
    have hc : ((C.pools M H x).card:ℝ) ≤ 10^12 := by
      exact_mod_cast (card_union_le _ _).trans ((Nat.add_le_add (M.size _) (M.size _)).trans
        (by norm_num : 10^11+10^11 ≤ 10^12))
    refine (mul_le_mul hc vanishing (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  intro y hy
  obtain ⟨hin,hp⟩ := C.select_clear (S := S) (y := y) (fun i hi j hj hn =>
    C.pools_far M hn (hs i hi j hj) _ _ (hy i hi) (hy j hj))
  have ht := C.quiet _ hp s
  simp only [prod_image hin,card_image_of_injOn hin] at ht
  exact ht

def portion (H : Plan b) (I : Finset (ZMod b)) (q : Bool × Bool) (a : Ω) :=
  ∑ i ∈ I with M.color i = q.1, C.shade M H q.2 i a

theorem portion_bound (H : Plan b) (I : Finset (ZMod b)) (q : Bool × Bool) :
    C.p.avg (fun a => Real.exp (C.portion M H I q a)) ≤ Real.exp ((I.card:ℝ)/10^36) := by
  let J := I.filter (fun i => M.color i = q.1)
  have he (a : Ω) : Real.exp (C.portion M H I q a) =
      ∏ i ∈ J, (1+C.burden M H q.2 i a) := by
    rw [portion,Real.exp_sum]
    exact prod_congr rfl fun i _ => Real.exp_log
      (add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => C.nn _ _ a))
  simp_rw [he]
  apply (C.p.powers J (C.burden M H q.2) (fun _ => 1/10^36) (by intros;positivity) ?_).trans
  · rw [sum_const,nsmul_eq_mul,Real.exp_le_exp,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)
  exact fun S hs => C.burden_bound M H _ _ fun i hi j hj =>
    (mem_filter.mp (hs hi)).2.trans (mem_filter.mp (hs hj)).2.symm

end Climate

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω ι : Type} [Fintype Ω] [Nonempty ι]

namespace Climate

variable (C : Climate Ω ι) (M : Lanes b ι C.far)

def debit (u : ι) (H : Plan b) (I : Finset (ZMod b)) (a : Ω) :=
  (C.levy u a + ∑ i ∈ I, (C.shade M H false i a + C.shade M H true i a))/5

abbrev Parts := Option (Bool × Bool)

def part (u : ι) (H : Plan b) (I : Finset (ZMod b)) : Parts → Ω → ℝ
  | none => C.levy u
  | some q => C.portion M H I q

omit [Nonempty ι] in
theorem parts_sum (u : ι) (H : Plan b) (I : Finset (ZMod b)) (a : Ω) :
    (∑ q : Parts, C.part M u H I q a) = 5*C.debit M u H I a := by
  simp only [Parts,Fintype.sum_option,part,Fintype.sum_prod_type,Fintype.sum_bool,
    portion,debit,sum_filter,← sum_add_distrib]
  rw [mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  cases M.color i <;> simp <;> ring

omit [Nonempty ι] in
theorem part_jensen (u : ι) (H : Plan b) (I : Finset (ZMod b)) (a : Ω) :
    5*Real.exp (C.debit M u H I a) ≤ ∑ q : Parts, Real.exp (C.part M u H I q a) := by
  let d := C.debit M u H I a
  have h := sum_le_sum (s := univ) fun q => fun _ =>
    Real.add_one_le_exp (C.part M u H I q a - d)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,C.parts_sum,
    Real.exp_sub,← sum_div,show Fintype.card Parts = 5 by decide] at h
  push_cast at h
  exact (le_div_iff₀ (Real.exp_pos _)).mp (by unfold d at h;linarith only [h])

theorem debit_avg (u : ι) (H : Plan b) (I : Finset (ZMod b)) :
    C.p.avg (fun a => Real.exp (C.debit M u H I a)) ≤ Real.exp ((I.card+1)/10^36) := by
  let c := Real.exp ((I.card+1)/10^36)
  have hh (q : Parts) : C.p.avg (fun a => Real.exp (C.part M u H I q a)) ≤ c := by
    cases q with
    | none => exact (C.levy_bound u).trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity)))
    | some q => exact (C.portion_bound M H I q).trans (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)))
  have ht := C.p.mono (C.part_jensen M u H I)
  rw [C.p.smul,C.p.sum univ (fun q a => Real.exp (C.part M u H I q a))] at ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 5 by norm_num)
  apply (ht.trans (sum_le_sum fun q _ => hh q)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,show Fintype.card Parts = 5 by decide]
  norm_num [c]

end Climate

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω ι : Type} [Fintype Ω] [Nonempty ι]

namespace Climate

variable (C : Climate Ω ι) (M : Lanes b ι C.far)

def Across (H : Plan b) (I : Finset (ZMod b)) (S : Finset ι) : Prop :=
  ∃ T : ZMod b → Finset ι, (∀ k ∈ S, ∃ i ∈ I, k ∈ T i) ∧
    ∀ i ∈ I, T i ⊆ C.pools M H i ∧ (T i).card ≤ 2500

variable {C M} {H : Plan b} {I : Finset (ZMod b)} {S T : Finset ι}

omit [Nonempty ι] in
theorem Across.sum (h : C.Across M H I S) (a : Ω) :
    ∑ k ∈ S, C.toll k a ≤
      2500*((∑ i ∈ I, (C.shade M H false i a+C.shade M H true i a))/480000) := by
  obtain ⟨R,hc,hr⟩ := h
  apply (collect (fun k => (C.toll_le k a).1) hc).trans
  rw [sum_div,mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨he,hh⟩ := hr i hi
  apply (sum_le_sum (s := R i) fun k hk => C.shade_le M H a (he hk)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh)
    (div_nonneg (add_nonneg (C.shade_nn M _ _ _ _) (C.shade_nn M _ _ _ _)) (by norm_num))

omit [Nonempty ι] in
theorem Across.pay (h : C.Across M H I S) (k : C.Across M H I T) (u : ι) (a : Ω) :
    572/100*(C.toll u a + ((∑ j ∈ S, C.toll j a) + ∑ j ∈ T, C.toll j a)) ≤
      3/10*C.debit M u H I a := by
  unfold debit
  have hv := C.toll_le u a
  have hs := sum_nonneg (s := I) fun i _ =>
    add_nonneg (C.shade_nn M H false i a) (C.shade_nn M H true i a)
  linarith only [h.sum a,k.sum a,hv.1,hv.2,hs]

variable (C M)

def partialPlan (U : Finset (Node b)) (a : Ω) : Plan b :=
  fun s i => if i ∈ surround U then (C.pair M).top a s i else 0

def schedule (u : ι) (I : Finset (ZMod b)) (U : Finset (Node b)) (a : Ω) :=
  C.debit M u (C.partialPlan M U a) (I ∪ surround U)

def allowance (I : Finset (ZMod b)) : ℝ := ((I.card:ℝ)+1)/10^36

theorem schedule_avg (u : ι) (I : Finset (ZMod b)) (U : Finset (Node b)) (a : Ω)
    (hu : ∀ x ∈ U, 0 < x.2) :
    C.p.avg (fun x => Real.exp (C.schedule M u I U a x)) ≤
      Real.exp (allowance I+(weight U:ℝ)/10) := by
  apply (C.debit_avg M u _ _).trans
  rw [Real.exp_le_exp,allowance]
  have hs : ((I ∪ surround U).card:ℝ) ≤ I.card+5*(weight U:ℝ) := by
    exact_mod_cast (card_union_le I _).trans (Nat.add_le_add_left (surround_size hu) _)
  linarith only [hs,Nat.cast_nonneg (α := ℝ) (weight U)]

end Climate

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω ι : Type} [Fintype Ω] [Nonempty ι]

namespace Climate

variable (C : Climate Ω ι) (M : Lanes b ι C.far)

theorem payment (u : ι) (I : Finset (ZMod b)) (V : Finset (Node b))
    (E : Ω → Prop) (W : Ω → ZMod b → Prop) (f : Ω → ℝ)
    (hv : ∀ x ∈ V, 0 < x.2)
    (hw : ∀ a, E a → ∀ i, W a i → 0 < (C.pair M).high a i ∧
      ∀ u, (C.pair M).high a i ≤ u → u ≤ b*M.t → (i,u) ∈ V)
    (hb : ∀ a, E a → ∀ U ⊆ V, (C.pair M).Covers a (W a) U →
      f a ≤ 34/10*(surround U).card + 3/10*C.schedule M u I U a a) :
    (C.pair M).Payment V E W (C.schedule M u I) f (allowance I) where
  nonneg := by unfold allowance; positivity
  extent := hv
  relevance := hw
  same U _ a a' he := by
    have hh : C.partialPlan M U a = C.partialPlan M U a' := by
      funext s i
      unfold partialPlan
      split
      next h => exact he _ h _
      rfl
    simp only [schedule,hh]
  fixed U hu a := C.schedule_avg M u I U a (fun x hx => hv _ (hu hx))
  bound := hb

theorem usable (a : Ω) (s : Bool) (i : ZMod b) (k : ι)
    (hk : k ∈ M.scope (s,i,(C.pair M).top a s i)) : ¬C.bad k a :=
  fun h => safe ((C.pair M).capped a s) i ⟨k,hk,h⟩

end Climate

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω : Type} [Fintype Ω]

namespace Pair

variable (A : Pair b Ω)

theorem jump (i : ZMod b) {u : ℕ} (hu : 0 < u) :
    A.μ.prob (fun a => A.traceAt a (i,u)) ≤ Real.exp (-38*(u:ℝ)-86) := by
  have h := A.trace_prob (U := {(i,u)}) (by simp [Packed]) (by simpa)
  simpa [weight] using h

theorem high_tail [NeZero b] (i : ZMod b) {t : ℕ} (ht : 0 < t) :
    A.μ.prob (fun a => t ≤ A.high a i) ≤ Real.exp (-37*(t:ℝ)-86) := by
  let d := b*A.t+1
  let G (j : ℕ) (a : Ω) := A.traceAt a (i,t+j)
  have h : A.μ.prob (fun a => t ≤ A.high a i) ≤ ∑ j ∈ range d, A.μ.prob (G j) := by
    apply A.μ.union_bound
    intro a ha
    obtain ⟨u,hu⟩ := A.where_high a i (ht.trans_le ha)
    have hv : u ≤ b*A.t := A.bounded _ _ hu
    have hs : t ≤ u := ha.trans hu.1
    exact ⟨u-t,mem_range.mpr (by unfold d;omega),by unfold G; rwa [Nat.add_sub_of_le hs]⟩
  have hs : ∑ j ∈ range d, Real.exp (-38*(t+j:ℝ)-86) ≤
      Real.exp (-38*(t:ℝ)-86) * 2 := by
    have hx : Real.exp (-38) ≤ 1/2 := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 38])
    apply le_trans (b := ∑ j ∈ range d, Real.exp (-38*(t:ℝ)-86)*(1/2:ℝ)^j)
    · apply sum_le_sum
      intro j _
      rw [show -38*(t+j:ℝ)-86= -38*t-86+j*(-38) by ring,Real.exp_add,Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hx j)
        (Real.exp_pos _).le
    rw [← mul_sum,geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1),
      show (1/2:ℝ)-1 = -(1/2) by norm_num,div_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ (1/2:ℝ)^d by positivity])
      (Real.exp_pos _).le
  have hu (j : ℕ) : A.μ.prob (G j) ≤ Real.exp (-38*(t+j:ℝ)-86) := by
    simpa only [Nat.cast_add] using A.jump i (show 0 < t+j by omega)
  apply (h.trans (sum_le_sum (fun j _ => hu j))).trans
  apply hs.trans
  rw [show -37*(t:ℝ)-86= -38*t-86+t by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [Real.add_one_le_exp t,show (1:ℝ) ≤ t by exact_mod_cast ht])
    (Real.exp_pos _).le

end Pair

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω : Type} [Fintype Ω]

namespace Pair

variable (A : Pair b Ω)

def works [NeZero b] (I : Finset (ZMod b)) (a : Ω) :=
  (∀ i, A.high a i < A.t) ∧ ∀ i ∈ I, A.high a i = 0

theorem works_often [NeZero b] (ht : 0 < A.t) (hb : b ≤ 16*A.t)
    (I : Finset (ZMod b)) (hi : I.card ≤ 1000) :
    A.μ.prob (fun a => ¬A.works I a) ≤ 1/10^32 := by
  let E (i : ZMod b) (a : Ω) := A.t ≤ A.high a i
  let F (i : ZMod b) (a : Ω) := 1 ≤ A.high a i
  let G (j : Bool) (a : Ω) := if j then ∃ i, E i a else ∃ i ∈ I, F i a
  have hv : Real.exp (-86) ≤ 1/10^36 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hn := pow_le_pow_left₀ (show (0:ℝ) ≤ 27/10 by norm_num)
      (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 86
    rw [← Real.exp_nat_mul] at hn
    norm_num at hn
    linarith only [hn]
  have h₁ : A.μ.prob (G true) ≤ 1/10^36 := by
    have hu := A.μ.union_bound (E := G true) univ E (fun a ha =>
      (show ∃ i, E i a from ha).imp (fun _ h => ⟨mem_univ _,h⟩))
    refine (hu.trans (sum_le_sum (fun i _ => A.high_tail i ht))).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card,
      show -37*(A.t:ℝ)-86= -86-37*A.t by ring,Real.exp_sub,← mul_div_assoc]
    apply le_trans _ hv
    rw [div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [Real.add_one_le_exp (37*A.t),show (b:ℝ) ≤ 16*A.t by exact_mod_cast hb,
        Nat.cast_nonneg (α := ℝ) A.t]) (Real.exp_pos _).le
  have h₂ : A.μ.prob (G false) ≤ 1000*(1/10^36) := by
    apply (A.μ.union_bound I F (fun a h => h)).trans
    apply (sum_le_sum (s := I) fun i _ => A.high_tail i (by decide : 0 < 1)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul (by exact_mod_cast hi) ((Real.exp_le_exp.mpr (by norm_num)).trans hv)
      (Real.exp_pos _).le (by norm_num)
  have h₃ : A.μ.prob (fun a => ¬A.works I a) ≤ ∑ j, A.μ.prob (G j) := by
    apply A.μ.union_bound
    intro a ha
    by_cases h : ∀ i, A.high a i < A.t
    · have ht' : ¬∀ i ∈ I, A.high a i = 0 := fun e => ha ⟨h,e⟩
      push Not at ht'
      obtain ⟨i,hi,he⟩ := ht'
      exact ⟨false,mem_univ _,i,hi,Nat.pos_of_ne_zero he⟩
    push Not at h
    exact ⟨true,mem_univ _,h⟩
  rw [Fintype.sum_bool] at h₃
  linarith only [h₁,h₂,h₃]

end Pair

end Roof

end

end BH

end

/-!
## Cyclic partitions with two consecutive widths
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

theorem Near.linear [NeZero b] {r : ℕ} (hn : Near r i j) (h : i.val ≤ j.val) :
    j.val-i.val ≤ r ∨ b+i.val-j.val ≤ r := by
  obtain ⟨z,hz,hj⟩ := hn
  have hd : (b:ℤ) ∣ (j.val:ℤ)-i.val-z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,hj]
    abel
  have ht := i.val_lt
  have hu := j.val_lt
  rw [abs_le] at hz
  by_contra! h'
  have : ((j.val:ℤ)-i.val-z).natAbs < (b:ℤ).natAbs := by
    rw [← Nat.cast_lt (α := ℤ),Int.natCast_natAbs,Int.natCast_natAbs,abs_lt,abs_of_nonneg
      (show (0:ℤ) ≤ b by positivity)]
    omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd this
  omega

theorem near_of_linear [NeZero b] {r : ℕ} (h : i.val ≤ j.val)
    (he : j.val-i.val ≤ r ∨ b+i.val-j.val ≤ r) : Near r i j := by
  have ht := j.val_lt
  rcases he with e|e
  · refine ⟨(j.val:ℤ)-i.val,by rw [abs_le];omega,?_⟩
    simp
  refine ⟨(j.val:ℤ)-i.val-b,by rw [abs_le];omega,?_⟩
  simp

theorem Near.shift {r : ℕ} (hn : Near r i j) (k : ZMod b) : Near r (i+k) (j+k) := by
  obtain ⟨z,hz,rfl⟩ := hn
  exact ⟨z,hz,by abel⟩

theorem Near.sub {r : ℕ} (hn : Near r i j) (k : ZMod b) : Near r (i-k) (j-k) :=
  by simpa only [sub_eq_add_neg] using hn.shift (-k)

theorem near_cast {r m n : ℕ} (h : m ≤ n) (hr : n ≤ m+r) :
    Near r (m:ZMod b) (n:ZMod b) :=
  ⟨(n:ℤ)-m,by rw [abs_le];omega,by simp⟩

theorem near_iff [NeZero b] {r : ℕ} :
    Near r i j ↔ (j-i).valMinAbs.natAbs ≤ r := by
  constructor
  · intro h
    have hn := h.sub i
    rw [sub_self] at hn
    have hd := hn.linear (by simp)
    rw [ZMod.val_zero] at hd
    have hv := (j-i).val_lt
    rw [ZMod.valMinAbs_def_pos]
    split <;> omega
  intro h
  exact ⟨(j-i).valMinAbs,by rw [← Int.natCast_natAbs];omega,by simp⟩

end Roof

end

section

open Roof

namespace Stripe

variable (l m : ℕ)

def cut (i : ℕ) := i*(l/m) + min i (l%m)

theorem cut_zero : cut l m 0 = 0 := by simp [cut]
theorem cut_final [NeZero m] : cut l m m = l := by
  rw [cut,min_eq_right (Nat.mod_lt l (NeZero.pos m)).le,Nat.div_add_mod]

theorem cut_le {i j : ℕ} (h : i ≤ j) : cut l m i+(j-i)*(l/m) ≤ cut l m j := by
  rw [cut,cut,Nat.sub_mul]
  have hr := Nat.mul_le_mul_right (l/m) h
  omega

theorem cut_step (i : ℕ) :
    cut l m i + l/m ≤ cut l m (i+1) ∧ cut l m (i+1) ≤ cut l m i + l/m + 1 := by
  simp only [cut,add_mul,one_mul]
  omega

theorem cut_mono : Monotone (cut l m) := by
  intro i j h
  exact (Nat.le_add_right _ _).trans (cut_le l m h)

theorem cut_lt {i j : ℕ} (hp : 0 < l/m) (h : i < j) : cut l m i < cut l m j := by
  exact lt_of_lt_of_le (by have := cut_step l m i;omega) (cut_mono l m (show i+1 ≤ j from h))

end Stripe

end

section

open Roof

structure Stripe (l m : ℕ) where
  fits : m ≤ l

namespace Stripe

variable {l m : ℕ} [NeZero m] (P : Stripe l m)

def r (_P : Stripe l m) := l/m

theorem pos : 0 < P.r :=
  (Nat.le_div_iff_mul_le (NeZero.pos m)).mpr (by simpa using P.fits)

def start (_P : Stripe l m) (i : ZMod m) := (cut l m i.val : ZMod l)
def width (_P : Stripe l m) (i : ZMod m) := cut l m (i.val+1) - cut l m i.val

omit [NeZero m] in
theorem widths (i : ZMod m) : P.r ≤ P.width i ∧ P.width i ≤ P.r + 1 := by
  unfold width r
  have hh : cut l m i.val ≤ cut l m (i.val+1) := cut_mono l m (Nat.le_succ _)
  have := cut_step l m i.val
  omega

theorem width_pos (i : ZMod m) : 0 < P.width i := P.pos.trans_le (P.widths i).1

omit [NeZero m] in
theorem plus_width (i : ZMod m) : cut l m i.val + P.width i = cut l m (i.val+1) :=
  Nat.add_sub_of_le (cut_mono l m (by omega : i.val ≤ i.val+1))

theorem cut_end (i : ZMod m) : cut l m (i.val+1) ≤ l :=
  (cut_mono l m (show i.val+1 ≤ m from i.val_lt)).trans_eq (cut_final l m)

theorem start_val (i : ZMod m) : (P.start i).val = cut l m i.val :=
  ZMod.val_natCast_of_lt ((cut_lt _ _ P.pos i.val_lt).trans_eq (cut_final l m))

theorem next_start (i : ZMod m) : P.start (i+1) = P.start i + P.width i := by
  rw [start,start,← Nat.cast_add,P.plus_width,
    show i+1 = ((i.val+1:ℕ):ZMod m) by simp]
  rcases (show i.val+1 ≤ m from i.val_lt).eq_or_lt with e|e
  · rw [e,ZMod.natCast_self,ZMod.val_zero,cut_zero,cut_final,Nat.cast_zero,ZMod.natCast_self]
  rw [ZMod.val_natCast_of_lt e]

variable [NeZero l]

def which (_P : Stripe l m) (z : ZMod l) : ZMod m :=
  (((range m).filter fun i => cut l m i ≤ z.val).sup id : ℕ)

theorem belongs (z : ZMod l) :
    cut l m (P.which z).val ≤ z.val ∧ z.val < cut l m ((P.which z).val+1) := by
  let S := (range m).filter fun i => cut l m i ≤ z.val
  have ht : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (NeZero.pos m),by simp [cut_zero]⟩
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup S ⟨0,ht⟩ id
  obtain ⟨hm,hu⟩ := mem_filter.mp hi
  have hv := mem_range.mp hm
  change S.sup id = i at he
  have hx : (P.which z).val = i := by
    change ((S.sup id : ℕ) : ZMod m).val = i
    rw [he,ZMod.val_natCast_of_lt hv]
  rw [hx]
  refine ⟨hu,?_⟩
  by_contra! hh
  have hs : i+1 < m := by
    by_contra! h
    have h' := cut_mono l m h
    rw [cut_final] at h'
    exact (not_le.mpr z.val_lt) (h'.trans hh)
  have h' : i+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr hs,hh⟩
  exact Nat.not_succ_le_self _ ((le_sup (f := id) h').trans_eq he)

end Stripe

end

section

open Roof

namespace Stripe

variable {l m : ℕ} [NeZero m] (P : Stripe l m)

variable [NeZero l] {z : ZMod l} {i : ZMod m} {d : ℕ}

theorem index (hl : cut l m i.val ≤ z.val) (hu : z.val < cut l m (i.val+1)) :
    P.which z = i := by
  apply ZMod.val_injective
  obtain ⟨h₁,h₂⟩ := P.belongs z
  by_contra h
  rcases lt_or_gt_of_ne h with e|e
  · exact (not_le.mpr h₂) ((cut_mono l m (show (P.which z).val+1 ≤ i.val from e)).trans hl)
  exact (not_le.mpr hu) ((cut_mono l m (show i.val+1 ≤ (P.which z).val from e)).trans h₁)

def offset (z : ZMod l) := z.val - cut l m (P.which z).val

theorem locate (z : ZMod l) :
    P.offset z < P.width (P.which z) ∧ z = P.start (P.which z) + P.offset z := by
  obtain ⟨hl,hu⟩ := P.belongs z
  constructor
  · unfold offset width
    omega
  unfold offset start
  rw [← Nat.cast_add,Nat.add_sub_of_le hl,ZMod.natCast_zmod_val]

theorem position (hd : d < P.width i) :
    P.which (P.start i + d) = i ∧ P.offset (P.start i + d) = d := by
  have hx : cut l m i.val+d < cut l m (i.val+1) := by rw [← P.plus_width];omega
  have ht : (P.start i + d).val = cut l m i.val+d := by
    rw [start,← Nat.cast_add,ZMod.val_natCast_of_lt (hx.trans_le (cut_end i))]
  have he := P.index (i := i) (by rw [ht];omega : cut l m i.val ≤ (P.start i + d).val)
    (by rw [ht];exact hx)
  exact ⟨he,by rw [offset,he,ht,Nat.add_sub_cancel_left]⟩

theorem in_start (i : ZMod m) : P.which (P.start i) = i :=
  by simpa using (P.position (P.width_pos i)).1

theorem at_first (i : ZMod m) : P.offset (P.start i) = 0 :=
  by simpa using (P.position (P.width_pos i)).2

theorem offset_eq (hi : P.which z = i) : (z - P.start i).val = P.offset z := by
  obtain ⟨hl,hu⟩ := P.locate z
  rw [hi] at hl hu
  have hh : P.width i ≤ l := by
    have h := cut_end (l := l) i
    rw [← P.plus_width] at h
    omega
  rw [show z-P.start i=(P.offset z:ZMod l) from by rw [eq_comm];exact eq_sub_of_add_eq' hu.symm,
    ZMod.val_natCast_of_lt (hl.trans_le hh)]

theorem mem_of_size (h : (z-P.start i).val < P.r) : P.which z = i := by
  have hp := (P.position (h.trans_le (P.widths i).1)).1
  rwa [ZMod.natCast_zmod_val,add_sub_cancel] at hp

end Stripe

end

section

open Roof

namespace Stripe

variable {l m : ℕ} [NeZero m] (P : Stripe l m)

variable [NeZero l] {z : ZMod l} {i : ZMod m} {d : ℕ}

theorem next_pos (z : ZMod l) :
    (P.which (z+1) = P.which z ∧ P.offset (z+1) = P.offset z+1) ∨
    (P.which (z+1) = P.which z+1 ∧ P.offset (z+1) = 0 ∧
      P.offset z+1 = P.width (P.which z)) := by
  obtain ⟨hx,he⟩ := P.locate z
  have hz : z+1 = P.start (P.which z)+(P.offset z+1:ℕ) := by
    rw [Nat.cast_add,Nat.cast_one,← add_assoc,← he]
  rcases (show P.offset z+1 ≤ P.width (P.which z) from hx).eq_or_lt with ht|ht
  · right
    rw [hz,ht,← P.next_start,P.in_start,P.at_first]
    exact ⟨rfl,rfl,rfl⟩
  left
  rw [hz]
  exact P.position ht

theorem card_which (i : ZMod m) :
    (univ.filter (fun z => P.which z = i)).card = P.width i := by
  let f (d : ℕ) := P.start i + (d:ZMod l)
  have hg (d) (h : d ∈ range (P.width i)) := P.position (mem_range.mp h)
  have hi : Set.InjOn f (range (P.width i)) := by
    intro d hd e he h
    exact (hg _ hd).2.symm.trans ((congrArg P.offset h).trans (hg _ he).2)
  have he : (univ.filter (fun z => P.which z = i)) = (range (P.width i)).image f := by
    ext z
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨_,rfl⟩
      exact ⟨_,mem_range.mpr (P.locate z).1,(P.locate z).2.symm⟩
    rintro ⟨d,hd,rfl⟩
    exact ⟨mem_univ _,(hg _ hd).1⟩
  rw [he,card_image_of_injOn hi,card_range]

theorem start_close {i j : ZMod m} {r n : ℕ} (hr : r < (n+1)*P.r)
    (h : Near r (P.start i) (P.start j)) : Near n i j := by
  have he {u v : ZMod m} (hu : u.val ≤ v.val)
      (hv : Near r (P.start u) (P.start v)) : Near n u v := by
    have h₀ := cut_mono l m hu
    have h₁ := cut_le l m hu
    have h₂ := cut_le l m v.val_lt.le
    have h₃ := cut_le l m (Nat.zero_le u.val)
    rw [cut_final] at h₂
    rw [cut_zero,zero_add,Nat.sub_zero] at h₃
    have hf := hv.linear (by rw [P.start_val,P.start_val];exact h₀)
    rw [P.start_val,P.start_val] at hf
    apply near_of_linear hu
    by_contra! h'
    have ha := Nat.mul_le_mul_right P.r (show n+1 ≤ v.val-u.val from h'.1)
    have hb := Nat.mul_le_mul_right P.r (show n+1 ≤ m+u.val-v.val from h'.2)
    rw [show m+u.val-v.val=m-v.val+u.val by have := v.val_lt;omega,add_mul (m-v.val)] at hb
    unfold Stripe.r at ha hb hr
    omega
  rcases le_total i.val j.val with e|e
  · exact he e h
  exact (he e h.rev).rev

end Stripe

end

section

open Roof

namespace Stripe

variable {l m : ℕ} [NeZero m] (P : Stripe l m)

variable [NeZero l] {z : ZMod l} {i : ZMod m} {d : ℕ}

theorem from_start (z : ZMod l) : Near P.r (P.start (P.which z)) z := by
  have hu := (P.widths (P.which z)).2
  have hh := (P.locate z).1
  exact ⟨P.offset z,by rw [abs_of_nonneg (by positivity)];omega,by
    rw [Int.cast_natCast];exact (P.locate z).2⟩

theorem which_close {z z' : ZMod l} {r : ℕ} (hr : r < P.r)
    (h : Near r z z') : Near 1 (P.which z) (P.which z') := by
  apply P.start_close (r := r+P.r) (by omega)
  obtain ⟨a,ha,hz⟩ := h
  have hp (x : ZMod l) : P.offset x ≤ P.r := by
    have := (P.widths (P.which x)).2
    have := (P.locate x).1
    omega
  refine ⟨a + (P.offset z:ℤ)-P.offset z',?_,?_⟩
  · rw [abs_le] at ha ⊢
    have := hp z
    have := hp z'
    omega
  rw [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_natCast]
  have he := (P.locate z').2
  conv_lhs at he => rw [hz,(P.locate z).2]
  calc
    P.start (P.which z') = P.start (P.which z') + P.offset z' - P.offset z' := by abel
    _ = _ := by rw [← he];abel

theorem in_block {z z' : ZMod l} (he : P.which z = P.which z') :
    Near P.r z z' := by
  obtain ⟨h,h'⟩ := P.locate z
  obtain ⟨k,k'⟩ := P.locate z'
  rw [he] at h h'
  refine ⟨(P.offset z':ℤ)-P.offset z,?_,?_⟩
  · rw [abs_le]
    have := (P.widths (P.which z')).2
    omega
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  conv_lhs => rw [k']
  conv_rhs => lhs;rw [h']
  abel

end Stripe

end

end BH

end

/-!
## Uniform averages, independent finite variables and deferred decisions
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

def uniform {Ω : Type} [Fintype Ω] : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ x, f x) / Fintype.card Ω
  map_add' f g := by simp [sum_add_distrib,add_div]
  map_smul' c f := by simp [← mul_sum,mul_div_assoc]

variable {Ω T : Type} [Fintype Ω] [Fintype T]

theorem uniform_def (f : Ω → ℝ) : uniform f = (∑ x, f x) / Fintype.card Ω := rfl

theorem uniform_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : uniform f ≤ uniform g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem uniform_nonneg {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ uniform f :=
  div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

theorem uniform_const (Ω : Type) [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    uniform (fun _ : Ω => c) = c := by
  rw [uniform_def,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem uniform_scale (c : ℝ) (f : Ω → ℝ) :
    uniform (fun x => c*f x) = c*uniform f := by
  simp only [uniform_def,← mul_sum,mul_div_assoc]

theorem uniform_mul (f : Ω → ℝ) (c : ℝ) :
    uniform (fun x => f x*c) = uniform f*c := by
  simp only [uniform_def,← sum_mul,div_mul_eq_mul_div]

theorem uniform_sum {ι : Type} (s : Finset ι) (F : ι → Ω → ℝ) :
    uniform (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, uniform (F i) := by
  simp only [uniform_def,← sum_div]
  rw [sum_comm]

theorem uniform_product (f : Ω × T → ℝ) :
    uniform f = uniform (fun x => uniform (fun y => f (x,y))) := by
  simp only [uniform_def,Fintype.card_prod,Fintype.sum_prod_type,← sum_div,div_div,
    Nat.cast_mul,mul_comm (Fintype.card T:ℝ)]

theorem uniform_exchange (F : Ω → T → ℝ) :
    uniform (fun x => uniform (F x)) = uniform (fun y => uniform fun x => F x y) := by
  simp only [uniform_def,← sum_div,div_div,mul_comm (Fintype.card T:ℝ)]
  rw [sum_comm]

theorem uniform_perm (f : Ω → ℝ) (e : Equiv.Perm Ω) : uniform (fun x => f (e x)) = uniform f :=
  congrArg (fun t : ℝ => t / Fintype.card Ω) (Equiv.sum_comp e f)

theorem uniform_injection
    {f : T → ℝ} (hf : ∀ y, 0 ≤ f y) {a : Ω → T} (ha : Function.Injective a) :
    uniform (fun x => f (a x)) ≤ (∑ y, f y) / Fintype.card Ω := by
  rw [uniform_def,← sum_image ha.injOn]
  exact div_le_div_of_nonneg_right (sum_le_univ_sum_of_nonneg hf) (Nat.cast_nonneg _)

variable {ι : Type} [DecidableEq ι] {B : ι → Type}

def revealSwap (i : ι) : Equiv.Perm ((∀ j, B j) × B i) where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv p := by simp
  right_inv p := by simp

variable [Fintype ι] [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]

theorem uniform_reveal (f : (∀ i, B i) → ℝ) (i : ι) :
    uniform f = uniform (fun x => uniform (fun y => f (Function.update x i y))) := by
  have he := uniform_perm (fun p : (∀ i, B i) × B i => f p.1) (revealSwap i)
  rw [uniform_product,uniform_product (fun p : (∀ i, B i) × B i => f p.1)] at he
  simp only [uniform_const] at he
  exact he.symm

theorem uniform_fresh (i : ι) (f g : (∀ j, B j) → ℝ) (c : ℝ)
    (hf : ∀ x, 0 ≤ f x) (he : ∀ x y, f (Function.update x i y) = f x)
    (hg : ∀ x, uniform (fun y => g (Function.update x i y)) ≤ c) :
    uniform (fun x => f x * g x) ≤ c * uniform f := by
  rw [uniform_reveal _ i,← uniform_scale]
  apply uniform_mono
  intro x
  simp only [he,uniform_scale]
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (hg x) (hf x)

end BH

end

/-!
## A multiscale schedule with finite transverse speed and summable collision rates
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

namespace Sway

def span : ℕ → ℕ
  | 0 => 6
  | 1 => 39
  | 2 => 341
  | 3 => 1815
  | 4 => 12229
  | 5 => 77027
  | k+6 => 390494 * 8^k

def width : ℕ → ℕ
  | 0 => 4
  | 1 => 16
  | 2 => 164
  | 3 => 537
  | 4 => 1847
  | 5 => 6363
  | k+6 => 21179 * 4^k

theorem dims (k : ℕ) : 0 < width k ∧ width k ≤ span k ∧ k ≤ span k := by
  by_cases hk : k < 6
  · interval_cases k <;> decide
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hk)
  rw [span,width]
  refine ⟨by positivity,Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i),?_⟩
  have := Nat.lt_two_pow_self (n := i)
  have := Nat.pow_le_pow_left (by decide : 2 ≤ 8) i
  omega

theorem span_pos (k : ℕ) : 0 < span k := (dims k).1.trans_le (dims k).2.1

instance widthNZ (k : ℕ) : NeZero (width k) := ⟨(dims k).1.ne'⟩

def maxSpeed (k : ℕ) := ((width k : ℝ)-1) / (2*(span k:ℝ))

theorem maxSpeed_nn (k : ℕ) : 0 ≤ maxSpeed k :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast (dims k).1)) (by positivity)

theorem cumulative (d : ℕ) : ∑ k ∈ range d, maxSpeed k ≤ 1 := by
  apply (sum_le_sum_of_subset_of_nonneg (range_mono (show d ≤ 6+d by omega))
    (fun k _ _ => maxSpeed_nn k)).trans
  rw [sum_range_add]
  have ht : ∑ k ∈ range d, maxSpeed (6+k) ≤ (21179:ℝ)/390494 := by
    apply le_trans (b := ∑ k ∈ range d, 21179/(2*390494) * (1/2:ℝ)^k)
    · apply sum_le_sum
      intro k _
      rw [maxSpeed,Nat.add_comm 6,width,span]
      push_cast
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*(390494*8^k)),
        show (21179/(2*390494):ℝ)*(1/2)^k*(2*(390494*8^k)) =
          21179*((1/2:ℝ)^k*8^k) by ring,← mul_pow]
      norm_num
    · rw [← mul_sum,geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1),show (1/2:ℝ)-1 = -(1/2) by norm_num,div_neg]
      linarith [show 0 ≤ (1/2:ℝ)^d by positivity]
  apply (add_le_add_right ht _).trans
  norm_num [sum_range_succ,maxSpeed,width,span]

end Sway

end

section

namespace Sway

def charges (a b : ℝ) (d : ℕ) : Set ℝ :=
  insert a {x | ∃ k, 2*span k ≤ d ∧ x = b / (width k : ℝ)^2}

def rate (a b : ℝ) (d : ℕ) := sInf (charges a b d)

variable {a b z : ℝ} {d k : ℕ}

theorem to_rate (ha : z ≤ a)
    (hb : ∀ k, 2*span k ≤ d → z ≤ b / (width k : ℝ)^2) :
    z ≤ rate a b d := by
  refine le_csInf ⟨a,Or.inl rfl⟩ ?_
  rintro x (rfl|⟨k,hk,rfl⟩)
  · exact ha
  · exact hb k hk

theorem rate_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) : 0 ≤ rate a b d :=
  to_rate ha fun _ _ => div_nonneg hb (by positivity)

theorem charges_bdd (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) : BddBelow (charges a b d) := by
  refine ⟨0,?_⟩
  rintro _ (rfl|⟨k,hk,rfl⟩)
  · exact ha
  · exact div_nonneg hb (by positivity)

theorem rate_le (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) : rate a b d ≤ a :=
  csInf_le (charges_bdd ha hb _) (Or.inl rfl)

theorem rate_interval (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 2*span k ≤ d) :
    rate a b d ≤ b / (width k : ℝ)^2 :=
  csInf_le (charges_bdd ha hb _) (Or.inr ⟨_,hk,rfl⟩)

def interval (a b : ℝ) (k : ℕ) : ℝ :=
  (2*(span (k+1):ℝ)-2*(span k:ℝ))*min a (b/(width k:ℝ)^2)

theorem horizon (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    ∑ i ∈ range (2*span k), rate a b i ≤ 12*a + ∑ j ∈ range k, interval a b j := by
  induction k with
  | zero =>
    apply (sum_le_sum (s := range (2*span 0)) (fun i _ => rate_le ha hb i)).trans
    norm_num [span]
  | succ k ih =>
    have h : 2*span k ≤ 2*span (k+1) := by
      by_cases hk : k < 6
      · interval_cases k <;> decide
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hk)
      rw [show i+6+1=i+1+6 by omega,span,span,pow_succ]
      omega
    rw [← Nat.add_sub_of_le h,sum_range_add,sum_range_succ,← add_assoc]
    apply add_le_add ih
    apply (sum_le_sum (s := range (2*span (k+1)-2*span k)) (fun i _ =>
      le_min (rate_le ha hb (2*span k+i)) (rate_interval ha hb (Nat.le_add_right (2*span k) i)))).trans
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h,interval]
    push_cast
    exact le_rfl

end Sway

end

section

namespace Sway

def integral (a b : ℝ) := 12*a + (∑ k ∈ range 6, interval a b k) + 10933832*b/21179^2

theorem total_rate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    ∑ i ∈ range d, rate a b i ≤ integral a b := by
  have hh := horizon ha hb (6+d)
  have hs := (dims (6+d)).2.2
  apply (sum_le_sum_of_subset_of_nonneg (range_mono (show d ≤ 2*span (6+d) by omega))
    (fun i _ _ => rate_nn ha hb i)).trans
  apply hh.trans
  rw [integral,sum_range_add,← add_assoc]
  apply add_le_add le_rfl
  have hg : ∀ k, interval a b (6+k) ≤ 5466916*b/21179^2*(1/2:ℝ)^k := by
    intro k
    rw [interval,Nat.add_comm 6,show k+6+1=k+1+6 by omega,span,span,width]
    push_cast
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by
      linarith [show (0:ℝ) ≤ 8^k by positivity])).trans (le_of_eq ?_)
    rw [show (2*(390494*(8^k*8))-2*(390494*8^k)) * (b/(21179*4^k)^2) =
      5466916*b/21179^2 * (8^k / (4^k)^2) by ring,← pow_mul,mul_comm k,pow_mul,← div_pow]
    norm_num
  apply (sum_le_sum (fun k _ => hg k)).trans
  rw [← mul_sum,geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1),
    show (1/2:ℝ)-1 = -(1/2) by norm_num,div_neg]
  nlinarith only [mul_nonneg hb (show 0 ≤ (1/2:ℝ)^d by positivity)]

theorem integral_bounds :
    integral 1 1 ≤ 19 ∧ integral 5 9 ≤ 121 ∧ integral 1 5625 ≤ 2144 := by
  norm_num [integral,interval,sum_range_succ,span,width,min_def]

end Sway

end

end BH

end

/-!
## Deferred transverse displacements with a movable reference point
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

namespace Sway

variable {w : ℕ}

abbrev Tile (w : ℕ) := Fin (w+1) × Fin (w+1)
def begins (p : Tile w) : ℕ := p.2.val * span p.1.val

abbrev Token (p : Tile w) := Fin 2 → Fin (width p.1.val)
abbrev Draw (w : ℕ) := ∀ p : Tile w, Token p

theorem fresh {j i k : ℕ} (hw : i ≤ w) (hd' : 2*span k ≤ i-j) :
    ∃ p : Tile w, j ≤ begins p ∧ begins p + span p.1 ≤ i ∧ p.1.val = k := by
  have hs := span_pos k
  have hkw : k < w+1 := by have := (dims k).2.2; omega
  let b := j / span k + 1
  have hbw : b < w+1 := by have := Nat.div_le_self j (span k); omega
  refine ⟨(⟨k,hkw⟩,⟨b,hbw⟩),?_,?_,?_⟩
  · change j ≤ (j/span k+1)*span k
    rw [add_mul,one_mul]
    exact (Nat.lt_div_mul_add (span_pos k)).le
  · change (j/span k+1)*span k + span k ≤ i
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self j (span k)
    omega
  · rfl

def travel (p : Tile w) (i : ℕ) : ℝ := (min (i-begins p) (span p.1.val) : ℕ)

def tileSlope (p : Tile w) (u : Token p) (a : Fin 2) : ℝ :=
  ((u a).val - ((width p.1.val : ℝ)-1)/2)/(span p.1.val : ℝ)

theorem speed (p : Tile w) (u : Token p) (a : Fin 2) :
    |tileSlope p u a| ≤ maxSpeed p.1.val := by
  have hr : (0 : ℝ) < span p.1.val := by exact_mod_cast span_pos _
  have hu : ((u a).val : ℝ)+1 ≤ width p.1.val := by exact_mod_cast (u a).isLt
  rw [tileSlope,abs_div,abs_of_pos hr,maxSpeed,← div_div,div_le_div_iff_of_pos_right hr,abs_le]
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) (u a).val]
  · linarith

theorem travel_one (p : Tile w) {i : ℕ} (hi : i / span p.1.val = p.2.val) :
    travel p (i+1) - travel p i = 1 := by
  have h := Nat.div_mul_le_self i (span p.1.val)
  have h' := Nat.lt_div_mul_add (a := i) (span_pos p.1.val)
  rw [hi] at h h'
  unfold travel begins
  rw [show min (i+1-p.2.val*span p.1.val) (span p.1.val) =
    min (i-p.2.val*span p.1.val) (span p.1.val)+1 from by omega]
  push_cast
  ring

theorem travel_zero (p : Tile w) {i : ℕ} (hi : i / span p.1.val ≠ p.2.val) :
    travel p (i+1) - travel p i = 0 := by
  have h : ¬(p.2.val*span p.1.val ≤ i ∧ i < p.2.val*span p.1.val+span p.1.val) :=
    fun ⟨hl,hu⟩ => hi (Nat.div_eq_of_lt_le hl (by rw [add_mul,one_mul]; exact hu))
  unfold travel begins
  rw [sub_eq_zero]
  congr 1
  omega

def offsetAt (Y : Draw w) (i : ℕ) (a : Fin 2) : ℝ :=
  ∑ p : Tile w, travel p i * tileSlope p (Y p) a

theorem offset_zero (Y : Draw w) (a : Fin 2) : offsetAt Y 0 a = 0 := by
  simp [offsetAt,travel]

theorem offset_step (Y : Draw w) {i : ℕ} (hi : i ≤ w) (a : Fin 2) :
    |offsetAt Y (i+1) a - offsetAt Y i a| ≤ 1 := by
  rw [offsetAt,offsetAt,← sum_sub_distrib,Fintype.sum_prod_type]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k : Fin (w+1), maxSpeed k.val := by
      apply sum_le_sum
      intro k _
      let b : Fin (w+1) := ⟨i/span k,by have := Nat.div_le_self i (span k); omega⟩
      rw [sum_eq_single b,← sub_mul,travel_one _ (i := i) rfl,one_mul]
      · exact speed _ _ _
      · intro c _ hc
        rw [← sub_mul,travel_zero _ (i := i) (fun he => hc (Fin.ext he.symm)),zero_mul]
      · simp
    _ ≤ 1 := by
      rw [Fin.sum_univ_eq_sum_range maxSpeed]
      exact cumulative _

theorem offset_early (Y : Draw w) (p : Tile w) (u : Token p) {i : ℕ} (hi : i ≤ begins p)
    (a : Fin 2) : offsetAt (Function.update Y p u) i a = offsetAt Y i a := by
  apply sum_congr rfl
  intro r _
  by_cases h : r = p
  · subst r
    simp [travel,Nat.sub_eq_zero_of_le hi]
  · rw [Function.update_of_ne h]

theorem offset_done (Y : Draw w) (p : Tile w) {i : ℕ} (hi : begins p+span p.1 ≤ i)
    (a : Fin 2) : ∃ x : ℝ, ∀ u : Token p,
      offsetAt (Function.update Y p u) i a = x + (u a).val := by
  refine ⟨(∑ r ∈ univ.erase p, travel r i * tileSlope r (Y r) a) - ((width p.1 : ℝ)-1) / (2:ℝ),?_⟩
  intro u
  rw [offsetAt,← sum_erase_add _ _ (mem_univ p)]
  have he : (∑ r ∈ univ.erase p, travel r i * tileSlope r (Function.update Y p u r) a) =
      ∑ r ∈ univ.erase p, travel r i * tileSlope r (Y r) a := by
    apply sum_congr rfl
    intro r hr
    rw [Function.update_of_ne (mem_erase.mp hr).1]
  rw [he,Function.update_self,show travel p i = (span p.1:ℝ) from by
    unfold travel; rw [min_eq_right (by omega)],tileSlope,
    mul_div_cancel₀ _ (show (span p.1:ℝ) ≠ 0 by exact_mod_cast (span_pos _).ne')]
  ring

end Sway

end

section

namespace Sway

variable {w n i : ℕ}

abbrev Floor (n : ℕ) := Fin 2 → ZMod n
abbrev Score (w n : ℕ) := Draw w → Floor n → ℝ

def drift (n : ℕ) (Y : Draw w) (i : ℕ) : Floor n :=
  fun a => (⌊offsetAt Y i a⌋ : ℤ)
def ends (p : Tile w) := begins p + span p.1

def gain (n : ℕ) (Y : Draw w) (p : Tile w) (u : Token p) : Floor n :=
  fun a => ((u a).val:ZMod n) - ((Y p a).val:ZMod n)

theorem gain_inj (Y : Draw w) {p : Tile w} (hn : ends p ≤ n) :
    Function.Injective (gain n Y p) := by
  intro u v he
  funext a
  have he' := congrFun he a
  simp only [gain,sub_left_inj] at he'
  have h := congrArg ZMod.val he'
  have ht := (dims p.1.val).2.1
  have hu := (u a).isLt
  have hv := (v a).isLt
  unfold ends at hn
  rw [ZMod.val_natCast_of_lt (show (u a).val < n by omega),
    ZMod.val_natCast_of_lt (show (v a).val < n by omega)] at h
  exact Fin.ext h

theorem drift_zero (n : ℕ) (Y : Draw w) : drift n Y 0 = 0 := by
  ext a
  simp [drift,offset_zero]

theorem drift_early (n : ℕ) (Y : Draw w) (p : Tile w) (u : Token p) (hi : i ≤ begins p) :
    drift n (Function.update Y p u) i = drift n Y i := by
  funext a
  simp only [drift,offset_early _ _ _ hi]

theorem drift_done (n : ℕ) (Y : Draw w) (p : Tile w) (u : Token p) (hi : ends p ≤ i) :
    drift n (Function.update Y p u) i = drift n Y i + gain n Y p u := by
  funext a
  obtain ⟨x,hx⟩ := offset_done Y p hi a
  have h := hx (Y p)
  rw [Function.update_eq_self] at h
  simp only [drift,hx,h,Int.floor_add_natCast,Int.cast_add,Int.cast_natCast,Pi.add_apply,gain]
  abel

structure Local (i : ℕ) (G : Score w n) : Prop where
  early : ∀ (p : Tile w), i+1 ≤ begins p → ∀ Y u z, G (Function.update Y p u) z = G Y z
  late : ∀ (p : Tile w), ends p ≤ i → ∀ Y u z, G (Function.update Y p u) z = G Y (z+gain n Y p u)

structure Budget [NeZero n] (i : ℕ) (a b : ℝ) (G : Score w n) : Prop extends Local i G where
  nn : ∀ Y z, 0 ≤ G Y z
  cap : ∀ Y z, G Y z ≤ a
  mass : ∀ Y, ∑ z, G Y z ≤ b

def fixAt (v : ℕ) (z : Floor n) (G : Score w n) (Y : Draw w) : ℝ :=
  G Y (z-drift n Y v)

def Behind (j : ℕ) (f : Draw w → ℝ) : Prop :=
  ∀ p : Tile w, j ≤ begins p → ∀ Y u, f (Function.update Y p u) = f Y

def Ahead (j : ℕ) (f : Draw w → ℝ) : Prop :=
  ∀ p : Tile w, ends p ≤ j → ∀ Y u, f (Function.update Y p u) = f Y

end Sway

end

section

namespace Sway

variable {w n i j v : ℕ} {z : Floor n} {G : Score w n} {a b : ℝ} {f : Draw w → ℝ}

theorem Local.behind (hG : Local i G) (hi : i+1 ≤ j) (hv : v ≤ j) :
    Behind j (fixAt v z G) := by
  intro p hp Y u
  simp only [fixAt,hG.early p (hi.trans hp),drift_early _ _ _ _ (hv.trans hp)]

theorem Local.ahead (hG : Local i G) (hi : j ≤ i) (hv : j ≤ v) :
    Ahead j (fixAt v z G) := by
  intro p hp Y u
  simp only [fixAt,hG.late p (hp.trans hi),drift_done _ _ _ _ (hp.trans hv)]
  congr 1
  abel

theorem to_rate_mul {x y : ℝ} {d : ℕ} (hy : 0 ≤ y)
    (ha : x ≤ a*y)
    (hb : ∀ k, 2*span k ≤ d → x ≤ b / (width k : ℝ)^2 * y) :
    x ≤ rate a b d * y := by
  rcases hy.eq_or_lt with rfl|h
  · simpa using ha
  rw [← div_le_iff₀ h]
  exact to_rate ((div_le_iff₀ h).mpr ha) fun k hk => (div_le_iff₀ h).mpr (hb k hk)

variable [NeZero n]

theorem Budget.disperse (hG : Budget i a b G) (z : Floor n) (v : ℕ) {d : ℕ}
    (hf : ∀ Y, 0 ≤ f Y)
    (hh : ∀ k, 2*span k ≤ d → ∃ p : Tile w, p.1.val = k ∧ ends p ≤ n ∧
      (∀ Y u, f (Function.update Y p u) = f Y) ∧
      ((ends p ≤ i ∧ v ≤ begins p) ∨ (i+1 ≤ begins p ∧ ends p ≤ v))) :
    uniform (fun Y => f Y * fixAt v z G Y) ≤ rate a b d * uniform f := by
  apply to_rate_mul (uniform_nonneg hf)
  · rw [← uniform_scale]
    apply uniform_mono
    intro Y
    rw [mul_comm (f Y)]
    exact mul_le_mul_of_nonneg_right (hG.cap Y _) (hf Y)
  intro k hk
  obtain ⟨p,rfl,hp,he,hs⟩ := hh k hk
  apply uniform_fresh p _ _ _ hf he
  intro Y
  have hcard : (Fintype.card (Token p) : ℝ) = (width p.1.val:ℝ)^2 := by
    simp [Token]
  suffices ∃ r : Token p → Floor n, Function.Injective r ∧
      (∀ u, fixAt v z G (Function.update Y p u) = G Y (r u)) by
    obtain ⟨r,hr,hu⟩ := this
    simp_rw [hu]
    refine (uniform_injection (hG.nn Y) hr).trans ?_
    rw [hcard]
    exact div_le_div_of_nonneg_right (hG.mass Y) (sq_nonneg _)
  rcases hs with ⟨hi,hv⟩|⟨hi,hv⟩
  · refine ⟨fun u => z-drift n Y v + gain n Y p u,?_,?_⟩
    · exact fun _ _ e => gain_inj Y hp (add_left_cancel e)
    · intro u
      simp only [fixAt,hG.late p hi,drift_early _ _ _ _ hv]
  · refine ⟨fun u => z-(drift n Y v+gain n Y p u),?_,?_⟩
    · exact fun _ _ e => gain_inj Y hp (add_left_cancel (sub_right_injective e))
    · intro u
      simp only [fixAt,hG.early p hi,drift_done _ _ _ _ hv]

end Sway

end

section

namespace Sway

variable {w n i j v : ℕ} {z : Floor n} {G : Score w n} {a b : ℝ} {f : Draw w → ℝ}

variable {R S : ℕ → ℝ} {H : Score w n} {r : ℝ}

structure Quote (i : ℕ) (R : ℕ → ℝ) (G : Score w n) : Prop extends Local i G where
  nn : ∀ Y z, 0 ≤ G Y z
  after : ∀ {j v}, v ≤ j → j ≤ i → ∀ (f : Draw w → ℝ) (z : Floor n),
    (∀ Y, 0 ≤ f Y) → Behind j f →
    uniform (fun Y => f Y * fixAt v z G Y) ≤ R (i-j) * uniform f
  prior : ∀ {j v}, j ≤ v → i+1 ≤ j → v ≤ w → w ≤ n →
    ∀ (f : Draw w → ℝ) (z : Floor n), (∀ Y, 0 ≤ f Y) → Ahead j f →
    uniform (fun Y => f Y * fixAt v z G Y) ≤ R (j-(i+1)) * uniform f

theorem Budget.quote [NeZero n] (hG : Budget i a b G) (hi : i ≤ w) (hn : w ≤ n) :
    Quote i (rate a b) G where
  toLocal := hG.toLocal
  nn := hG.nn
  after hv hj f z hf he := by
    apply hG.disperse z _ hf
    intro k hk
    obtain ⟨p,hp,hs,hk⟩ := fresh hi hk
    exact ⟨p,hk,hs.trans (hi.trans hn),he p hp,Or.inl ⟨hs,hv.trans hp⟩⟩
  prior hv hj hw hn f z hf he := by
    apply hG.disperse z _ hf
    intro k hk
    obtain ⟨p,hp,hs,hk⟩ := fresh (hv.trans hw) hk
    exact ⟨p,hk,hs.trans (hv.trans (hw.trans hn)),he p hs,Or.inr ⟨hp,hs.trans hv⟩⟩

theorem Quote.minor (h : Quote i R G) (hH : Local i H)
    (hl : ∀ Y z, 0 ≤ H Y z) (hu : ∀ Y z, H Y z ≤ G Y z) :
    Quote i R H where
  toLocal := hH
  nn := hl
  after hv hj f z hf he := (uniform_mono (fun Y => mul_le_mul_of_nonneg_left
    (hu Y _) (hf Y))).trans (h.after hv hj f z hf he)
  prior hv hj hw hn f z hf he := (uniform_mono (fun Y => mul_le_mul_of_nonneg_left
    (hu Y _) (hf Y))).trans (h.prior hv hj hw hn f z hf he)

theorem Quote.add (h : Quote i R G) (k : Quote i S H) :
    Quote i (fun d => R d + S d) (fun Y z => G Y z + H Y z) where
  early p hp Y u z := by rw [h.early p hp,k.early p hp]
  late p hp Y u z := by rw [h.late p hp,k.late p hp]
  nn Y z := add_nonneg (h.nn Y z) (k.nn Y z)
  after hv hj f z hf he := by
    have := add_le_add (h.after hv hj f z hf he) (k.after hv hj f z hf he)
    rw [add_mul]
    simpa only [fixAt,mul_add,uniform_def,sum_add_distrib,add_div] using this
  prior hv hj hw hn f z hf he := by
    have := add_le_add (h.prior hv hj hw hn f z hf he) (k.prior hv hj hw hn f z hf he)
    rw [add_mul]
    simpa only [fixAt,mul_add,uniform_def,sum_add_distrib,add_div] using this

theorem Quote.scale (h : Quote i R G) (hr : 0 ≤ r) :
    Quote i (fun d => r*R d) (fun Y z => r*G Y z) where
  early p hp Y u z := by rw [h.early p hp]
  late p hp Y u z := by rw [h.late p hp]
  nn Y z := mul_nonneg hr (h.nn Y z)
  after hv hj f z hf he := by
    simpa only [fixAt,mul_left_comm _ r,uniform_scale,mul_assoc] using
      mul_le_mul_of_nonneg_left (h.after hv hj f z hf he) hr
  prior hv hj hw hn f z hf he := by
    simpa only [fixAt,mul_left_comm _ r,uniform_scale,mul_assoc] using
      mul_le_mul_of_nonneg_left (h.prior hv hj hw hn f z hf he) hr

end Sway

end

end BH

end

/-!
## Two-sided renewal for local scores conditioned at a specified step
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

variable {Ω : Type}

def multiplier (F : ℕ → Ω → ℝ) (s d : ℕ) (Y : Ω) : ℝ :=
  ∏ i ∈ range d, (1 + F (s+i) Y)

theorem expand_left (F : ℕ → Ω → ℝ) (s d : ℕ) (Y : Ω) :
    multiplier F s d Y =
      1 + ∑ i ∈ range d, F (s+i) Y * multiplier F s i Y := by
  induction d with
  | zero => simp [multiplier]
  | succ d ih =>
    rw [sum_range_succ,← add_assoc,← ih]
    unfold multiplier
    rw [prod_range_succ]
    ring

theorem expand_right (F : ℕ → Ω → ℝ) (s d : ℕ) (Y : Ω) :
    multiplier F s d Y =
      1 + ∑ i ∈ range d, F (s+i) Y * multiplier F (s+i+1) (d-(i+1)) Y := by
  induction d generalizing s with
  | zero => simp [multiplier]
  | succ d ih =>
    have he : multiplier F s (d+1) Y = multiplier F (s+1) d Y * (1+F s Y) := by
      rw [multiplier,prod_range_succ',add_zero]
      congr 1
      apply prod_congr rfl
      intro i _
      rw [show s+(i+1) = s+1+i by omega]
    rw [he,sum_range_succ',← add_assoc]
    have hx : ∑ i ∈ range d, F (s+(i+1)) Y * multiplier F (s+(i+1)+1) (d+1-(i+1+1)) Y =
        ∑ i ∈ range d, F (s+1+i) Y * multiplier F (s+1+i+1) (d-(i+1)) Y := by
      apply sum_congr rfl
      intro i _
      rw [show s+(i+1) = s+1+i by omega,Nat.add_sub_add_right]
    rw [hx,← ih,add_zero,Nat.add_sub_add_right,Nat.sub_zero]
    ring

theorem multiplier_nn {F : ℕ → Ω → ℝ} {s d : ℕ} {Y : Ω}
    (h : ∀ i < d, 0 ≤ F (s+i) Y) : 0 ≤ multiplier F s d Y :=
  prod_nonneg fun i hi => add_nonneg zero_le_one (h i (mem_range.mp hi))

theorem multiplier_pair (F : ℕ → Ω → ℝ) (s d e : ℕ) (Y : Ω) :
    multiplier F s (d+e) Y = multiplier F s d Y * multiplier F (s+d) e Y := by
  simp only [multiplier,prod_range_add,add_assoc]

end

section

namespace Sway

variable {w n s d v : ℕ} {z : Floor n} {R : ℕ → ℝ} {C : ℝ}
  {F : ℕ → Score w n} {f : Draw w → ℝ}

def Cost (R : ℕ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ d, 1+(∑ i ∈ range d, R i)*C ≤ C

theorem forward (hC : Cost R C)
    (hF : ∀ i < d, Quote (s+i) R (F (s+i))) (hv : v ≤ s)
    (hf : ∀ x, 0 ≤ f x) (he : Behind s f) (z : Floor n) :
    uniform (fun Y => f Y * multiplier (fun j => fixAt v z (F j)) s d Y) ≤ C * uniform f := by
  induction d using Nat.strong_induction_on generalizing s f with
  | ind d ih =>
    have hui := uniform_nonneg hf
    let B := fun j => fixAt v z (F j)
    let H := fun i Y => f Y * B (s+i) Y
    have heq : (fun Y => f Y * multiplier B s d Y) = f +
        (fun Y => ∑ i ∈ range d, H i Y * multiplier B (s+i+1) (d-(i+1)) Y) := by
      ext Y
      simp only [expand_right B s d,Pi.add_apply,mul_add,mul_one,mul_sum,H,mul_assoc]
    rw [heq,map_add,uniform_sum (range d) (fun i Y => H i Y *
      multiplier B (s+i+1) (d-(i+1)) Y)]
    have hi : ∀ i < d, uniform (fun Y => H i Y * multiplier B (s+i+1) (d-(i+1)) Y)
        ≤ R i * (C*uniform f) := by
      intro i hi
      have ht := hF i hi
      have hu : ∀ q < d-(i+1), Quote (s+i+1+q) R (F (s+i+1+q)) := by
        intro q hq
        rw [show s+i+1+q = s+(i+1+q) by omega]
        exact hF _ (by omega)
      have hb : Behind (s+i+1) (H i) := by
        intro p hp Y u
        unfold H B
        rw [he p (by omega),ht.behind le_rfl (by omega : v ≤ s+i+1) p hp]
      apply (ih _ (by omega) hu (by omega) (fun Y => mul_nonneg (hf Y) (ht.nn Y _)) hb).trans
      have hd := ht.after hv (by omega) f z hf he
      rw [Nat.add_sub_cancel_left] at hd
      exact (mul_le_mul_of_nonneg_left hd hC.1).trans (le_of_eq (by ring))
    apply (add_le_add_right (sum_le_sum fun i h => hi i (mem_range.mp h)) _).trans
    rw [← sum_mul]
    nlinarith only [mul_le_mul_of_nonneg_right (hC.2 d) hui]

end Sway

end

section

namespace Sway

variable {w n s d v : ℕ} {z : Floor n} {R : ℕ → ℝ} {C : ℝ}
  {F : ℕ → Score w n} {f : Draw w → ℝ}

theorem backward (hC : Cost R C)
    (hF : ∀ i < d, Quote i R (F i)) (hv : d ≤ v) (hw : v ≤ w) (hn : w ≤ n)
    (hf : ∀ x, 0 ≤ f x) (he : Ahead d f) (z : Floor n) :
    uniform (fun Y => f Y * multiplier (fun j => fixAt v z (F j)) 0 d Y) ≤ C * uniform f := by
  induction d using Nat.strong_induction_on generalizing f with
  | ind d ih =>
    have hui := uniform_nonneg hf
    let B := fun j => fixAt v z (F j)
    let H := fun i Y => f Y * B i Y
    have heq : (fun Y => f Y * multiplier B 0 d Y) = f +
        (fun Y => ∑ i ∈ range d, H i Y * multiplier B 0 i Y) := by
      ext Y
      simp only [expand_left B 0 d,Pi.add_apply,mul_add,mul_one,mul_sum,H,mul_assoc,zero_add]
    rw [heq,map_add,uniform_sum (range d) (fun i Y => H i Y * multiplier B 0 i Y)]
    have hi : ∀ i < d, uniform (fun Y => H i Y * multiplier B 0 i Y)
        ≤ R (d-1-i) * (C*uniform f) := by
      intro i hi
      have ht := hF i hi
      have hb : Ahead i (H i) := by
        intro p hp Y u
        unfold H B
        rw [he p (by omega),ht.ahead le_rfl (by omega : i ≤ v) p hp]
      apply (ih i hi (fun j hj => hF j (by omega)) (by omega)
        (fun Y => mul_nonneg (hf Y) (ht.nn Y _)) hb).trans
      have hd := ht.prior hv hi hw hn f z hf he
      rw [show d-(i+1)=d-1-i by omega] at hd
      exact (mul_le_mul_of_nonneg_left hd hC.1).trans (le_of_eq (by ring))
    apply (add_le_add_right (sum_le_sum fun i h => hi i (mem_range.mp h)) _).trans
    rw [← sum_mul,sum_range_reflect R d]
    nlinarith only [mul_le_mul_of_nonneg_right (hC.2 d) hui]

theorem plain (hC : Cost R C) (hF : ∀ i < d, Quote i R (F i)) (z : Floor n) :
    uniform (multiplier (fun j Y => F j Y z) 0 d) ≤ C := by
  have h := forward (F := F) (d := d) hC
    (fun i hi => by rw [zero_add]; exact hF i hi) (le_refl 0)
    (fun _ => zero_le_one) (fun _ _ _ _ => rfl) z
  have he : (fun j => fixAt 0 z (F j)) = (fun j Y => F j Y z) := by
    funext j Y
    rw [fixAt,drift_zero,sub_zero]
  simpa only [he,sub_zero,one_mul,uniform_const,mul_one] using h

end Sway

end

section

namespace Sway

variable {w n s d v : ℕ} {z : Floor n} {R : ℕ → ℝ} {C : ℝ}
  {F : ℕ → Score w n} {f : Draw w → ℝ}

theorem pinned (hC : Cost R C) (hF : ∀ i < d, Quote i R (F i))
    (hv : v < d) (hw : v ≤ w) (hn : w ≤ n) {A : Score w n}
    (hA : Local v A) (h0 : ∀ Y z, 0 ≤ A Y z) {r : ℝ} (hr : ∀ Y z, 1 + F v Y z ≤ r)
    (z : Floor n) :
    uniform (fun Y => fixAt v z A Y * multiplier (fun j => fixAt v z (F j)) 0 d Y) ≤
      r*C^2 * uniform (fixAt v z A) := by
  let B := fun j => fixAt v z (F j)
  let f := fixAt v z A
  let H := fun Y => f Y * multiplier B 0 (v+1) Y
  have hf : ∀ Y, 0 ≤ H Y := by
    intro Y
    apply mul_nonneg (h0 Y _) (multiplier_nn ?_)
    intro i hi
    rw [zero_add]
    exact (hF i (by omega)).nn Y _
  have he : Behind (v+1) H := by
    intro p hp Y u
    unfold H f
    rw [hA.behind le_rfl (by omega : v ≤ v+1) p hp]
    congr 1
    apply prod_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    unfold B
    rw [zero_add,(hF i (by omega)).behind (by omega : i+1 ≤ v+1) (by omega : v ≤ v+1) p hp]
  have h := forward (F := F) (d := d-(v+1)) hC
    (fun i hi => hF (v+1+i) (by omega)) (Nat.le_succ v) hf he z
  have h' : 0 ≤ r := (add_nonneg zero_le_one ((hF v hv).nn (Classical.arbitrary _) z)).trans (hr _ _)
  have hh : uniform H ≤ r * uniform (fun Y => f Y * multiplier B 0 v Y) := by
    rw [← uniform_scale]
    apply uniform_mono
    intro Y
    have ha : 0 ≤ multiplier B 0 v Y := multiplier_nn (fun i hi => by
      rw [zero_add]; exact (hF i (by omega)).nn Y _)
    unfold H
    rw [multiplier,prod_range_succ,zero_add,← mul_assoc,mul_comm _ (1+_)]
    exact mul_le_mul_of_nonneg_right (hr Y _) (mul_nonneg (h0 Y _) ha)
  have hb := backward (F := F) hC (fun i hi => hF i (by omega)) (le_refl v)
    hw hn (fun Y => h0 Y _) (hA.ahead le_rfl le_rfl (z := z)) z
  change uniform (fun Y => f Y * multiplier B 0 v Y) ≤ C * uniform (fixAt v z A) at hb
  refine le_trans (le_of_eq ?_) (h.trans ((mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left hb h')) hC.1).trans (le_of_eq (by ring))))
  congr 1
  ext Y
  have hm := multiplier_pair B 0 (v+1) (d-(v+1)) Y
  rw [Nat.add_sub_of_le hv,zero_add] at hm
  change f Y * multiplier B 0 d Y = f Y * multiplier B 0 (v+1) Y * _
  rw [hm,mul_assoc]

end Sway

end

section

namespace Sway

variable {w n s d v : ℕ} {z : Floor n} {R : ℕ → ℝ} {C : ℝ}
  {F : ℕ → Score w n} {f : Draw w → ℝ}

theorem anchored [NeZero n] (hC : Cost R C) (hF : ∀ i < d, Quote i R (F i))
    (hv : v < d) (hw : v ≤ w) (hn : w ≤ n) {A : Score w n}
    (hA : Local v A) (h0 : ∀ Y z, 0 ≤ A Y z) {r : ℝ} (hr : ∀ Y z, 1 + F v Y z ≤ r) :
    uniform (fun Y => uniform fun z => A Y z * multiplier (fun j Y => F j Y z) 0 d Y) ≤
      r*C^2 * uniform (fun Y => uniform (A Y)) := by
  have he (H : Score w n) (Y : Draw w) :
      uniform (H Y) = uniform (fun z => H Y (z-drift n Y v)) := by
    simpa only [Equiv.subRight_apply] using (uniform_perm (H Y) (Equiv.subRight (drift n Y v))).symm
  let G : Score w n := fun Y z => A Y z * multiplier (fun j Y => F j Y z) 0 d Y
  have hg : ∀ Y, uniform (G Y) = uniform (fun z =>
      fixAt v z A Y * multiplier (fun j => fixAt v z (F j)) 0 d Y) := by
    intro Y
    rw [he G]
    rfl
  change uniform (fun Y => uniform (G Y)) ≤ _
  simp_rw [hg,he A]
  rw [uniform_exchange,uniform_exchange (fun Y z => A Y (z-drift n Y v)),← uniform_scale]
  exact uniform_mono fun z => pinned hC hF hv hw hn hA h0 hr z

end Sway

end

end BH

end
