module

public import BH.Coupling

/-!
# Unequal cells, routes and the periodic partition
-/

@[expose] public section
noncomputable section

/-!
## The joint alarm and toll law supplied by the inner films
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

abbrev Books (L n : ℕ) (ι : Type) (N : ℕ) := Family (Report L n ι) N

def reportZ (N : ℕ) (β : ℝ) := ∑ A : Books L n ι N, D.archive F β A

structure Certified (N : ℕ) (β : ℝ) : Prop extends D.Margins F N β where
  nonneg : ∀ A : Books L n ι N, 0 ≤ D.archive F β A
  lb : (1-1/10^8)*sectorZ L N g β ≤ D.reportZ F N β
  ub : D.reportZ F N β ≤ (1+1/10^8)*sectorZ L N g β

namespace Certified

variable {D F} {β : ℝ} (B : D.Certified F N β)

theorem pos (B : D.Certified F N β) : 0 < D.reportZ F N β :=
  lt_of_lt_of_le (mul_pos (by norm_num) (sector_pos _ _ _ _)) B.lb

def reports : Law (Books L n ι N) where
  pm a := D.archive F β a / D.reportZ F N β
  nn a := div_nonneg (B.nonneg a) B.pos.le
  mass := by rw [← sum_div]; exact div_self B.pos.ne'

theorem avg (f : Books L n ι N → ℝ) :
    B.reports.avg f = (∑ a, f a * D.archive F β a) / D.reportZ F N β := by
  simp only [reports,Law.avg,← mul_div_assoc,← sum_div]

theorem prob (E : Books L n ι N → Prop) :
    B.reports.prob E = chance (D.archive F β) E / D.reportZ F N β := by
  rw [Law.prob,B.avg,chance]
  simp only [ite_mul,one_mul,zero_mul]

end Certified

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

namespace Certified

variable {D F} {β : ℝ} (B : D.Certified F N β)

theorem rescale (B : D.Certified F N β) {x u v : ℝ} (hu : 4+u ≤ v)
    (hx : x ≤ 8*sectorZ L N g β*Real.exp u) : x / D.reportZ F N β ≤ Real.exp v := by
  apply (div_le_iff₀ B.pos).mpr
  have hh : 9 ≤ Real.exp 4 := by
    rw [show (4:ℝ)=1+1+1+1 by norm_num,Real.exp_add,Real.exp_add,Real.exp_add]
    have ht : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he := pow_le_pow_left₀ (by norm_num) ht 4
    linarith only [he]
  apply hx.trans
  rw [mul_comm (Real.exp v)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) B.pos.le)
  rw [Real.exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left hh B.pos.le,B.lb,sector_pos L N g β]

theorem sparse (I : Finset ι) (hs : Separated I D.addr (safetySize h)) :
    B.reports.prob (fun a => ∀ j ∈ I, D.depleted F (D.stubs F a) j) ≤
      Real.exp (-290*I.card) := by
  rcases I.eq_empty_or_nonempty with rfl|hi
  · simpa only [card_empty,Nat.cast_zero,mul_zero,Real.exp_zero] using B.reports.prob_one
      (fun a => ∀ j ∈ (∅ : Finset ι), D.depleted F (D.stubs F a) j)
  rw [B.prob]
  exact B.rescale (by linarith only [show (1:ℝ) ≤ I.card by exact_mod_cast hi.card_pos])
    (Margins.depleted_all D F B.toMargins hs hi)

theorem quiet (I : Finset ι) (hs : Separated I D.addr (safetySize h)) (s : Bool) :
    B.reports.avg (fun a => ∏ j ∈ I, F.inner.tax (D.addr j) (halfFilms s a)) ≤
      Real.exp (-3700*I.card) := by
  rcases I.eq_empty_or_nonempty with rfl|hi
  · simp [Law.const]
  rw [B.avg]
  exact B.rescale (by linarith only [show (1:ℝ) ≤ I.card by exact_mod_cast hi.card_pos])
    (Margins.tax_all D F B.toMargins hs hi s)

def climate : Roof.Climate (Books L n ι N) ι where
  p := B.reports
  far i j := ¬Zone (D.addr i) (safetySize h+safetySize h) (D.addr j)
  apart _ h := h fun j => by simp [safetySize,radius]
  bad j a := D.depleted F (D.stubs F a) j
  tax s j a := F.inner.tax (D.addr j) (halfFilms s a)
  nn _ _ _ := F.inner.tax_nn _ _
  sparse := B.sparse
  quiet := B.quiet

theorem outlay_eq (k : ι) (a : Books L n ι N) :
    D.outlay F k a = B.climate.toll k a := rfl

end Certified

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

theorem District.InRange.certified {κ : Type} [Fintype κ]
    {D : Board L h ι} {P : District L h κ} {F : Frame L n h g} {β : ℝ}
    (u : P.InRange D F N β) (ha : D.Margins F N β) :
    D.Certified F N β :=
  ⟨ha,u.nn,u.solvent.2.1,u.solvent.2.2⟩

end

end BH

end

/-!
## A physical partition and its board of single cells and adjacent pairs
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

abbrev Cell (m : ℕ) := Axis → ZMod m
abbrev Post (m : ℕ) := Cell m × Option Axis

def neighbor (m : ℕ) (j : Axis) : Cell m := Pi.single j 1

structure Mesh (L : ℕ) (h : ℝ) (m : ℕ) where
  line : Stripe (L+3) m
  thick : 5000 ≤ h
  size : 3200 ≤ m
  even : 8 ∣ m
  lower : 249/1000*h ≤ line.r
  upper : (line.r:ℝ) ≤ h/4

theorem mesh_exists (hh : 5000 ≤ h) (hs : 800*h ≤ L+3) :
    ∃ m, Nonempty (Mesh L h m) := by
  have hp : 0 < h := by linarith
  let m := 8*⌈((L:ℝ)+3)/(2*h)⌉₊
  have hl : 4*((L:ℝ)+3) ≤ (m:ℝ)*h := by
    have ha := (div_le_iff₀ (by positivity : (0:ℝ)<2*h)).mp (Nat.le_ceil ((L+3)/(2*h)))
    unfold m
    push_cast
    linarith
  have hu : (m:ℝ)*h ≤ 4*((L:ℝ)+3)+8*h := by
    have ha := (lt_div_iff₀ (by positivity : (0:ℝ)<2*h)).mp
      (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (L+3)/(2*h))))
    unfold m
    push_cast
    linarith
  have hm : 3200 ≤ (m:ℝ) := by
    apply le_of_mul_le_mul_right _ hp
    linarith
  have hv : (m:ℝ)*(249/1000*h+1) ≤ L+3 := by
    linarith only [hu,hm,hh,mul_nonneg (sub_nonneg.mpr hm)
      (show 0 ≤ h-5000 by linarith)]
  have ho : m ≤ L+3 := by
    have : (m:ℝ) ≤ L+3 := le_trans (le_mul_of_one_le_right (by positivity)
      (by linarith only [hh])) hv
    exact_mod_cast this
  let P : Stripe (L+3) m := ⟨ho⟩
  have hx : (0:ℝ) < m := by linarith
  have hm' : 0 < m := by exact_mod_cast hx
  have h₁ : (P.r:ℝ)*m ≤ L+3 := by exact_mod_cast Nat.div_mul_le_self (L+3) m
  have h₂ : (L:ℝ)+3 < (P.r:ℝ)*m+m := by exact_mod_cast (Nat.lt_div_mul_add (a := L+3) hm')
  refine ⟨m,⟨⟨P,hh,by exact_mod_cast hm,dvd_mul_right _ _,?_,?_⟩⟩⟩
  · apply le_of_mul_le_mul_right _ hx
    linarith only [h₂,hv]
  apply le_of_mul_le_mul_right _ hx
  linarith only [h₁,hl]

end

section

structure Blocks (m b : ℕ) where
  line : Stripe m b
  low : 264 ≤ line.r
  high : line.r ≤ 308
  size : 12 ≤ b
  even : Even b

theorem blocks_exist {m : ℕ} (hm : 3200 ≤ m) :
    ∃ b, Nonempty (Blocks m b) := by
  let b := 2*(m/528)
  have hb : 12 ≤ b := by unfold b;omega
  have hl : 264*b ≤ m := by unfold b;omega
  have hu : m < 308*b := by unfold b;omega
  have hp : 0 < b := by omega
  exact ⟨b,⟨⟨⟨by omega⟩,(Nat.le_div_iff_mul_le hp).mpr hl,
    Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp).mpr hu),hb,⟨m/528,by unfold b;omega⟩⟩⟩⟩

namespace Blocks

variable {m b : ℕ} (Q : Blocks m b)

def height (_Q : Blocks m b) := m/1800+1

theorem height_gt : 0 < Q.height := Nat.succ_pos _

theorem height_le : b ≤ 16*Q.height := by
  have hl := (Nat.le_div_iff_mul_le (show 0 < b by have := Q.size;omega)).mp Q.low
  unfold height
  omega

end Blocks

end

section

open Roof

namespace Mesh

variable {h : ℝ} {m : ℕ} [NeZero m] (P : Mesh L h m)

omit [NeZero m] in
theorem pos (P : Mesh L h m) : 0 < h := by
  have := P.thick
  linarith

omit [NeZero m] in
theorem rlarge : 1240 ≤ P.line.r := by
  exact_mod_cast (show (1240:ℝ) ≤ P.line.r by linarith only [P.lower,P.thick])

def atCell (z : Site L) : Cell m := fun j => P.line.which (z j)

def base (x : Cell m) : Site L := fun j => P.line.start (x j)

def parcel {K : Type} (f : Site L → K) (x : K) := univ.filter (fun z => f z = x)

def tiles (x : Cell m) := parcel P.atCell x

theorem count (x : Cell m) :
    (P.tiles x).card = ∏ j, P.line.width (x j) := by
  have hs : P.tiles x = Fintype.piFinset
      (fun j => univ.filter (fun z => P.line.which z = x j)) := by
    ext z
    simp only [tiles,parcel,mem_filter,mem_univ,true_and,Fintype.mem_piFinset,atCell,funext_iff]
  simp only [hs,Fintype.card_piFinset,P.line.card_which]

theorem range_tiles (x : Cell m) :
    P.line.r^3 ≤ (P.tiles x).card ∧ (P.tiles x).card ≤ (P.line.r+1)^3 := by
  rw [P.count]
  have he : Fintype.card Axis = 3 := rfl
  constructor
  · simpa only [prod_const,card_univ,he] using Finset.prod_le_prod (s := univ)
      (fun j _ => (P.line.widths (x j)).1)
  simpa only [prod_const,card_univ,he] using Finset.prod_le_prod (s := univ)
    (fun j _ => (P.line.widths (x j)).2)

def district : District L h (Cell m) where
  r := P.line.r
  lower := P.lower
  upper := P.upper
  fits := Nat.div_le_self _ _
  which := P.atCell
  start := P.base
  contains x z hz := by
    funext j
    exact P.line.mem_of_size ((mem_filter.mp hz).2 j)
  small x := (P.range_tiles x).2

omit [NeZero m] in
theorem mem_tiles {z : Site L} {x : Cell m} :
    z ∈ P.tiles x ↔ P.atCell z = x := by simp [tiles,parcel]

theorem at_base (x : Cell m) : P.atCell (P.base x) = x := by
  funext j
  exact P.line.in_start _

end Mesh

end

section

def home {m : ℕ} (x : Cell m) : Post m := (x,none)

def linkAt {m : ℕ} (x : Cell m) (j : Axis) : Post m := (x,some j)

theorem home_inj {m : ℕ} : Function.Injective (@home m) :=
  fun _ _ h => congrArg Prod.fst h

theorem linkAt_inj {m : ℕ} (j : Axis) : Function.Injective (fun x : Cell m => linkAt x j) :=
  fun _ _ h => congrArg Prod.fst h

theorem cell_move {m : ℕ} (x : Cell m) (j k : Axis) :
    (x+neighbor m j) k = if k = j then x k+1 else x k := by
  by_cases h : k = j <;> simp [neighbor,h]

namespace Mesh

variable {h : ℝ} {m : ℕ} [NeZero m] (P : Mesh L h m)

omit [NeZero m] in
theorem distinct (P : Mesh L h m) (x : Cell m) (j : Axis) : x ≠ x+neighbor m j := by
  have : Fact (1 < m) := ⟨by have := P.size;omega⟩
  intro he
  have ht := congrFun he j
  rw [cell_move,ite_eq_left rfl] at ht
  exact one_ne_zero (show (1:ZMod m) = 0 from add_left_cancel (ht.symm.trans (add_zero _).symm))

omit [NeZero m] in
theorem disjoint {x y : Cell m} (hy : x ≠ y) : Disjoint (P.tiles x) (P.tiles y) :=
  disjoint_left.mpr fun _ hx hy' => hy ((P.mem_tiles.mp hx).symm.trans (P.mem_tiles.mp hy'))

def domain (k : Post m) := match k.2 with
  | none => P.tiles k.1
  | some j => P.tiles k.1 ∪ P.tiles (k.1 + neighbor m j)

omit [NeZero m] in
theorem linkAt_size (x : Cell m) (j : Axis) : (P.domain (linkAt x j)).card =
    (P.tiles x).card + (P.tiles (x+neighbor m j)).card :=
  card_union_of_disjoint (P.disjoint (P.distinct x j))

def shift (k : Post m) (j : Axis) :=
  if k.2 = some j then P.line.width (k.1 j) else P.line.r/2

def center (k : Post m) : Site L :=
  fun j => P.base k.1 j + P.shift k j

omit [NeZero m] in
theorem shift_range (k : Post m) (j : Axis) :
    P.line.r/2 ≤ P.shift k j ∧ P.shift k j ≤ P.line.r+1 := by
  unfold shift
  have := P.line.widths (k.1 j)
  split <;> omega

omit [NeZero m] in
theorem both {k : Post m} {z : Site L} (hz : z ∈ P.domain k) :
    z ∈ P.tiles k.1 ∨ ∃ j, k.2 = some j ∧ z ∈ P.tiles (k.1 + neighbor m j) := by
  unfold domain at hz
  split at hz
  · exact Or.inl hz
  next j hj =>
    exact (mem_union.mp hz).imp_right (fun h => ⟨j,hj,h⟩)

end Mesh

end

section

open Roof

namespace Mesh

variable {h : ℝ} {m : ℕ} [NeZero m] (P : Mesh L h m)

theorem tile_pos {x : Cell m} {z : Site L} (hz : z ∈ P.tiles x) (j : Axis) :
    z j = P.line.start (x j)+P.line.offset (z j) ∧
      P.line.offset (z j) < P.line.width (x j) := by
  have he : P.line.which (z j) = x j := congrFun (P.mem_tiles.mp hz) j
  rw [← he]
  exact (P.line.locate _).symm

def reach (k : Post m) (j : Axis) :=
  if k.2 = some j then P.line.r+1 else (P.line.r+1)/2

theorem in_view {k : Post m} {z : Site L} (hz : z ∈ P.domain k) (j : Axis) :
    Near (P.reach k j) (P.center k j) (z j) := by
  have hu := P.shift_range k j
  have hv := P.line.widths (k.1 j)
  have hw : z j = P.base k.1 j + P.line.offset (z j) ∧
        P.line.offset (z j) < P.line.width (k.1 j) ∨
      k.2 = some j ∧ z j = P.center k j + P.line.offset (z j) ∧
        P.line.offset (z j) ≤ P.line.r := by
    rcases P.both hz with h|⟨l,he,h⟩
    · exact Or.inl (P.tile_pos h j)
    obtain ⟨hp,hq⟩ := P.tile_pos h j
    rw [cell_move] at hp hq
    by_cases hj : j = l
    · subst l
      rw [ite_eq_left rfl,P.line.next_start] at hp
      rw [ite_eq_left rfl] at hq
      refine Or.inr ⟨he,?_,?_⟩
      · simpa only [center,base,shift,he,ite_true] using hp
      have := P.line.widths (k.1 j+1)
      omega
    rw [ite_eq_right hj] at hp hq
    exact Or.inl ⟨hp,hq⟩
  rcases hw with ⟨hp,hq⟩|⟨he,hp,hq⟩
  · refine ⟨(P.line.offset (z j):ℤ)-P.shift k j,?_,?_⟩
    · rw [abs_le,reach,shift]
      split <;> omega
    rw [center,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    exact hp.trans (by abel)
  refine ⟨P.line.offset (z j),?_,?_⟩
  · rw [abs_of_nonneg (by positivity),reach,ite_eq_left he]
    omega
  rw [Int.cast_natCast]
  exact hp

end Mesh

end

section

open Roof

namespace Mesh

variable {h : ℝ} {m : ℕ} [NeZero m] (P : Mesh L h m)

theorem component_view {k : Post m} {z : Site L} (hz : z ∈ P.domain k) (j : Axis) :
    |point h (z-P.center k) j| ≤ if k.2 = some j then 251/1000 else 126/1000 := by
  have hh : radius ((z-P.center k) j) ≤ P.reach k j := near_iff.mp (P.in_view hz j)
  rw [point,abs_component P.pos,div_le_iff₀ P.pos]
  apply le_trans (Nat.cast_le.mpr hh)
  rw [reach]
  split
  · push_cast;linarith only [P.thick,P.upper]
  have he : 2*(((P.line.r+1)/2:ℕ):ℝ) ≤ P.line.r+1 := by
    exact_mod_cast (show 2*((P.line.r+1)/2) ≤ P.line.r+1 by omega)
  linarith only [he,P.thick,P.upper]

theorem round_view {k : Post m} {z : Site L} (hz : z ∈ P.domain k) :
    sizeSq (point h (z-P.center k)) ≤ if k.2 = none then 48/1000 else 96/1000 := by
  let f (j : Axis) := (126/1000:ℝ)^2 + if k.2 = some j then 48/1000 else 0
  have h (j) : (point h (z-P.center k) j)^2 ≤ f j := by
    rw [← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) (P.component_view hz j) 2).trans
    unfold f
    split <;> norm_num
  apply (sum_le_sum (s := univ) fun j _ => h j).trans
  simp only [f,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  cases k.2 with
  | none => norm_num [Axis]
  | some l => norm_num [Axis]

theorem area_size (x : Cell m) : 154/10000*h^3 ≤ (P.tiles x).card := by
  have hn := pow_le_pow_left₀ (by have := P.pos;positivity) P.lower 3
  refine le_trans ?_ (show (P.line.r:ℝ)^3 ≤ (P.tiles x).card by exact_mod_cast (P.range_tiles x).1)
  rw [mul_pow] at hn
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (154/10000:ℝ) ≤ (249/1000)^3)
    (pow_nonneg P.pos.le 3)) hn

def pay (k : Post m) : ℝ := if k.2 = none then 195/10000 else 11/1000

theorem area_pay (k : Post m) :
    15/1000*h^3 ≤ (P.domain k).card ∧ 3/10000*h^3 ≤ pay k * (P.domain k).card := by
  obtain ⟨x,_|j⟩ := k
  · change _ ≤ ((P.tiles x).card:ℝ) ∧ _ ≤ 195/10000*((P.tiles x).card:ℝ)
    constructor <;> linarith only [P.area_size x,pow_pos P.pos 3]
  · change _ ≤ ((P.domain (linkAt x j)).card:ℝ) ∧
      _ ≤ 11/1000*((P.domain (linkAt x j)).card:ℝ)
    rw [P.linkAt_size,Nat.cast_add]
    constructor <;> linarith only [P.area_size x,P.area_size (x+neighbor m j),pow_pos P.pos 3]

end Mesh

end

section

open Roof

namespace Mesh

variable {h : ℝ} {m : ℕ} [NeZero m] (P : Mesh L h m)

def plot (k : Post m) : Plot L h where
  center := P.center k
  area := P.domain k
  rate := pay k
  rate_nn := by unfold pay; split <;> norm_num
  size := (P.area_pay k).1
  enough := (P.area_pay k).2
  inside z hz j := (P.component_view hz j).trans (by split <;> norm_num)
  price z hz := by
    have hh := P.round_view hz
    unfold pay
    by_cases e : k.2 = none <;> simp only [e,ite_true,ite_false] at hh ⊢
    · exact self_rate hh
    · exact pair_rate hh

def incident (x : Cell m) : Finset (Post m) :=
  insert (home x) ((univ.image (linkAt x)) ∪
    univ.image (fun j => linkAt (x - neighbor m j) j))

omit [NeZero m] in
theorem incident_size (x : Cell m) : (incident x).card ≤ 7 := by
  have hh : (univ : Finset Axis).card = 3 := by simp [Axis]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans_eq hh) (card_image_le.trans_eq hh))) 1)

omit [NeZero m] in
theorem incident_of_mem {z : Site L} {k : Post m} (hz : z ∈ P.domain k) :
    k ∈ incident (P.atCell z) := by
  rcases P.both hz with hz|⟨j,he,hz⟩
  · rw [P.mem_tiles.mp hz]
    obtain ⟨x,_|j⟩ := k
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_union.mpr (Or.inl (mem_image_of_mem (linkAt x) (mem_univ j))))
  rw [P.mem_tiles.mp hz]
  refine mem_insert_of_mem (mem_union.mpr (Or.inr (mem_image.mpr ⟨j,mem_univ _,?_⟩)))
  rw [add_sub_cancel_right]
  exact Prod.ext rfl he.symm

def board : Board L h (Post m) where
  target := P.plot
  spread _z := (card_le_card (fun _ hk => P.incident_of_mem (mem_filter.mp hk).2)).trans
    (incident_size _)

theorem principal : P.district.Principal P.board home where
  filled _z := P.mem_tiles.mpr rfl
  rate _ := rfl

theorem large (x : Cell m) (j : Axis) : (P.board.target (linkAt x j)).Large := by
  refine ⟨?_,rfl⟩
  change _ ≤ ((P.domain (linkAt x j)).card:ℝ)
  rw [P.linkAt_size,Nat.cast_add]
  linarith only [P.area_size x,P.area_size (x+neighbor m j),pow_pos P.pos 3]

theorem round : P.board.Round := by
  intro k z hz
  exact (P.round_view (k := k) (z := z) hz).trans (by split <;> norm_num)

end Mesh

end

section

open Roof

namespace Mesh

variable {h : ℝ} {m : ℕ} [NeZero m] (P : Mesh L h m)

omit [NeZero m] in
theorem starts {x y : Post m} {D : ℕ} (z : Zone (P.center x) D (P.center y)) (j : Axis) :
    Near (D+P.line.r/2+2) (P.line.start (x.1 j)) (P.line.start (y.1 j)) := by
  have hn : Near D (P.center x j) (P.center y j) :=
    ((near_iff (i := P.center y j) (j := P.center x j)).mpr (z j).le).rev
  obtain ⟨a,ha,he⟩ := hn
  refine ⟨a+(P.shift x j:ℤ)-P.shift y j,?_,?_⟩
  · have := P.shift_range x j
    have := P.shift_range y j
    rw [abs_le] at ha ⊢
    omega
  rw [center,center,base,base] at he
  rw [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_natCast]
  calc
    _ = P.line.start (y.1 j) + P.shift y j - P.shift y j := by abel
    _ = _ := by rw [he];abel

theorem touch {x y : Post m} (ht : P.board.Touch x y) (j : Axis) :
    Near 36 (x.1 j) (y.1 j) := by
  apply P.line.start_close _ (P.starts (D := Board.closeSize h+Board.closeSize h) ht j)
  have hc : (Board.closeSize h:ℝ) < 437/100*h+1 :=
    Nat.ceil_lt_add_one (by have := P.pos; positivity)
  have hh : (Board.closeSize h:ℝ)*2+2 < 36*P.line.r := by
    linarith only [hc,P.lower,P.thick]
  have : Board.closeSize h*2+2 < 36*P.line.r := by exact_mod_cast hh
  omega

theorem remote {x y : Post m} {j : Axis} (ht : ¬Near 257 (x.1 j) (y.1 j)) :
    ¬Zone (P.board.addr x) (safetySize h+safetySize h) (P.board.addr y) := by
  intro hz
  apply ht
  apply P.line.start_close _ (P.starts (D := safetySize h+safetySize h) hz j)
  have hc : (safetySize h:ℝ) < 32*h+2 := by
    unfold safetySize
    push_cast
    linarith only [Nat.ceil_lt_add_one (by have := P.pos; positivity : 0 ≤ 32*h)]
  have hh : (safetySize h:ℝ)*4+4 < 515*P.line.r := by
    linarith only [hc,P.lower,P.thick]
  have : safetySize h*4+4 < 515*P.line.r := by exact_mod_cast hh
  omega

end Mesh

end

section

open Roof

namespace Mesh

variable {h : ℝ} {m : ℕ} [NeZero m] (P : Mesh L h m)

theorem area_ratio (x y : Cell m) :
    ((P.tiles x).card:ℝ) ≤ 10025/10000 * (P.tiles y).card := by
  have hx : ((P.tiles x).card:ℝ) ≤ ((P.line.r:ℝ)+1)^3 := by
    exact_mod_cast (P.range_tiles x).2
  have hr : (1240:ℝ) ≤ P.line.r := by exact_mod_cast P.rlarge
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ (P.line.r:ℝ)+1)
    (show (P.line.r:ℝ)+1 ≤ 1241/1240*P.line.r by linarith only [hr]) 3
  rw [mul_pow] at h₁
  have hy : (P.line.r:ℝ)^3 ≤ (P.tiles y).card := by exact_mod_cast (P.range_tiles y).1
  exact (hx.trans h₁).trans (mul_le_mul (by norm_num) hy (by positivity) (by norm_num))

theorem sockets (x : Cell m) (j : Axis) :
    P.board.socket (linkAt x j) (home x) ∧
      P.board.socket (linkAt x j) (home (x+neighbor m j)) := by
  let y := x+neighbor m j
  change ((P.tiles x ⊆ _ ∧ ((P.domain (linkAt x j)).card:ℝ) ≤ 201/100*(P.tiles x).card) ∧
    (P.tiles y ⊆ _ ∧ ((P.domain (linkAt x j)).card:ℝ) ≤ 201/100*(P.tiles y).card))
  rw [P.linkAt_size,Nat.cast_add]
  have hy := P.area_ratio x (x+neighbor m j)
  have hx := P.area_ratio (x+neighbor m j) x
  exact ⟨⟨subset_union_left,by linarith only [hx,Nat.cast_nonneg (α := ℝ) (P.tiles x).card]⟩,
    ⟨subset_union_right,by unfold y;linarith only [hy,Nat.cast_nonneg (α := ℝ) (P.tiles (x+neighbor m j)).card]⟩⟩

theorem linked {x : Cell m} {j : Axis} {S : Finset (Post m)}
    (h : linkAt x j ∈ S) : P.board.Link S (home x) (home (x+neighbor m j)) :=
  ⟨_,h,P.sockets _ _⟩

end Mesh

end

end BH

end

/-!
## Oriented slices of a path with signed transverse steps
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

def put (σ : Equiv.Perm Axis) (t : ZMod m) (z : Floor m) : Cell m :=
  fun j => ![t,z 0,z 1] (σ.symm j)
def side (σ : Equiv.Perm Axis) (x : Cell m) : Floor m := ![x (σ 1),x (σ 2)]
def axis (σ : Equiv.Perm Axis) (x : Cell m) := x (σ 0)

@[simp] theorem put_0 (t : ZMod m) (z : Floor m) : put σ t z (σ 0) = t := by simp [put]
@[simp] theorem put_1 (t : ZMod m) (z : Floor m) : put σ t z (σ 1) = z 0 := by simp [put]
@[simp] theorem put_2 (t : ZMod m) (z : Floor m) : put σ t z (σ 2) = z 1 := by simp [put]
@[simp] theorem side_0 (x : Cell m) : side σ x 0 = x (σ 1) := rfl
@[simp] theorem side_1 (x : Cell m) : side σ x 1 = x (σ 2) := rfl
@[simp] theorem axis_put (t : ZMod m) (z : Floor m) : axis σ (put σ t z) = t := put_0 _ _

theorem ext_cell (σ : Equiv.Perm Axis) {x y : Cell m}
    (h0 : x (σ 0) = y (σ 0)) (h1 : x (σ 1) = y (σ 1)) (h2 : x (σ 2) = y (σ 2)) :
    x = y := by
  funext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  fin_cases i
  · exact h0
  · exact h1
  exact h2

@[simp] theorem put_side (σ : Equiv.Perm Axis) (x : Cell m) :
    put σ (axis σ x) (side σ x) = x := ext_cell σ (put_0 _ _) (put_1 _ _) (put_2 _ _)

@[simp] theorem side_put (σ : Equiv.Perm Axis) (t : ZMod m) (z : Floor m) :
    side σ (put σ t z) = z := by
  funext i
  fin_cases i
  · exact put_1 _ _
  exact put_2 _ _

def layout (m : ℕ) (σ : Equiv.Perm Axis) : ZMod m × Floor m ≃ Cell m where
  toFun p := put σ p.1 p.2
  invFun x := (axis σ x,side σ x)
  left_inv p := by simp
  right_inv x := put_side _ _

theorem put_add (σ : Equiv.Perm Axis) (t u : ZMod m) (z w : Floor m) :
    put σ (t+u) (z+w) = put σ t z + put σ u w := by
  apply ext_cell σ <;> simp

theorem side_add (σ : Equiv.Perm Axis) (x y : Cell m) :
    side σ (x+y) = side σ x + side σ y := by
  funext a; fin_cases a <;> rfl

theorem forward (σ : Equiv.Perm Axis) (t : ZMod m) (z : Floor m) :
    put σ t z + neighbor m (σ 0) = put σ (t+1) z := by
  apply ext_cell σ <;> simp [neighbor]

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

def arc (x y : ZMod m) : Finset (ZMod m) :=
  let d := (y-x).valMinAbs
  (range d.natAbs).image (fun i : ℕ => (if 0 ≤ d then x else y)+i)

variable [NeZero m] {x y : ZMod m}

omit [NeZero m] in
theorem forward_inj (x : ZMod m) {n : ℕ} (hn : n ≤ m) :
    Set.InjOn (fun i : ℕ => x+(i:ZMod m)) (range n) := by
  intro i hi j hj h
  have hh := congrArg ZMod.val (show (i:ZMod m) = j from add_left_cancel h)
  rwa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hn),
    ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hn)] at hh

theorem arc_size (x y : ZMod m) : (arc x y).card = (y-x).valMinAbs.natAbs := by
  unfold arc
  rw [card_image_of_injOn (forward_inj _ ((ZMod.natAbs_valMinAbs_le _).trans
    (Nat.div_le_self _ _))),card_range]

omit [NeZero m] in
theorem arc_pos (h : 0 ≤ (y-x).valMinAbs) :
    x + (((y-x).valMinAbs.natAbs:ℕ):ZMod m) = y := by
  have hh := congrArg (Int.cast (R := ZMod m)) (Int.natCast_natAbs (y-x).valMinAbs)
  rw [abs_of_nonneg h,Int.cast_natCast,ZMod.coe_valMinAbs] at hh
  rw [hh,add_sub_cancel]

omit [NeZero m] in
theorem arc_neg (h : ¬0 ≤ (y-x).valMinAbs) :
    y + (((y-x).valMinAbs.natAbs:ℕ):ZMod m) = x := by
  have hh := congrArg (Int.cast (R := ZMod m)) (Int.natCast_natAbs (y-x).valMinAbs)
  rw [abs_of_neg (lt_of_not_ge h),Int.cast_natCast,Int.cast_neg,ZMod.coe_valMinAbs] at hh
  rw [hh];abel

omit [NeZero m] in
theorem arc_near {i : ZMod m} (hi : i ∈ arc x y) : Near (y-x).valMinAbs.natAbs x i := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  have h := mem_range.mp hk
  by_cases e : 0 ≤ (y-x).valMinAbs
  · exact ⟨k,by rw [abs_of_nonneg (by positivity)];omega,by simp [e]⟩
  refine ⟨(k:ℤ)-(y-x).valMinAbs.natAbs,by rw [abs_le];omega,?_⟩
  rw [ite_eq_right e,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  conv_rhs => lhs;rw [← arc_neg e]
  abel

omit [NeZero m] in
theorem arc_add (x y z : ZMod m) :
    arc (x+z) (y+z) = (arc x y).image (fun t => t+z) := by
  simp only [arc,add_sub_add_right_eq_sub,image_image,Function.comp_def]
  refine image_congr fun i _ => ?_
  split <;> abel

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable {x y : ZMod m}

theorem arc_chain (p : ZMod m → Prop) (h : ∀ t ∈ arc x y, p t ↔ p (t+1)) :
    (p x ↔ p y) ∧ ∀ t ∈ arc x y, p x ↔ p t := by
  let u := if 0 ≤ (y-x).valMinAbs then x else y
  let d := (y-x).valMinAbs.natAbs
  have hp (i : ℕ) (hi : i ≤ d) : p u ↔ p (u+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact (ih (by omega)).trans (h _ (mem_image_of_mem (fun i : ℕ => u+i) (mem_range.mpr hi)))
  have he : (p x ↔ p u) ∧ (p x ↔ p y) := by
    have ht := hp d le_rfl
    by_cases hn : 0 ≤ (y-x).valMinAbs
    · unfold u d at *
      rw [ite_eq_left hn,arc_pos hn] at ht
      exact ⟨by simp [hn],ht⟩
    unfold u d at *
    rw [ite_eq_right hn,arc_neg hn] at ht
    exact ⟨by simpa [hn] using ht.symm,ht.symm⟩
  refine ⟨he.2,?_⟩
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  exact he.1.trans (hp i (mem_range.mp hi).le)

def slope (x y : ZMod m) : ℝ := if 0 ≤ (y-x).valMinAbs then 1 else -1

theorem arc_sum [NeZero m] (x y : ZMod m) (f : ZMod m → ℝ) :
    slope x y * (∑ t ∈ arc x y, (f (t+1) - f t)) = f y - f x := by
  let d := (y-x).valMinAbs.natAbs
  have hd : d ≤ m := (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _)
  have hu (u : ZMod m) : (∑ t ∈ (range d).image (fun i : ℕ => u+i), (f (t+1)-f t)) =
      f (u+d) - f u := by
    rw [sum_image (forward_inj _ hd)]
    simpa only [Nat.cast_succ,← add_assoc,Nat.cast_zero,add_zero] using
      (sum_range_sub (fun i => f (u+i)) d)
  unfold arc slope
  dsimp only
  split
  next h => rw [hu,one_mul,arc_pos h]
  next h => rw [hu,arc_neg h];ring

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

def offset (σ : Equiv.Perm Axis) (t : ZMod m) (a b : ZMod m) := put σ t ![a,b]

def swing (σ : Equiv.Perm Axis) (t : ZMod m) (x y : Floor m) (d : Axis) :
    Finset (Post m) :=
  ![{linkAt (put σ t y) (σ 0)},
    (arc (x 0) (y 0)).image (fun a => linkAt (offset σ t a (x 1)) (σ 1)),
    (arc (x 1) (y 1)).image (fun a => linkAt (offset σ t (y 0) a) (σ 2))] d

def swingDir (x y : Floor m) (d : Axis) : ℝ := ![1,slope (x 0) (y 0),slope (x 1) (y 1)] d

def slice (σ : Equiv.Perm Axis) (t : ZMod m) (x y : Floor m) : Finset (Post m) :=
  univ.biUnion (swing σ t x y)

def costs (x y : Floor m) (d : Axis) :=
  ![1,(y 0-x 0).valMinAbs.natAbs,(y 1-x 1).valMinAbs.natAbs] d

theorem offset_one (σ : Equiv.Perm Axis) (t u v : ZMod m) :
    offset σ t u v + neighbor m (σ 1) = offset σ t (u+1) v := by
  apply ext_cell σ <;> simp [offset,neighbor]

theorem offset_two (σ : Equiv.Perm Axis) (t u v : ZMod m) :
    offset σ t u v + neighbor m (σ 2) = offset σ t u (v+1) := by
  apply ext_cell σ <;> simp [offset,neighbor]

theorem offset_val (σ : Equiv.Perm Axis) (t : ZMod m) (x : Floor m) :
    offset σ t (x 0) (x 1) = put σ t x := by
  apply ext_cell σ <;> simp [offset]

theorem swing_count [NeZero m] (σ : Equiv.Perm Axis) (t : ZMod m) (x y : Floor m) (d : Axis) :
    (swing σ t x y d).card ≤ costs x y d := by
  fin_cases d
  · exact card_singleton _ |>.le
  · exact card_image_le.trans_eq (arc_size (x 0) (y 0))
  exact card_image_le.trans_eq (arc_size (x 1) (y 1))

theorem ends_at {t : ZMod m} {x y : Floor m} {d : Axis} {p : Post m}
    (h : p ∈ swing σ t x y d) : axis σ p.1 = t ∧ p.2 = some (σ d) := by
  fin_cases d
  · obtain rfl := mem_singleton.mp h
    exact ⟨axis_put _ _,rfl⟩
  · obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact ⟨axis_put _ _,rfl⟩
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  exact ⟨axis_put _ _,rfl⟩

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable {t : ZMod m} {x y : Floor m} {p : Post m}

theorem in_slice {d : Axis} (h : p ∈ swing σ t x y d) : p ∈ slice σ t x y :=
  mem_biUnion.mpr ⟨d,mem_univ _,h⟩

theorem grounded (h : p ∈ slice σ t x y) : axis σ p.1 = t ∧ ∃ j, p.2 = some j := by
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp h
  exact ⟨(ends_at hd).1,_,(ends_at hd).2⟩

theorem lateral [NeZero m] (h : p ∈ slice σ t x y) (a : Fin 2) :
    Near (y a - x a).valMinAbs.natAbs (x a) (side σ p.1 a) := by
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp h
  fin_cases d
  · obtain rfl := mem_singleton.mp hd
    simp only [linkAt,side_put,near_iff,le_refl]
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    simp only [linkAt,offset,side_put]
    fin_cases a
    · exact arc_near hu
    exact near_self _ _
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
  simp only [linkAt,offset,side_put]
  fin_cases a
  · exact near_iff.mpr le_rfl
  exact arc_near hu

theorem slice_size [NeZero m] (σ : Equiv.Perm Axis) (t : ZMod m) (x y : Floor m) :
    (slice σ t x y).card ≤
      1 + (y 0 - x 0).valMinAbs.natAbs + (y 1-x 1).valMinAbs.natAbs := by
  apply card_biUnion_le.trans
  apply (sum_le_sum fun d _ => swing_count σ t x y d).trans
  simp [Axis,Fin.sum_univ_succ,costs,add_assoc]

theorem only_long (σ : Equiv.Perm Axis) (t : ZMod m) (x y : Floor m) :
    linkAt (put σ t y) (σ 0) ∈ slice σ t x y :=
  in_slice (d := 0) (mem_singleton_self _)

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

def move (x : Cell m) (p : Post m) : Post m := (p.1+x,p.2)

theorem move_inj (p : Post m) : Function.Injective (fun x : Cell m => move x p) :=
  fun x y h => add_left_cancel (congrArg Prod.fst h : p.1+x = p.1+y)

theorem move_one (x : Cell m) : Function.Injective (move x) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  exact Prod.ext (add_right_cancel (congrArg Prod.fst h : a+x = b+x)) (show u = v from congrArg Prod.snd h)

theorem offset_addition (σ : Equiv.Perm Axis) (t u a b : ZMod m) (z : Floor m) :
    offset σ (t+u) (a+z 0) (b+z 1) = offset σ t a b + put σ u z := by
  apply ext_cell σ <;> simp [offset]

theorem swing_add (σ : Equiv.Perm Axis) (t u : ZMod m) (x y z : Floor m) (d : Axis) :
    swing σ (t+u) (x+z) (y+z) d =
      (swing σ t x y d).image (move (put σ u z)) := by
  fin_cases d
  · exact (congrArg (fun q => ({linkAt q (σ 0)} : Finset (Post m))) (put_add σ t u y z)).trans
      (image_singleton _ _).symm
  · simp [swing,linkAt]
    simp only [arc_add,image_image,Function.comp_def,offset_addition,move]
  · simp [swing,linkAt]
    simp only [arc_add,image_image,Function.comp_def,offset_addition,move]

theorem slice_add (σ : Equiv.Perm Axis) (t u : ZMod m) (x y z : Floor m) :
    slice σ (t+u) (x+z) (y+z) =
      (slice σ t x y).image (move (put σ u z)) := by
  rw [slice,slice,biUnion_image]
  exact biUnion_congr rfl fun d _ => swing_add _ _ _ _ _ _ _

theorem dir_add (x y z : Floor m) (d : Axis) :
    swingDir (x+z) (y+z) d = swingDir x y d := by
  simp only [swingDir,slope,Pi.add_apply,add_sub_add_right_eq_sub]

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable {t : ZMod m} {x y : Floor m}

theorem slice_chain (p : Cell m → Prop)
    (h : ∀ u j, linkAt u j ∈ slice σ t x y → (p u ↔ p (u + neighbor m j))) :
    (p (put σ t x) ↔ p (put σ (t+1) y)) ∧
      ∀ k ∈ slice σ t x y, p (put σ t x) ↔ p k.1 := by
  have h0 := h _ _ (only_long σ t x y)
  rw [forward] at h0
  have h1 := arc_chain (x := x 0) (y := y 0) (fun a => p (offset σ t a (x 1))) (by
    intro a ha
    rw [← offset_one]
    exact h _ _ (in_slice (d := 1) (mem_image_of_mem
      (fun a => linkAt (offset σ t a (x 1)) (σ 1)) ha)))
  have h2 := arc_chain (x := x 1) (y := y 1) (fun a => p (offset σ t (y 0) a)) (by
    intro a ha
    rw [← offset_two]
    exact h _ _ (in_slice (d := 2) (mem_image_of_mem
      (fun a => linkAt (offset σ t (y 0) a) (σ 2)) ha)))
  rw [offset_val] at h1
  rw [offset_val] at h2
  refine ⟨h1.1.trans (h2.1.trans h0),?_⟩
  intro k hk
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp hk
  fin_cases d
  · obtain rfl := mem_singleton.mp hd
    exact h1.1.trans h2.1
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    exact h1.2 a ha
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  exact h1.1.trans (h2.2 a ha)

theorem slice_sum [NeZero m] (σ : Equiv.Perm Axis) (t : ZMod m) (x y : Floor m)
    (f : Cell m → ℝ) :
    (∑ d : Axis, swingDir x y d * ∑ k ∈ swing σ t x y d,
        (f (k.1+neighbor m (σ d))-f k.1)) = f (put σ (t+1) y)-f (put σ t x) := by
  have hi : Function.Injective (fun a => linkAt (offset σ t a (x 1)) (σ 1)) := by
    intro a b h
    have ht := congrArg (fun k : Post m => k.1 (σ 1)) h
    simpa [linkAt,offset] using ht
  have hj : Function.Injective (fun a => linkAt (offset σ t (y 0) a) (σ 2)) := by
    intro a b h
    have ht := congrArg (fun k : Post m => k.1 (σ 2)) h
    simpa [linkAt,offset] using ht
  have hx := arc_sum (x 0) (y 0) (fun a => f (offset σ t a (x 1)))
  have hy := arc_sum (x 1) (y 1) (fun a => f (offset σ t (y 0) a))
  rw [offset_val] at hx hy
  rw [Fin.sum_univ_three]
  change 1 * (∑ k ∈ ({linkAt (put σ t y) (σ 0)} : Finset _), _) +
    slope (x 0) (y 0) * (∑ k ∈ (arc _ _).image (fun a => linkAt (offset σ t a (x 1)) (σ 1)), _) +
    slope (x 1) (y 1) * (∑ k ∈ (arc _ _).image (fun a => linkAt (offset σ t (y 0) a) (σ 2)), _) = _
  rw [one_mul,sum_singleton,sum_image hi.injOn,sum_image hj.injOn]
  simp only [linkAt,forward,offset_one,offset_two]
  linarith only [hx,hy]

end Road

end

end BH

end

/-!
## Connectivity, oriented circulation and bounded local multiplicity
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L : ℕ}

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

abbrev Track (m : ℕ) := ZMod m → Floor m

def town (σ : Equiv.Perm Axis) (R : Track m) (t : ZMod m) := put σ t (R t)

def piece (σ : Equiv.Perm Axis) (R : Track m) (t : ZMod m) :=
  slice σ t (R t) (R (t+1))

def stretch (σ : Equiv.Perm Axis) (I : Finset (ZMod m)) (R : Track m) :=
  I.biUnion (piece σ R)

def spanAt (s : ZMod m) (d : ℕ) := (range d).image (fun i : ℕ => s + i)

def adj (S : Finset (Post m)) (p : Cell m → Prop) :=
  ∀ u j, linkAt u j ∈ S → (p u ↔ p (u+neighbor m j))

variable {I : Finset (ZMod m)} {R : Track m} {t : ZMod m}

theorem locate {u : Post m} (h : u ∈ stretch σ I R) :
    axis σ u.1 ∈ I ∧ u ∈ piece σ R (axis σ u.1) := by
  obtain ⟨z,hz,h⟩ := mem_biUnion.mp h
  rw [(grounded h).1]
  exact ⟨hz,h⟩

theorem no_home (x : Cell m) : home x ∉ stretch σ I R := by
  intro h
  obtain ⟨_,he⟩ := (grounded (locate h).2).2
  contradiction

theorem consists {k : Post m} (h : k ∈ stretch σ I R) :
    ∃ x j, k = linkAt x j := by
  obtain ⟨j,he⟩ := (grounded (locate h).2).2
  exact ⟨k.1,j,Prod.ext rfl he⟩

theorem contained (σ : Equiv.Perm Axis) (R : Track m) (ht : t ∈ I) :
    piece σ R t ⊆ stretch σ I R := fun _ he => mem_biUnion.mpr ⟨t,ht,he⟩

theorem adj.step {p : Cell m → Prop} (h : adj (stretch σ I R) p) (ht : t ∈ I) :
    (p (town σ R t) ↔ p (town σ R (t+1))) ∧
      ∀ k ∈ piece σ R t, p (town σ R t) ↔ p k.1 :=
  slice_chain _ fun u j hu => h u j (contained σ R ht hu)

theorem adj.open_walk {p : Cell m → Prop} (h : adj (stretch σ I R) p)
    (s : ZMod m) (d : ℕ) (hd : spanAt s d ⊆ I) :
    p (town σ R s) ↔ p (town σ R (s+d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ,← add_assoc]
    refine (ih (Subset.trans (image_mono _ (range_mono (Nat.le_succ _))) hd)).trans
      (h.step (hd ?_)).1
    exact mem_image_of_mem (fun i : ℕ => s+i) (mem_range.mpr (Nat.lt_succ_self d))

theorem adj.circuit [NeZero m] {p : Cell m → Prop} (h : adj (stretch σ univ R) p)
    (s t : ZMod m) : p (town σ R s) ↔ p (town σ R t) := by
  have := h.open_walk s (t-s).val (subset_univ _)
  rwa [ZMod.natCast_zmod_val,add_sub_cancel] at this

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable [NeZero m] {h : ℝ} (P : Mesh L h m) {S : Finset (Post m)}

theorem following (S : Finset (Post m)) (p : Post m → Prop)
    (hp : ∀ x y, P.board.Link S x y → p x → p y) : adj S (fun x => p (home x)) := by
  intro u j hu
  obtain ⟨k,hk,hx,hy⟩ := P.linked hu
  exact ⟨hp _ _ ⟨k,hk,hx,hy⟩,hp _ _ ⟨k,hk,hy,hx⟩⟩

theorem path_of_adj {x y : Cell m} (h : ∀ p, adj S p → (p x ↔ p y)) :
    P.board.Path S (home x) (home y) :=
  fun p hp => (h _ (following P S p hp)).mp

theorem has_cable {I : Finset (ZMod m)} {t : ZMod m} (σ : Equiv.Perm Axis) (R : Track m)
    (ht : t ∈ I) : Nonempty (P.board.Cable (stretch σ I R) (home (town σ R t))) := by
  let S := stretch σ I R
  let p (u : Cell m) := ∃ k ∈ S, P.board.socket k (home u)
  have hp : adj S p := by
    intro u j hu
    exact ⟨fun _ => ⟨_,hu,(P.sockets _ _).2⟩,fun _ => ⟨_,hu,(P.sockets _ _).1⟩⟩
  have h : p (town σ R t) := by
    let k := linkAt (put σ t (R (t+1))) (σ 0)
    have he : k ∈ piece σ R t := only_long _ _ _ _
    exact ((hp.step ht).2 k he).mpr ⟨k,contained σ R ht he,(P.sockets _ _).1⟩
  obtain ⟨_,he,hu⟩ := h
  exact P.board.cable_exists he hu

theorem open_path (σ : Equiv.Perm Axis) (R : Track m) (s : ZMod m) (d : ℕ) :
    P.board.Path (stretch σ (spanAt s d) R) (home (town σ R s)) (home (town σ R (s+d))) :=
  path_of_adj _ (fun _ h => h.open_walk s d (Subset.refl _))

theorem loop_path {R : Track m} (s : ZMod m) {x : Cell m} {j : Axis}
    (h : linkAt x j ∈ stretch σ univ R) :
    P.board.Path (stretch σ univ R) (home (town σ R s)) (home x) ∧
      P.board.Path (stretch σ univ R) (home (town σ R s)) (home (x+neighbor m j)) := by
  obtain ⟨t,ht,he⟩ := mem_biUnion.mp h
  have he' (p : Cell m → Prop) (hp : adj (stretch σ univ R) p) : p (town σ R s) ↔ p x :=
    (hp.circuit s t).trans ((hp.step ht).2 _ he)
  exact ⟨path_of_adj _ he',path_of_adj _ fun p hp => (he' p hp).trans (hp _ _ h)⟩

theorem loop_sum (σ : Equiv.Perm Axis) (R : Track m) (f : Cell m → ℝ) :
    (∑ t : ZMod m, ∑ d : Axis, swingDir (R t) (R (t+1)) d *
      ∑ k ∈ swing σ t (R t) (R (t+1)) d, (f (k.1+neighbor m (σ d))-f k.1)) = 0 := by
  simp_rw [slice_sum]
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1:ZMod m)) (fun t => f (town σ R t)))

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable [NeZero m] {R : Track m} {I : Finset (ZMod m)}

def Speed (R : Track m) (a c : ℕ) :=
  ∀ t, Near a (R t 0) (R (t+1) 0) ∧ Near c (R t 1) (R (t+1) 1)

omit [NeZero m] in
theorem Speed.each {a c : ℕ} (h : Speed R a c) (t : ZMod m) (d : Fin 2) :
    Near (![a,c] d) (R t d) (R (t+1) d) := by
  fin_cases d
  · exact (h t).1
  exact (h t).2

omit [NeZero m] in
theorem Speed.dist {a c D : ℕ} (h : Speed R a c) {t u : ZMod m} (ht : Near D t u)
    (j : Fin 2) : Near (D * ![a,c] j) (R t j) (R u j) := by
  have hf (v : ZMod m) (n : ℕ) :
      Near (n * ![a,c] j) (R v j) (R (v+n) j) := by
    induction n with
    | zero => simpa using near_self 0 (R v j)
    | succ n ih =>
      rw [add_mul,one_mul,Nat.cast_succ,← add_assoc]
      exact ih.step (h.each _ _)
  obtain ⟨z,hz,he⟩ := ht
  have hh := Nat.mul_le_mul_right (![a,c] j) (show z.natAbs ≤ D by
    exact_mod_cast (Int.natCast_natAbs z).le.trans hz)
  rcases Int.natAbs_eq z with h'|h'
  · rw [h',Int.cast_natCast] at he
    rw [he]
    exact (hf _ _).enlarge hh
  rw [h',Int.cast_neg,Int.cast_natCast,← sub_eq_add_neg] at he
  have hu := hf u z.natAbs
  rw [show u + z.natAbs = t by rw [he];abel] at hu
  exact hu.rev.enlarge hh

theorem Speed.piece_size {a c : ℕ} (h : Speed R a c) (σ : Equiv.Perm Axis) (t : ZMod m) :
    (piece σ R t).card ≤ 1+a+c :=
  (slice_size _ _ _ _).trans (Nat.add_le_add
    (Nat.add_le_add_left (near_iff.mp (h t).1) 1) (near_iff.mp (h t).2))

theorem Speed.bunch {a c : ℕ} (h : Speed R a c) (σ : Equiv.Perm Axis) (I : Finset (ZMod m)) :
    (stretch σ I R).card ≤ I.card*(1+a+c) := by
  apply card_biUnion_le.trans
  exact (sum_le_sum (s := I) (fun t _ => h.piece_size σ t)).trans_eq (by
    rw [sum_const,smul_eq_mul])

theorem Speed.neighbors {a c : ℕ} (h : Speed R a c) {k : Post m}
    (u : k ∈ stretch σ I R) (d : Fin 2) :
    Near (![a,c] d) (R (axis σ k.1) d) (side σ k.1 d) :=
  (lateral (locate u).2 _).enlarge (near_iff.mp (h.each _ _))

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable [NeZero m] {h : ℝ} {R : Track m} {I : Finset (ZMod m)} {a c : ℕ}

theorem neighbor_point {P : Mesh L h m} {S : Finset (Post m)} {k l : Post m}
    (h : l ∈ P.board.neighbors S k) : l ∈ S ∧ P.board.Touch k l :=
  mem_filter.mp h

theorem crowd (P : Mesh L h m) {k : Post m} {J : Finset (ZMod m)}
    (hJ : ∀ x, Near 36 (axis σ k.1) x → x ∈ J) :
    P.board.neighbors (stretch σ I R) k ⊆ stretch σ J R := by
  intro x hx
  have hs := (neighbor_point hx).1
  have ht := (neighbor_point hx).2
  have h₁ : axis σ x.1 ∈ J := hJ _ (P.touch ht (σ 0))
  have hp : x ∈ piece σ R (axis σ x.1) := (locate (σ := σ) (I := I) (R := R) hs).2
  exact contained σ R h₁ hp

theorem Speed.crowd_size (v : Speed R a c) (P : Mesh L h m) (σ : Equiv.Perm Axis)
    (I : Finset (ZMod m)) (k : Post m) :
    (P.board.neighbors (stretch σ I R) k).card ≤ 73*(1+a+c) :=
  (card_le_card (crowd P (J := hood (axis σ k.1) 36) fun _ hx => in_hood.mpr hx)).trans ((v.bunch _ _).trans (Nat.mul_le_mul_right _ (hood_size _ _)))

theorem Speed.slender (v : Speed R 5 2) (P : Mesh L h m) (σ : Equiv.Perm Axis)
    (I : Finset (ZMod m)) : P.board.Slender (stretch σ I R) :=
  fun k => (v.crowd_size P σ I k).trans (by decide)

theorem touched_point {P : Mesh L h m} {S T : Finset (Post m)} {k : Post m}
    (h : k ∈ P.board.touched S T) : k ∈ S ∧ ∃ u ∈ T, P.board.Touch k u := by
  obtain ⟨hs,x,hx⟩ := mem_filter.mp h
  exact ⟨hs,x,mem_filter.mp hx⟩

theorem side_touch {P : Mesh L h m} {k l : Post m} (ht : P.board.Touch k l) (d : Fin 2) :
    Near 36 (side σ k.1 d) (side σ l.1 d) := by
  fin_cases d
  · exact P.touch ht (σ 1)
  exact P.touch ht (σ 2)

end Road

end

end BH

end

/-!
## A periodic transverse correction with bounded speed and separated test regions
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

open Roof Road Sway

namespace Blocks

variable {m b : ℕ} [NeZero m] [NeZero b] (Q : Blocks m b)

def taper (d : ℕ) : ℤ := (396-3*d : ℕ)

def rampAt (H : ZMod b → ℕ) (i : ZMod b) (w d : ℕ) : ℤ :=
  792*(H i:ℤ) + taper d*((H (i-1):ℤ)-H i) + taper (w-d)*((H (i+1):ℤ)-H i)

def lift (H : ZMod b → ℕ) (t : ZMod m) :=
  rampAt H (Q.line.which t) (Q.line.width (Q.line.which t)) (Q.line.offset t)

variable {H : ZMod b → ℕ}

omit [NeZero b] [NeZero m] in
theorem sides (h : Lipschitz H) (i : ZMod b) :
    |(H (i-1):ℤ)-H i| ≤ 1 ∧ |(H (i+1):ℤ)-H i| ≤ 1 := by
  have he := h (i-1)
  rw [sub_add_cancel] at he
  have := h i
  rw [abs_le,abs_le]
  omega

omit [NeZero b] [NeZero m] in
theorem ramp_step (h : Lipschitz H) (i : ZMod b) {w : ℕ} (hw : 264 ≤ w) (d : ℕ) :
    |rampAt H i w (d+1)-rampAt H i w d| ≤ 3 := by
  obtain ⟨hl,hr⟩ := sides h i
  have ht (x y : ℕ) (hx : x ≤ y+1) (hy : y ≤ x+1) : |taper x - taper y| ≤ 3 := by
    rw [abs_le]
    unfold taper
    omega
  unfold rampAt
  by_cases hd : 132 ≤ d
  · rw [show taper d = 0 by unfold taper;omega,
      show taper (d+1) = 0 by unfold taper;omega,zero_mul,add_zero,
      add_sub_add_left_eq_sub,← sub_mul,abs_mul]
    exact (mul_le_mul (ht _ _ (by omega) (by omega)) hr (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  · rw [show taper (w-(d+1)) = 0 by unfold taper;omega,
      show taper (w-d) = 0 by unfold taper;omega]
    simp only [zero_mul,add_zero,add_sub_add_left_eq_sub,← sub_mul,abs_mul]
    exact (mul_le_mul (ht _ _ (by omega) (by omega)) hl (abs_nonneg _) (by norm_num)).trans
      (by norm_num)

end Blocks

end

section

open Roof Road Sway

namespace Blocks

variable {m b : ℕ} [NeZero m] [NeZero b] (Q : Blocks m b)

variable {H : ZMod b → ℕ}

omit [NeZero b] [NeZero m] in
theorem ramp_seam (H : ZMod b → ℕ) (i : ZMod b) {w l : ℕ} (hw : 264 ≤ w) (hl : 264 ≤ l) :
    rampAt H (i+1) l 0 = rampAt H i w w := by
  simp only [rampAt,add_sub_cancel_right,Nat.sub_zero,Nat.sub_self,
    show taper w = 0 by unfold taper;omega,show taper l = 0 by unfold taper;omega,
    show taper 0=396 by rfl]
  ring

omit [NeZero m] [NeZero b] in
theorem wide (i : ZMod b) : 264 ≤ Q.line.width i := Q.low.trans (Q.line.widths i).1

omit [NeZero m] [NeZero b] in
theorem narrow (i : ZMod b) : Q.line.width i ≤ 309 :=
  (Q.line.widths _).2.trans (Nat.add_le_add_right Q.high 1)

theorem lift_step (h : Lipschitz H) (t : ZMod m) :
    |Q.lift H (t+1) - Q.lift H t| ≤ 3 := by
  have hh := ramp_step h (Q.line.which t) (Q.wide (Q.line.which t)) (Q.line.offset t)
  unfold lift
  rcases Q.line.next_pos t with ⟨hi,hd⟩|⟨hi,hd,hf⟩
  · rw [hi,hd]
    exact hh
  rw [hi,hd,ramp_seam _ _ (Q.wide (Q.line.which t)) (Q.wide _)]
  rw [hf] at hh
  exact hh

omit [NeZero m] [NeZero b] in
theorem lift_range (h : Lipschitz H) (t : ZMod m) :
    |Q.lift H t-792*(H (Q.line.which t):ℤ)| ≤ 396 := by
  let i := Q.line.which t
  let d := Q.line.offset t
  let w := Q.line.width i
  have hw : 264 ≤ w := Q.wide _
  obtain ⟨hl,hr⟩ := sides h i
  have ht (x : ℕ) : |taper x| ≤ 396 := by rw [abs_le];unfold taper;omega
  change |rampAt H i w d-792*(H i:ℤ)| ≤ 396
  rw [rampAt,add_assoc,add_sub_cancel_left]
  have ha := abs_add_le (taper d*((H (i-1):ℤ)-H i)) (taper (w-d)*((H (i+1):ℤ)-H i))
  apply ha.trans
  simp only [abs_mul]
  have he : |taper d| + |taper (w-d)| ≤ 396 := by
    have := ht d
    have := ht (w-d)
    by_cases hd : d ≤ 132
    · rw [show taper (w-d)=0 by unfold taper;omega,abs_zero,add_zero];exact ht _
    rw [show taper d=0 by unfold taper;omega,abs_zero,zero_add];exact ht _
  exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hl)
    (mul_le_of_le_one_right (abs_nonneg _) hr)).trans he

end Blocks

end

section

open Roof Road Sway

namespace Blocks

variable {m b : ℕ} [NeZero m] [NeZero b] (Q : Blocks m b)

def bend (R : Track m) (H : ZMod b → ℕ) : Track m :=
  fun t => ![R t 0 + Q.lift H t,R t 1]

def Flat (H : ZMod b → ℕ) (i : ZMod b) :=
  ∀ j, Near 1 i j → H j = 0

variable {R : Track m} {H : ZMod b → ℕ}

omit [NeZero m] [NeZero b] in
theorem level_zero {t : ZMod m} (h : Flat H (Q.line.which t)) :
    Q.lift H t = 0 := by
  simp only [lift,rampAt,h _ (near_self _ _),h _ (Roof.next _),h _ (Roof.prev _),
    Nat.cast_zero,mul_zero,sub_zero,add_zero]

omit [NeZero m] [NeZero b] in
theorem bend_flat (R : Track m) {t : ZMod m} (h : Flat H (Q.line.which t)) :
    Q.bend R H t = R t := by
  funext j
  fin_cases j <;> simp [bend,Q.level_zero h]

theorem bend_flat_step (R : Track m) {t : ZMod m} (h : Flat H (Q.line.which t)) :
    Q.bend R H (t+1) = R (t+1) := by
  have hl : Q.lift H (t+1) = 0 := by
    rcases Q.line.next_pos t with ⟨hi,_⟩|⟨hi,hd,he⟩
    · exact Q.level_zero (by rwa [hi])
    unfold lift
    rw [hi,hd,ramp_seam H _ (Q.wide (Q.line.which t)) (Q.wide _)]
    simp only [rampAt,h _ (near_self _ _),h _ (Roof.next _),h _ (Roof.prev _),
      Nat.cast_zero,mul_zero,sub_zero,add_zero]
  funext j
  fin_cases j <;> simp [bend,hl]

theorem bend_speed (hr : Speed R 2 2) (hh : Lipschitz H) :
    Speed (Q.bend R H) 5 2 := by
  intro t
  refine ⟨?_,(hr t).2⟩
  have hs : Near 3 (R (t+1) 0+(Q.lift H t:ZMod m)) (Q.bend R H (t+1) 0) := by
    refine ⟨_,Q.lift_step hh t,?_⟩
    simp [bend,add_assoc]
  exact ((hr t).1.shift (Q.lift H t)).step hs

omit [NeZero m] [NeZero b] in
theorem bend_dist (R : Track m) (hh : Lipschitz H) (t : ZMod m) (j : Fin 2) :
    Near (792*H (Q.line.which t)+396) (R t j) (Q.bend R H t j) := by
  fin_cases j
  · refine ⟨Q.lift H t,?_,rfl⟩
    have he := Q.lift_range hh t
    rw [abs_le] at he ⊢
    omega
  exact near_self _ _

end Blocks

end

section

open Roof Road Sway

namespace Blocks

variable {m b : ℕ} [NeZero m] [NeZero b] (Q : Blocks m b)

def slab (i : ZMod b) := univ.filter fun t => Q.line.which t = i

def window (n c : ℕ) (σ : Equiv.Perm Axis) (R : Track m) (t : ZMod m) (k : ℕ) : Finset (Post m) :=
  (((hood (R t 0 + ((792*k:ℕ):ZMod m)) n) ×ˢ (hood (R t 1) c)) ×ˢ
    (univ : Finset (Option Axis))).image fun p => (Road.offset σ t p.1.1 p.1.2,p.2)

abbrev slots := @window m 402 2

def tests (σ : Equiv.Perm Axis) (R : Track m) (i : ZMod b) (k : ℕ) : Finset (Post m) :=
  if k < Q.height then (Q.slab i).biUnion (fun t => slots σ R t k) else ∅

theorem slab_le (i : ZMod b) : (Q.slab i).card ≤ 309 :=
  (Q.line.card_which _).le.trans (Q.narrow _)

omit [NeZero b] [NeZero m] in
theorem window_size (n c : ℕ) (σ : Equiv.Perm Axis) (R : Track m) (t : ZMod m) (k : ℕ) :
    (window n c σ R t k).card ≤ (2*n+1)*(2*c+1)*4 := by
  apply card_image_le.trans
  rw [card_product,card_product,card_univ]
  have h : Fintype.card (Option Axis) = 4 := by decide
  rw [h]
  exact Nat.mul_le_mul_right 4 (Nat.mul_le_mul (hood_size _ _) (hood_size _ _))

theorem tests_size (σ : Equiv.Perm Axis) (R : Track m) (i : ZMod b) (k : ℕ) :
    (Q.tests σ R i k).card ≤ 10^11 := by
  unfold tests
  split
  · apply card_biUnion_le.trans
    apply (sum_le_sum (s := Q.slab i) (fun t _ => window_size 402 2 σ R t k)).trans
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (Q.slab_le i)).trans (by norm_num)
  simp

variable {σ : Equiv.Perm Axis} {R : Track m} {i : ZMod b} {k : ℕ} {p : Post m}

omit [NeZero m] [NeZero b] in
theorem mem_window {t : ZMod m} {n c : ℕ} :
    p ∈ window n c σ R t k ↔ axis σ p.1 = t ∧
      Near n (R t 0+((792*k:ℕ):ZMod m)) (p.1 (σ 1)) ∧ Near c (R t 1) (p.1 (σ 2)) := by
  constructor
  · intro h
    obtain ⟨⟨⟨u,v⟩,j⟩,hp,rfl⟩ := mem_image.mp h
    simpa only [mem_product,mem_univ,and_true,in_hood,Road.offset,axis_put,put_1,
      put_2,Matrix.cons_val_zero,Matrix.cons_val_one,true_and] using hp
  rintro ⟨he,h₁,h₂⟩
  refine mem_image.mpr ⟨((p.1 (σ 1),p.1 (σ 2)),p.2),mem_product.mpr
    ⟨mem_product.mpr ⟨in_hood.mpr h₁,in_hood.mpr h₂⟩,mem_univ _⟩,?_⟩
  exact Prod.ext (ext_cell σ (by simp [Road.offset,← he,axis]) (by simp [Road.offset]) (by simp [Road.offset])) rfl

end Blocks

end

section

open Roof Road Sway

namespace Blocks

variable {m b : ℕ} [NeZero m] [NeZero b] (Q : Blocks m b)

variable {σ : Equiv.Perm Axis} {R : Track m} {i : ZMod b} {k : ℕ} {p : Post m}

omit [NeZero b] in
theorem mem_tests :
    p ∈ Q.tests σ R i k ↔ k < Q.height ∧ Q.line.which (axis σ p.1) = i ∧
      Near 402 (R (axis σ p.1) 0+((792*k:ℕ):ZMod m)) (p.1 (σ 1)) ∧
      Near 2 (R (axis σ p.1) 1) (p.1 (σ 2)) := by
  rw [tests]
  by_cases h : k < Q.height
  · rw [ite_eq_left h,mem_biUnion]
    simp only [slots,mem_window]
    constructor
    · rintro ⟨t,ht,hp⟩
      obtain ⟨he,h₁,h₂⟩ := hp
      subst t
      exact ⟨h,(mem_filter.mp ht).2,h₁,h₂⟩
    rintro ⟨_,he,h₁,h₂⟩
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,he⟩,⟨rfl,h₁,h₂⟩⟩
  simp only [h,ite_false,notMem_empty,false_and]

omit [NeZero b] in
theorem shift_gap {k l : ℕ} (hk : k < Q.height) (hl : l < Q.height)
    (hd : k+2 ≤ l ∨ l+2 ≤ k) :
    ¬Near 1575 ((792*k:ℕ):ZMod m) ((792*l:ℕ):ZMod m) := by
  have hm : 3000 ≤ m := by
    have ht := Nat.mul_le_mul_left 12 Q.low
    have hv := Nat.mul_le_mul_right Q.line.r Q.size
    have hw := Nat.div_mul_le_self m b
    unfold Stripe.r at *
    rw [mul_comm b] at hv
    omega
  unfold height at hk hl
  have hx {u v : ℕ} (hu : u ≤ m/1800) (hv : v ≤ m/1800) (he : u+2 ≤ v)
      (hn : Near 1575 ((792*u:ℕ):ZMod m) ((792*v:ℕ):ZMod m)) : False := by
    have he₁ := ZMod.val_natCast_of_lt (show 792*u < m by omega)
    have he₂ := ZMod.val_natCast_of_lt (show 792*v < m by omega)
    have hq := hn.linear (by rw [he₁,he₂];omega)
    rw [he₁,he₂] at hq
    omega
  intro h
  rcases hd with e|e
  · exact hx (by omega) (by omega) e h
  exact hx (by omega) (by omega) e h.rev

end Blocks

end

section

open Roof Road Sway

namespace Blocks

variable {m b : ℕ} [NeZero m] [NeZero b] (Q : Blocks m b)

variable {σ : Equiv.Perm Axis} {R : Track m} {i : ZMod b} {k : ℕ} {p : Post m}

theorem clearance {h : ℝ} (P : Mesh L h m) {R : Bool → Track m} (hr : ∀ s, Speed (R s) 2 2)
    (σ : Equiv.Perm Axis) {x y : Roof.Point b} (ha : Apart x y)
    {p q : Post m} (hp : p ∈ Q.tests σ (R x.1) x.2.1 x.2.2)
    (hq : q ∈ Q.tests σ (R y.1) y.2.1 y.2.2) :
    ¬Zone (P.board.addr p) (safetySize h+safetySize h) (P.board.addr q) := by
  intro hz
  have hv (j) : Near 257 (p.1 (σ j)) (q.1 (σ j)) :=
    by_contra fun e => P.remote e hz
  have h₀ : Near 257 (axis σ p.1) (axis σ q.1) := hv 0
  have h₁ := hv 1
  obtain ⟨hk,hx,hl,_⟩ := (Q.mem_tests).mp hp
  obtain ⟨hk',hy,hl',_⟩ := (Q.mem_tests).mp hq
  rcases ha with h|⟨he,_,hd⟩
  · apply h
    rw [← hx,← hy]
    exact Q.line.which_close (lt_of_lt_of_le (by decide) Q.low) h₀
  rw [he] at hl
  have h₃ := (hr y.1).dist h₀ 0
  have h₄ := (hl.step h₁).step hl'.rev
  have h₅ := (h₃.shift ((792*x.2.2:ℕ):ZMod m)).rev.step h₄
  have h₆ := h₅.sub (R y.1 (axis σ q.1) 0)
  simp only [add_sub_cancel_left] at h₆
  exact Q.shift_gap hk hk' hd h₆

omit [NeZero m] [NeZero b] in
theorem near_lift {H : ZMod b → ℕ} (h : Lipschitz H) (R : Track m) (t : ZMod m) :
    Near 396 (R t 0+((792*H (Q.line.which t):ℕ):ZMod m)) (Q.bend R H t 0) := by
  refine ⟨_,Q.lift_range h t,?_⟩
  simp only [bend,Matrix.cons_val_zero,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Int.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]
  abel

theorem beneath {H : ZMod b → ℕ} (h : Lipschitz H) (hr : Speed R 2 2)
    (hk : H i < Q.height) {I : Finset (ZMod m)}
    (hp : p ∈ stretch σ I (Q.bend R H)) (hi : Q.line.which (axis σ p.1) = i) :
    p ∈ Q.tests σ R i (H i) := by
  have hs := Q.bend_speed hr h
  have hx := hs.neighbors hp 0
  have hz := hs.neighbors hp 1
  have hu := Q.near_lift h R (axis σ p.1)
  rw [hi] at hu
  exact Q.mem_tests.mpr ⟨hk,hi,(hu.step hx).enlarge (by decide),hz⟩

end Blocks

end

section

open Roof Road Sway

namespace Blocks

variable {m b : ℕ} [NeZero m] [NeZero b] (Q : Blocks m b)

variable {σ : Equiv.Perm Axis} {R : Track m} {i : ZMod b} {k : ℕ} {p : Post m}

theorem both_beneath {H : ZMod b → ℕ} (h : Lipschitz H) (hr : Speed R 2 2)
    (hk : H i < Q.height) {I : Finset (ZMod m)}
    (hp : p ∈ stretch σ I (Q.bend R H)) (hi : Q.line.which (axis σ p.1) = i) :
    home p.1 ∈ Q.tests σ R i (H i) := by
  exact (Q.mem_tests (σ := σ) (R := R) (p := home p.1)).mpr
    ((Q.mem_tests (p := p)).mp (Q.beneath h hr hk hp hi))

omit [NeZero b] in
theorem beneath_town {H : ZMod b → ℕ} (h : Lipschitz H) (R : Track m)
    (σ : Equiv.Perm Axis) (t : ZMod m) (hk : H (Q.line.which t) < Q.height) :
    home (town σ (Q.bend R H) t) ∈ Q.tests σ R (Q.line.which t) (H (Q.line.which t)) := by
  rw [Q.mem_tests]
  simp only [home,town,axis_put,put_1,put_2]
  exact ⟨hk,trivial,(Q.near_lift h R t).enlarge (by decide),near_self _ _⟩

variable {n : ℕ} {g h β : ℝ} {F : Frame L n h g} (P : Mesh L h m)
  (B : P.board.Certified F N β)

def lanes (σ : Equiv.Perm Axis) (R : Bool → Track m) (hr : ∀ s, Speed (R s) 2 2) :
    Lanes b (Post m) B.climate.far where
  t := Q.height
  color := (pigment Q.even).choose
  paint := (pigment Q.even).choose_spec
  scope x := Q.tests σ (R x.1) x.2.1 x.2.2
  size _ := Q.tests_size _ _ _ _
  full _ _ hp := (Q.mem_tests.mp hp).1
  clear _ _ ha _ hp _ hq := Q.clearance P hr σ ha hp hq

end Blocks

end

end BH

end

/-!
## Feasible paths and quantitative loss of endpoint or loop tests
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable [NeZero m] {x y : ZMod m}

omit [NeZero m] in
theorem arc_arrive {i : ZMod m} (hi : i ∈ arc x y) :
    Near (y-x).valMinAbs.natAbs x (i+1) := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  have h := mem_range.mp hk
  by_cases e : 0 ≤ (y-x).valMinAbs
  · exact ⟨(k:ℤ)+1,by rw [abs_le];omega,by simp [e,add_assoc]⟩
  refine ⟨(k:ℤ)+1-(y-x).valMinAbs.natAbs,by rw [abs_le];omega,?_⟩
  rw [ite_eq_right e,Int.cast_sub,Int.cast_natCast,Int.cast_add,Int.cast_one,Int.cast_natCast]
  conv_rhs => lhs;rw [← arc_neg e]
  abel

theorem arrive {x y : Floor m} {t : ZMod m} {u : Cell m} {j : Axis}
    (hk : linkAt u j ∈ slice σ t x y) :
    u+neighbor m j = put σ (t+1) y ∨
    (axis σ (u+neighbor m j) = t ∧ ∀ a, Near (y a - x a).valMinAbs.natAbs
      (x a) (side σ (u+neighbor m j) a)) := by
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp hk
  have hj : j = σ d := Option.some.inj (ends_at hd).2
  subst j
  fin_cases d
  · have hh : u = put σ t y := (linkAt_inj _) (mem_singleton.mp hd)
    exact Or.inl (hh ▸ forward σ t y)
  · obtain ⟨a,ha,hu⟩ := mem_image.mp hd
    have he : offset σ t a (x 1) = u := linkAt_inj (σ 1) hu
    subst u
    right
    change axis _ (_ + neighbor m (σ 1)) = t ∧ ∀ d, Near _ _ (side _ (_+neighbor m (σ 1)) d)
    rw [offset_one]
    refine ⟨axis_put _ _,?_⟩
    simp only [offset,side_put]
    intro d
    fin_cases d
    · exact arc_arrive ha
    exact near_self _ _
  obtain ⟨a,ha,hu⟩ := mem_image.mp hd
  have he : offset σ t (y 0) a = u := linkAt_inj (σ 2) hu
  subst u
  right
  change axis _ (_ + neighbor m (σ 2)) = t ∧ ∀ d, Near _ _ (side _ (_+neighbor m (σ 2)) d)
  rw [offset_two]
  refine ⟨axis_put _ _,?_⟩
  simp only [offset,side_put]
  intro d
  fin_cases d
  · exact near_iff.mpr le_rfl
  exact arc_arrive ha

end Road

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

structure City (L N n m b : ℕ) (h g β : ℝ) [NeZero m] [NeZero b] : Prop where
  P : Mesh L h m
  Q : Blocks m b
  F : Frame L n h g
  cert : P.board.Certified F N β
  range_ok : P.district.InRange P.board F N β

theorem city_limit (s : Scale L N g h) (hb : 2^18*h^2 ≤ β) (hl : 512*h ≤ L+3)
    (P : Mesh L h m) (Q : Blocks m b) :
    ∀ᶠ n in atTop, ∀ _F : Frame L n h g, City L N n m b h g β := by
  filter_upwards [P.district.in_range_limit P.board s hb,P.board.margin_limit s P.round hb hl]
    with n h₁ h₂ F
  exact ⟨P,Q,F,(h₁ F).certified (h₂ F),h₁ F⟩

namespace City

variable (C : City L N n m b h g β)

abbrev D := C.P.board

abbrev Book (_C : City L N n m b h g β) := Board.Books L n (Post m) N

abbrev Keys := C.D.ListAt n N

def key (a : C.Book) : C.Keys := C.D.stubs C.F a

def table : C.D.Table C.F N :=
  ⟨C.cert.scale,C.P.district.nominal N,C.P.district.nominal_floor C.cert.scale⟩

def alarm (K : C.Keys) (σ : Equiv.Perm Axis) (R : Track m) : Roof.Field b :=
  fun x => ∃ k ∈ C.Q.tests σ R x.1 x.2, C.D.depleted C.F K k

theorem cap (K : C.Keys) (σ : Equiv.Perm Axis) (R : Track m) :
    Capped (C.alarm K σ R) C.Q.height :=
  fun _ _ ⟨_,h,_⟩ => (C.Q.mem_tests.mp h).1

def high (K : C.Keys) (σ : Equiv.Perm Axis) (R : Track m) :=
  level (C.alarm K σ R) C.Q.height

def openAt (I : Finset (ZMod b)) (K : C.Keys) (σ : Equiv.Perm Axis) (R : Track m) :=
  (∀ i, C.high K σ R i < C.Q.height) ∧ ∀ i ∈ I, C.high K σ R i = 0

def reroute (K : C.Keys) (σ : Equiv.Perm Axis) (R : Track m) :=
  C.Q.bend R (C.high K σ R)

def route (K : C.Keys) (σ : Equiv.Perm Axis) (I : Finset (ZMod m)) (R : Track m) :=
  stretch σ I (C.reroute K σ R)

theorem regular (K : C.Keys) (σ : Equiv.Perm Axis) (R : Track m) :
    Lipschitz (C.high K σ R) := Roof.ramp (C.cap K σ R)

theorem reroute_speed (K : C.Keys) (σ : Equiv.Perm Axis) {R : Track m} (hr : Speed R 2 2) :
    Speed (C.reroute K σ R) 5 2 := C.Q.bend_speed hr (C.regular _ _ _)

theorem slender (K : C.Keys) (σ : Equiv.Perm Axis) (I : Finset (ZMod m))
    {R : Track m} (hr : Speed R 2 2) : C.D.Slender (C.route K σ I R) :=
  (C.reroute_speed _ σ hr).slender C.P _ I

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable {C} {K : C.Keys} {σ : Equiv.Perm Axis} {R : Track m}
  {I : Finset (ZMod m)} {G : Finset (ZMod b)}

theorem openAt.fresh (_ha : C.openAt G K σ R) {k : Post m} {i : ZMod b}
    (hk : k ∈ C.Q.tests σ R i (C.high K σ R i)) :
    ¬ C.D.depleted C.F K k :=
  fun h => Roof.safe (C.cap K σ R) i ⟨k,hk,h⟩

theorem openAt.supplied (ha : C.openAt G K σ R) (hr : Speed R 2 2)
    (I : Finset (ZMod m)) : C.D.Supplied C.F K (C.route K σ I R) := by
  intro k hk
  exact ha.fresh (C.Q.beneath (C.regular K σ R) hr (ha.1 _) hk rfl)

theorem openAt.at_source (ha : C.openAt G K σ R) (hr : Speed R 2 2)
    {k : Post m} (hk : k ∈ C.route K σ I R) : ¬C.D.depleted C.F K (home k.1) :=
  ha.fresh (C.Q.both_beneath (C.regular K σ R) hr (ha.1 _) hk rfl)

theorem openAt.at_town (ha : C.openAt G K σ R) (t : ZMod m) :
    ¬C.D.depleted C.F K (home (town σ (C.reroute K σ R) t)) :=
  ha.fresh (C.Q.beneath_town (C.regular K σ R) R σ t (ha.1 _))

theorem openAt.at_target (ha : C.openAt G K σ R) (hr : Speed R 2 2)
    {x : Cell m} {j : Axis} (hk : linkAt x j ∈ C.route K σ I R) :
    ¬C.D.depleted C.F K (home (x+neighbor m j)) := by
  let H := C.high K σ R
  let P := C.reroute K σ R
  let t := axis σ x
  have he : linkAt x j ∈ piece σ P t := (locate hk).2
  rcases Road.arrive he with h|⟨h,h'⟩
  · rw [h]
    exact ha.at_town _
  apply ha.fresh (i := C.Q.line.which t)
  rw [C.Q.mem_tests]
  simp only [home,h]
  have h₀ : Near 5 (P t 0) (P (t+1) 0) := ((C.reroute_speed K σ hr) t).1
  have h₁ : Near 2 (P t 1) (P (t+1) 1) := ((C.reroute_speed K σ hr) t).2
  have hl := C.Q.near_lift (C.regular K σ R) R t
  exact ⟨ha.1 _,trivial,(hl.step ((h' 0).enlarge (near_iff.mp h₀))).enlarge (by decide),
    (h' 1).enlarge (near_iff.mp h₁)⟩

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

def lanes (σ : Equiv.Perm Axis) (R : Bool → Track m) (hr : ∀ s, Speed (R s) 2 2) :=
  C.Q.lanes C.P C.cert σ R hr

def pair (σ : Equiv.Perm Axis) (R : Bool → Track m) (hr : ∀ s, Speed (R s) 2 2) :=
  C.cert.climate.pair (C.lanes σ R hr)

theorem top_eq (σ : Equiv.Perm Axis) (R : Bool → Track m) (hr : ∀ s, Speed (R s) 2 2)
    (a : C.Book) (s : Bool) : (C.pair σ R hr).top a s = C.high (C.key a) σ (R s) :=
  rfl

theorem rarely (σ : Equiv.Perm Axis) (R : Track m) (hr : Speed R 2 2)
    (I : Finset (ZMod b)) (hi : I.card ≤ 1000) :
    C.cert.reports.prob (fun a => ¬ C.openAt I (C.key a) σ R) ≤ 1/10^32 := by
  let A := C.pair σ (fun _ => R) (fun _ => hr)
  have he := A.works_often C.Q.height_gt C.Q.height_le I hi
  apply le_trans _ he
  refine C.cert.reports.prob_le (fun a h H => h ⟨?_,?_⟩)
  · intro i
    exact lt_of_le_of_lt (A.top_le a true i) (H.1 i)
  intro i hi
  exact Nat.eq_zero_of_le_zero ((A.top_le a true i).trans_eq (H.2 i hi))

def anchors (s t : ZMod m) := hood (C.Q.line.which s) 1 ∪ hood (C.Q.line.which t) 1

theorem anchors_size (s t : ZMod m) : (C.anchors s t).card ≤ 1000 :=
  (card_union_le _ _).trans ((Nat.add_le_add (hood_size _ _) (hood_size _ _)).trans (by decide))

theorem endpoints {σ : Equiv.Perm Axis} {R : Track m} {s t : ZMod m} {K : C.Keys}
    (h : C.openAt (C.anchors s t) K σ R) :
    C.reroute K σ R s = R s ∧ C.reroute K σ R t = R t :=
  ⟨C.Q.bend_flat _ (fun i hi => h.2 i (mem_union_left _ (in_hood.mpr hi))),
    C.Q.bend_flat _ (fun i hi => h.2 i (mem_union_right _ (in_hood.mpr hi)))⟩

def affects (K : C.Keys) (σ : Equiv.Perm Axis) (R : Track m) (t : ZMod m) : Prop :=
  ¬ Blocks.Flat (C.high K σ R) (C.Q.line.which t)

theorem seldom (σ : Equiv.Perm Axis) (R : Track m) (hr : Speed R 2 2) (t : ZMod m) :
    C.cert.reports.prob (fun a => ¬ C.openAt ∅ (C.key a) σ R ∨
      C.affects (C.key a) σ R t) ≤ 1/10^32 := by
  apply le_trans _ (C.rarely σ R hr (C.anchors t t) (C.anchors_size _ _))
  apply C.cert.reports.prob_le
  intro a ha ht
  rcases ha with ha|ha
  · exact ha ⟨ht.1,by simp⟩
  exact ha fun i hi => ht.2 i (mem_union_left _ (in_hood.mpr hi))

end City

end

end BH

end
