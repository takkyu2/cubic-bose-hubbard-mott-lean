module

public import BH.Displacements

/-!
# Divergence-free currents and the all-side bounds
-/

@[expose] public section
noncomputable section

/-!
## Linear interpolation of signed loop currents across nonuniform cells
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

open Roof

namespace Mesh

variable {h : ℝ} {m : ℕ} [NeZero m] (P : Mesh L h m)

def crossSection (j : Axis) (z : Site L) :=
  ∏ k ∈ univ.erase j, P.line.width (P.atCell z k)

def factorAt (j : Axis) (z : Site L) :=
  ((P.line.r:ℝ)+1)^2 / P.crossSection j z

def fractionAt (j : Axis) (tail : Bool) (z : Site L) :=
  ((P.line.offset (z j):ℝ)+(if tail then 1 else 0)) /
    P.line.width (P.atCell z j)

def channel (j : Axis) (tail : Bool) (z : Site L) (V : Cell m → ℝ) :=
  P.factorAt j z * (P.fractionAt j tail z * V (P.atCell z) +
    (1-P.fractionAt j tail z) * V (P.atCell z - neighbor m j))

omit [NeZero m] in
theorem section_cap (j : Axis) (z : Site L) :
    P.line.r^2 ≤ P.crossSection j z ∧ P.crossSection j z ≤ (P.line.r+1)^2 := by
  have hh : (univ.erase j).card = 2 := by
    rw [card_erase_of_mem (mem_univ _),card_univ];rfl
  constructor
  · simpa only [prod_const,hh,crossSection] using prod_le_prod (s := univ.erase j)
      (fun k _ => (P.line.widths (P.atCell z k)).1)
  simpa only [prod_const,hh,crossSection] using prod_le_prod (s := univ.erase j)
    (fun k _ => (P.line.widths (P.atCell z k)).2)

theorem cross_pos (j : Axis) (z : Site L) : 0 < (P.crossSection j z:ℝ) :=
  Nat.cast_pos.mpr ((pow_pos P.line.pos _).trans_le (P.section_cap _ _).1)

theorem factor_range (j : Axis) (z : Site L) :
    1 ≤ P.factorAt j z ∧ P.factorAt j z ≤ 10017/10000 := by
  rw [factorAt,le_div_iff₀ (P.cross_pos _ _),div_le_iff₀ (P.cross_pos _ _),one_mul]
  refine ⟨by exact_mod_cast (P.section_cap j z).2,?_⟩
  have hr : (1240:ℝ) ≤ P.line.r := by exact_mod_cast P.rlarge
  have hu : (P.line.r:ℝ)^2 ≤ P.crossSection j z := by exact_mod_cast (P.section_cap j z).1
  nlinarith only [hr,hu]

theorem fraction_range (j : Axis) (tail : Bool) (z : Site L) :
    0 ≤ P.fractionAt j tail z ∧ P.fractionAt j tail z ≤ 1 := by
  have ht : (P.line.offset (z j):ℝ)+1 ≤ P.line.width (P.atCell z j) := by
    exact_mod_cast (show P.line.offset (z j)+1 ≤ P.line.width (P.atCell z j)
      from (P.line.locate (z j)).1)
  have hp : 0 < (P.line.width (P.atCell z j):ℝ) := Nat.cast_pos.mpr (P.line.width_pos _)
  rw [fractionAt,div_le_iff₀ hp]
  split <;> constructor <;> first | positivity | linarith

end Mesh

end

section

open Roof

namespace Mesh

variable {h : ℝ} {m : ℕ} [NeZero m] (P : Mesh L h m)

omit [NeZero m] in
theorem factor_step (j : Axis) (z : Site L) :
    P.factorAt j (z+step L j) = P.factorAt j z := by
  have he : P.crossSection j (z+step L j) = P.crossSection j z := by
    apply prod_congr rfl
    intro i hi
    simp [atCell,step,(mem_erase.mp hi).1]
  rw [factorAt,factorAt,he]

theorem channel_next (j : Axis) (z : Site L) (V : Cell m → ℝ) :
    P.channel j false (z+step L j) V = P.channel j true z V := by
  rw [channel,channel,P.factor_step]
  have hx : (z+step L j) j = z j+1 := by simp [step]
  have hh (k : Axis) (hk : k ≠ j) : P.atCell (z+step L j) k = P.atCell z k := by
    simp [atCell,step,hk]
  have ht : P.atCell (z+step L j) j = P.line.which (z j+1) := by rw [atCell,hx]
  rcases P.line.next_pos (z j) with h|h
  · have he : P.atCell (z+step L j) = P.atCell z := by
      ext k
      by_cases hk : k = j
      · subst k;exact ht.trans h.1
      exact hh k hk
    simp only [fractionAt,he,hx,h.2,Nat.cast_add,Nat.cast_one,Bool.false_eq_true,
      ite_false,ite_true,add_zero]
  have he : P.atCell (z+step L j) = P.atCell z + neighbor m j := by
    ext k
    rw [cell_move]
    split
    · subst k;exact ht.trans h.1
    next hk => exact hh k hk
  have hz : ((P.line.offset (z j):ℝ)+1) = P.line.width (P.atCell z j) := by
    exact_mod_cast h.2.2
  have hp : (P.line.width (P.atCell z j):ℝ) ≠ 0 := (Nat.cast_pos.mpr (P.line.width_pos _)).ne'
  simp [fractionAt,he,hx,h.2.1,hz,div_self hp]

end Mesh

end

section

open Roof

namespace Mesh

variable {h : ℝ} {m : ℕ} [NeZero m] (P : Mesh L h m)

def sliceRate (z : Site L) := ((P.line.r:ℝ)+1)^2 / (P.tiles (P.atCell z)).card

theorem factor_rate (j : Axis) (z : Site L) :
    P.factorAt j z / P.line.width (P.atCell z j) = P.sliceRate z := by
  have he : P.crossSection j z * P.line.width (P.atCell z j) = (P.tiles (P.atCell z)).card :=
    (prod_erase_mul _ _ (mem_univ _)).trans (P.count _).symm
  rw [factorAt,sliceRate,← he,Nat.cast_mul,div_div]

theorem withdrawal (j : Axis) (z : Site L) (V : Cell m → ℝ) :
    P.channel j true z V - P.channel j false z V =
      P.sliceRate z * (V (P.atCell z) - V (P.atCell z-neighbor m j)) := by
  rw [← P.factor_rate j]
  simp only [channel,fractionAt,Bool.false_eq_true,ite_false,ite_true]
  ring

theorem channel_closed (σ : Equiv.Perm Axis) (z : Site L) (V : Axis → Cell m → ℝ)
    (h : ∀ x, ∑ d, (V d x - V d (x-neighbor m (σ d))) = 0) :
    ∑ d, P.channel (σ d) true z (V d) = ∑ d, P.channel (σ d) false z (V d) := by
  rw [← sub_eq_zero,← sum_sub_distrib]
  simp only [P.withdrawal,← mul_sum,h,mul_zero]

end Mesh

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

def currentAt (σ : Equiv.Perm Axis) (R : Track m) (d : Axis) (x : Cell m) :=
  lit (visits σ d x true R) - lit (visits σ d x false R)

theorem handed (X Y : Floor m) (d : Axis) :
    swingDir X Y d = 1 ∨ swingDir X Y d = -1 := by
  fin_cases d <;> simp [swingDir,slope] <;> omega

theorem lit_swing (σ : Equiv.Perm Axis) (t : ZMod m) (X Y : Floor m) (d : Axis) (x : Cell m) :
    ∑ k ∈ swing σ t X Y d, lit (k.1 = x) = lit (linkAt x (σ d) ∈ swing σ t X Y d) := by
  calc
    _ = ∑ k ∈ swing σ t X Y d, if k = linkAt x (σ d) then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro k hk
      have he : k = linkAt x (σ d) ↔ k.1 = x :=
        ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h (ends_at hk).2⟩
      by_cases hx : k.1 = x <;> simp [lit,he,hx]
    _ = _ := by rw [sum_ite_eq'];simp [lit]

variable [NeZero m]

theorem current_eq (σ : Equiv.Perm Axis) (R : Track m) (d : Axis) (x : Cell m) :
    currentAt σ R d x =
      ∑ t : ZMod m, swingDir (R t) (R (t+1)) d *
        ∑ k ∈ swing σ t (R t) (R (t+1)) d, lit (k.1 = x) := by
  simp only [lit_swing]
  rw [Fintype.sum_eq_single (axis σ x)]
  · rcases handed (R (axis σ x)) (R (axis σ x+1)) d with h|h <;>
      norm_num [currentAt,visits,ballot,h,spin,lit]
    split <;> simp
  intro t ht
  have hn : linkAt x (σ d) ∉ swing σ t (R t) (R (t+1)) d :=
    fun hk => ht (ends_at hk).1.symm
  simp [lit,hn]

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable [NeZero m]

theorem current_balance (σ : Equiv.Perm Axis) (R : Track m) (x : Cell m) :
    ∑ d, (currentAt σ R d x - currentAt σ R d (x-neighbor m (σ d))) = 0 := by
  have he := loop_sum σ R (fun y => -lit (y=x))
  have hh (u y : Cell m) : lit (y+u=x) = lit (y=x-u) :=
    congrArg lit (propext (eq_sub_iff_add_eq.symm))
  simp only [hh,neg_sub_neg,sum_sub_distrib,mul_sub] at he
  simp only [current_eq,← sum_sub_distrib]
  rw [sum_comm]
  simpa only [← sum_sub_distrib] using he

theorem channel_balance {h : ℝ} (P : Mesh L h m) (σ : Equiv.Perm Axis) (R : Track m)
    (z : Site L) :
    ∑ d, P.channel (σ d) true z (currentAt σ R d) =
    ∑ d, P.channel (σ d) false z (currentAt σ R d) :=
  P.channel_closed σ z _ (current_balance σ R)

end Road

end

end BH

end

/-!
## Both endpoints of a winding edge and the quadratic interpolation cost
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

def inlet (m : ℕ) (j : Axis) (o : Bool) : Cell m := if o then 0 else -neighbor m j

def atGate (σ : Equiv.Perm Axis) (d : Axis) (o : Bool) (x : Cell m) :=
  inlet m (σ d) o + x

variable (σ : Equiv.Perm Axis) (d : Axis) (s o : Bool) (x : Cell m) (r : Rider m)

def openLoop (K : C.Keys) := C.openAt ∅ K σ (ride r)

def atEdge (K : C.Keys) :=
  C.openLoop σ r K ∧ C.traverses K σ d (atGate σ d o x) s (ride r)

def loopRoute (K : C.Keys) := C.reroute K σ (ride r)

def loopLinks (K : C.Keys) := C.route K σ univ (ride r)

def loopRoot (K : C.Keys) := town σ (C.loopRoute σ r K) 0

def loopCable (K : C.Keys) :
    C.D.Cable (C.loopLinks σ r K) (home (C.loopRoot σ r K)) :=
  Classical.choice (has_cable C.P σ (C.loopRoute σ r K) (mem_univ 0))

theorem edge_free {K : C.Keys} (e : C.atEdge σ d s o x r K) :
    C.D.Path (C.loopLinks σ r K) (home (C.loopRoot σ r K)) (home x) ∧
      ¬C.D.depleted C.F K (home x) := by
  have hv := travels (show visits σ d (atGate σ d o x) s (C.loopRoute σ r K) from e.2)
  have ho : C.openAt ∅ K σ (ride r) := e.1
  have hh := loop_path (σ := σ) (R := C.loopRoute σ r K) C.P 0
    (x := atGate σ d o x) (j := σ d) hv
  change linkAt (atGate σ d o x) (σ d) ∈ C.route K σ univ (ride r) at hv
  cases o
  · have hx : atGate σ d false x + neighbor m (σ d) = x := by
      simp only [atGate,inlet,Bool.false_eq_true,ite_false]
      abel
    have he := ho.at_target (I := univ) (x := atGate σ d false x) (j := σ d) (ride_slow r) hv
    rw [hx] at he hh
    exact ⟨hh.2,he⟩
  have he : ¬C.D.depleted C.F K (home (atGate σ d true x)) :=
    ho.at_source (I := univ) (k := linkAt (atGate σ d true x) (σ d)) (ride_slow r) hv
  rw [show atGate σ d true x = x by simp [atGate,inlet]] at he hh
  exact ⟨hh.1,he⟩

def ticket : C.Delivery x where
  available := C.atEdge σ d s o x r
  edges := C.loopLinks σ r
  root := C.loopRoot σ r
  cable := C.loopCable σ r
  reaches _ e := (C.edge_free σ d s o x r e).1
  stock K e := openAt.supplied (C := C) (K := K) (σ := σ) (R := ride r)
    (G := ∅) e.1 (ride_slow r) _
  crowded _ := C.slender _ _ _ (ride_slow r)
  excludes _ := no_home _
  free _ e := (C.edge_free σ d s o x r e).2

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (σ : Equiv.Perm Axis) (d : Axis) (s o : Bool) (x : Cell m)

def atPort : C.Pay :=
  C.blend (C.ticket σ d s o x) (Fintype.card (Floor m))

def receipts := C.together (C.atPort σ d s o)

theorem receipts_self : C.P.district.OnlySelf C.F home (C.receipts σ d s o) :=
  C.together_self fun _ => C.blend_owned _ _

theorem rates (r q : Rider m) (a : C.Book) (θ : Site L → ℝ) :
    (C.ticket σ d s o x r).pairQuote (C.ticket σ d s o x q) θ a =
      C.encounter σ d (inlet m (σ d) o) s (C.discount θ) x a r q := by
  let X := contest σ r q
  have hh :
      (C.ticket σ d s o x r).available (C.key a) ∧
        (C.ticket σ d s o x q).available (C.key a) ↔
      C.pass X d (atGate σ d o x) s a ∧ C.ok X a := by
    constructor
    · rintro ⟨⟨hr,hr'⟩,hq,hq'⟩
      exact ⟨fun b => by cases b;exact hr';exact hq',fun b => by cases b;exact hr;exact hq⟩
    rintro ⟨hp,ho⟩
    exact ⟨⟨ho false,hp false⟩,⟨ho true,hp true⟩⟩
  rw [Delivery.pairQuote,encounter,stake,wager]
  change _ = lit (C.pass X d (atGate σ d o x) s a) * (_ *
    (if C.ok X a then _ else 0))
  by_cases hp : C.pass X d (atGate σ d o x) s a
  · by_cases ho : C.ok X a
    · rw [ite_eq_left (hh.mpr ⟨hp,ho⟩),ite_eq_left ho,lit,ite_eq_left hp,one_mul]
      rfl
    rw [ite_eq_right (fun h => ho (hh.mp h).2),ite_eq_right ho,mul_zero,mul_zero]
  rw [ite_eq_right (fun h => hp (hh.mp h).1),lit,ite_eq_right hp,zero_mul]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (σ : Equiv.Perm Axis) (d : Axis) (s o : Bool) (x : Cell m)

theorem receipts_bound {θ : Site L → ℝ} (ht : ∀ z, 0 ≤ θ z) :
    C.paid (C.squares θ (C.receipts σ d s o)) ≤
    C.fund (fun y a => loops (C.encounter σ d (inlet m (σ d) o) s (C.discount θ) y a)) := by
  have he (a : C.Book) : C.squares θ (C.receipts σ d s o) a =
      ∑ y, C.squares θ (C.atPort σ d s o y) a := by
    unfold squares receipts
    simp only [C.together_unique (J := C.atPort σ d s o)
      (fun _ => C.blend_owned _ _),mul_sum]
    rw [sum_comm]
  rw [funext he,C.paid_sum]
  apply sum_le_sum
  intro y _
  apply (C.blend_bound (C.ticket σ d s o y) (Fintype.card (Floor m)) ht).trans
  apply le_of_eq
  simp only [C.rates,loops,paid]

def portionAt (θ : Site L → ℝ) : C.Pay :=
  fun a i => θ (C.F.inspect a i) * C.receipts σ d s true a i +
    (1-θ (C.F.inspect a i)) * C.receipts σ d s false a i

theorem portion_self (θ : Site L → ℝ) :
    C.P.district.OnlySelf C.F home (C.portionAt σ d s θ) := by
  intro a i he
  simp only [portionAt,C.receipts_self σ d s true a i he,
    C.receipts_self σ d s false a i he,mul_zero,add_zero]

theorem portion_cost {θ : Site L → ℝ} (ht : ∀ z, 0 ≤ θ z ∧ θ z ≤ 1) :
    C.costOf (C.portionAt σ d s θ) ≤
    (1051/1000*intensityAt m d s ^ 2 + 32/10^11)*C.total := by
  let φ (z) := 1-θ z
  have hu (z) : 0 ≤ φ z ∧ φ z ≤ 1 := ⟨sub_nonneg.mpr (ht z).2,
    sub_le_self _ (ht z).1⟩
  apply le_trans _ (C.two_faces (C.discount_ok ht) (C.discount_ok hu)
    (C.discounts fun z => by unfold φ;ring) σ d (inlet m (σ d) true) (inlet m (σ d) false) s)
  apply le_trans _ (add_le_add (C.receipts_bound σ d s true (fun z => (ht z).1))
    (C.receipts_bound σ d s false (fun z => (hu z).1)))
  rw [← C.paid_add]
  unfold costOf
  rw [show tagAvg C.D C.F β (fun a i => C.portionAt σ d s θ a i ^ 2) =
    C.paid (fun a => ∑ i, C.portionAt σ d s θ a i ^ 2) from rfl,← C.paid_scale]
  apply C.paid_mono
  intro a
  rw [squares,squares,← mul_add,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ C.tag_pos.le
  apply sum_le_sum
  intro i _
  let z := C.F.inspect a i
  let x := C.receipts σ d s true a i
  let y := C.receipts σ d s false a i
  change (θ z*x+(1-θ z)*y)^2 ≤ θ z*x^2+(1-θ z)*y^2
  linarith only [mul_nonneg (mul_nonneg (ht z).1 (sub_nonneg.mpr (ht z).2)) (sq_nonneg (x-y))]

end City

end

end BH

end

/-!
## First moments of the interpolated charges under the canonical law
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

theorem _root_.BH.Law.const_mul_avg {Ω : Type} [Fintype Ω]
    {c : ℝ} {A : Law Ω} {u v : Ω → ℝ}
    (he : ∀ x, u x = c * v x) : A.avg u = c * A.avg v := by
  rw [funext he]
  exact A.smul _ _

variable {S : Finset (Post m)} {v : Cell m} (K : C.Keys)
  (P : C.D.Cable S (home v)) (a : C.Book)

theorem read_together {x z : Site L} {c : ℝ} {f k : Fin N → BH.Field L N}
    (h : ∀ i Y, Y i = x → f i Y = c * k i (Function.update Y i z)) :
    C.readAt K P a x f = c * C.readAt K P a z k := by
  unfold readAt Table.reception
  refine @Law.const_mul_avg (Post m → Fin N) (@Pi.instFintype _ _ (fun _ _ => propDecidable _) _ _) _ _ _ _ ?_
  intro p
  unfold Cable.common seated Law.chair Law.tally
  refine @Law.const_mul_avg (Labels L N) (@Pi.instFintype _ _ (fun _ _ => propDecidable _) _ _) _ _ _ _ ?_
  intro X
  rw [Subsingleton.elim (show DecidableEq (Fin N) from fun _ _ => propDecidable _)
     (inferInstance : DecidableEq (Fin N))]
  let i := p P.start
  let J := S.image p
  let Y (w) := patch J (Function.update X i w) (C.F.inspect a)
  have hi : i ∈ J := mem_image_of_mem p P.in_set
  have he : Y x i = x := by simp [Y,patch,hi]
  have hu : Function.update (Y x) i z = Y z := by
    ext j
    by_cases hj : j = i
    · simp [hj,Y,patch,hi]
    simp [Y,patch,hj]
  exact (show f i (Y x) = c * k i (Y z) by simpa only [hu] using h i (Y x) he)

theorem read_site (θ : Site L → ℝ) (z : Site L) :
    C.readAt K P a z (fun i Y => θ (Y i)) = θ z := by
  have hh := C.read_together K P a (x := z) (z := z) (c := θ z)
    (f := fun i Y => θ (Y i)) (k := fun _ _ => 1) fun _ _ hi => by rw [hi,mul_one]
  rw [hh,readAt,Table.reception_one,mul_one]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

def measureAt (θ : Site L → ℝ) (W : C.Pay) :=
  C.paid fun a => ∑ i, W a i * θ (C.F.inspect a i)

def tileMass (θ : Site L → ℝ) (x : Cell m) := rho L N * ∑ z ∈ C.P.tiles x, θ z

theorem tileMass_nn {θ : Site L → ℝ} (ht : ∀ z, 0 ≤ θ z) (x : Cell m) :
    0 ≤ C.tileMass θ x := mul_nonneg C.cert.scale.ρ.le (sum_nonneg fun z _ => ht z)

theorem tileMass_both {θ φ : Site L → ℝ} (ht : ∀ z, θ z + φ z = 1) (x : Cell m) :
    C.tileMass θ x + C.tileMass φ x = C.weightAt x := by
  rw [tileMass,tileMass,← mul_add,← sum_add_distrib]
  simp only [ht,sum_const,nsmul_eq_mul,mul_one]
  rw [mul_comm];rfl

theorem measure_delivery {x : Cell m} (J : C.Delivery x) (θ : Site L → ℝ) :
    C.measureAt θ J.pay =
      C.paid (fun a => lit (J.available (C.key a))*C.tileMass θ x) := by
  let f : Fin N → BH.Field L N := fun i Y => θ (Y i)
  have hf (i j : Fin N) (Y : Labels L N) : f i Y = f j (Y ∘ Equiv.swap i j) :=
    by simp [f]
  have hh (K : C.Keys) :
      C.audit K (fun a => ∑ i, J.pay a i * θ (C.F.inspect a i)) =
      C.audit K (fun a => lit (J.available (C.key a))*C.tileMass θ x) := by
    apply (J.first f hf K).trans
    apply C.audit_eq
    intro a ha
    rw [show C.key a = K from C.D.lot_stub C.F ha,J.result_eq]
    simp only [f,C.read_site,tileMass,lit,ite_mul,one_mul,zero_mul]
  exact (C.paid_le fun K => (hh K).le).antisymm (C.paid_le fun K => (hh K).ge)

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (σ : Equiv.Perm Axis) (d : Axis) (s o : Bool) (x : Cell m)

theorem ticket_chance (r : Rider m) :
    lit (visits σ d (atGate σ d o x) s (ride r)) * (1-1/10^32) ≤
      C.cert.reports.prob (fun a => (C.ticket σ d s o x r).available (C.key a)) := by
  rw [lit]
  split
  next he =>
    rw [one_mul]
    apply C.complement
    apply le_trans _ (C.seldom σ (ride r) (ride_slow _) (axis σ (atGate σ d o x)))
    apply Law.prob_le
    intro a ha
    by_contra! hb
    exact ha ⟨hb.1,(C.direct hb.2).mpr he⟩
  rw [zero_mul]
  exact Law.prob_nn _ _

theorem atPort_lower {θ : Site L → ℝ} (ht : ∀ z, 0 ≤ θ z) :
    9999/10000 * intensityAt m d s * C.tileMass θ x * sectorZ L N g β ≤
      C.measureAt θ (C.atPort σ d s o x) := by
  have he : C.measureAt θ (C.atPort σ d s o x) =
      Fintype.card (Floor m) * uniform (fun r => C.measureAt θ (C.ticket σ d s o x r).pay) := by
    simp only [measureAt,atPort,blend,mul_assoc,← uniform_mul,← uniform_sum,← mul_sum,
      C.paid_scale,C.paid_uniform]
  rw [he,← rider_total σ d (atGate σ d o x) s]
  let w := C.tileMass θ x
  let Z := sectorZ L N g β
  have hh (r : Rider m) :
      (if visits σ d (atGate σ d o x) s (ride r) then (1:ℝ) else 0) * (9999/10000*w*Z) ≤
        C.measureAt θ (C.ticket σ d s o x r).pay := by
    rw [C.measure_delivery]
    apply le_trans _ (C.paid_lower (C.ticket_chance σ d s o x r) (C.tileMass_nn ht x))
    have hx := mul_nonneg (C.tileMass_nn ht x) (sector_pos L N g β).le
    unfold lit w Z
    split <;> linarith only [hx]
  have hu := mul_le_mul_of_nonneg_left (uniform_mono hh) (Nat.cast_nonneg (α := ℝ)
    (Fintype.card (Floor m)))
  rw [uniform_mul] at hu
  apply le_trans _ hu
  unfold w Z
  exact le_of_eq (by ring)

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (σ : Equiv.Perm Axis) (d : Axis) (s o : Bool) (x : Cell m)

theorem receipts_mass {θ : Site L → ℝ} (ht : ∀ z, 0 ≤ θ z) :
    9999/10000 * intensityAt m d s * (∑ x, C.tileMass θ x) * sectorZ L N g β ≤
      C.measureAt θ (C.receipts σ d s o) := by
  rw [mul_sum,sum_mul]
  apply le_trans (sum_le_sum fun y _ => C.atPort_lower σ d s o y ht)
  apply le_of_eq
  simp only [measureAt,← C.paid_sum,receipts,together,sum_mul]
  apply congrArg C.paid
  ext a
  rw [sum_comm]

theorem portion_mass {θ : Site L → ℝ} (ht : ∀ z, 0 ≤ θ z ∧ θ z ≤ 1) :
    9999/10000 * intensityAt m d s * C.total ≤
      tagAvg C.D C.F β (C.portionAt σ d s θ) := by
  let φ := fun z => 1-θ z
  have hh (z) : θ z + φ z = 1 := by unfold φ;ring
  have he : tagAvg C.D C.F β (C.portionAt σ d s θ) =
      C.measureAt θ (C.receipts σ d s true) + C.measureAt φ (C.receipts σ d s false) := by
    simp only [measureAt,paid,tagAvg,portionAt,sum_add_distrib,add_mul]
    simp only [φ,mul_comm]
  rw [he]
  apply le_trans _ (add_le_add (C.receipts_mass σ d s true fun z => (ht z).1)
    (C.receipts_mass σ d s false (θ := φ) fun z => sub_nonneg.mpr (ht z).2))
  rw [← add_mul,← mul_add,← sum_add_distrib]
  simp only [C.tileMass_both hh,C.wt_sum,total,mul_assoc,le_refl]

theorem portion_nn {θ : Site L → ℝ} (ht : ∀ z, 0 ≤ θ z ∧ θ z ≤ 1)
    (a : C.Book) (i : Fin N) : 0 ≤ C.portionAt σ d s θ a i := by
  have hu (o) : 0 ≤ C.receipts σ d s o a i :=
    sum_nonneg fun _ _ => C.blend_nn _ (Nat.cast_nonneg _) _ _
  exact add_nonneg (mul_nonneg (ht _).1 (hu _)) (mul_nonneg
    (sub_nonneg.mpr (ht _).2) (hu _))

end City

end

end BH

end

/-!
## Projection with signed transverse flows and a uniform resistance budget
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

def scaledQuote (p z w v c : ℝ) :=
  (1+1/10^8)*((51/350)*(p^2*v - 2*p*c*w + (p+3/10^5)*c^2*z) +
    51*(6/10^8*c^2*z) + 2*p^2*c*w - p^2*((1-1/10^8)*c^2*z))

theorem scaledQuote_bound {p z w v c y : ℝ} (hp : 397/10000 ≤ p) (hu : p ≤ 45/1000)
    (hz : 0 ≤ z) (hc : 0 ≤ c) (hw : 9999/10000*c*z ≤ w)
    (hv : p*v ≤ (1051/1000*c^2 + 32/10^11)*z)
    (hq : p^2*y ≤ scaledQuote p z w v c) :
    y ≤ (1194/1000*c^2 + 2/10^9)*z := by
  have hp' : 0 < p := by linarith only [hp]
  have h₁ : 0 ≤ 51/350*2*p-2*p^2 := by nlinarith only [hu,hp']
  have h₂ : (1+1/10^8)*(51/350*p) ≤ 368/100*p^2 := by nlinarith only [hp,hp']
  have h₃ : (1+1/10^8)*((51/350)*(p-2*p*(9999/10000)+(p+3/10^5)) +
      51*(6/10^8)+2*p^2*(9999/10000)-p^2*(1-1/10^8)) ≤ 1006/1000*p^2 := by
    nlinarith only [hp]
  apply le_of_mul_le_mul_left _ (pow_pos hp' 2)
  unfold scaledQuote at hq
  linarith only [hq,mul_le_mul_of_nonneg_left hw (mul_nonneg h₁ hc),
    mul_le_mul_of_nonneg_left hv hp'.le,
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sq_nonneg c) hz),
    mul_le_mul_of_nonneg_right h₂ hz,mul_le_mul_of_nonneg_right h₃ (mul_nonneg (sq_nonneg c) hz),
    mul_nonneg (sq_nonneg p) hz,mul_nonneg (sq_nonneg p) (mul_nonneg (sq_nonneg c) hz)]

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (W : C.Pay) (r t : ℝ)

def enlarge : C.Pay := fun a i => r * W a i

theorem tag_enlarge :
    tagAvg C.D C.F β (C.enlarge W r) = r * tagAvg C.D C.F β W := by
  simp only [tagAvg,enlarge,← mul_sum,mul_assoc]

theorem tag_sq :
    tagAvg C.D C.F β (fun a i => C.enlarge W r a i ^ 2) =
      r^2 * tagAvg C.D C.F β (fun a i => W a i ^ 2) := by
  simp only [tagAvg,enlarge,mul_pow,← mul_sum,mul_assoc]

theorem projected_enlarge :
    second g β t (face C.D C.F β t (C.enlarge W r)) =
      r^2 * second g β t (face C.D C.F β t W) := by
  have he (M Y i) :
      face C.D C.F β t (C.enlarge W r) M Y i = r * face C.D C.F β t W M Y i := by
    simp only [face,enlarge,mul_assoc,← mul_sum]
  simp only [second,he,mul_pow,mul_div_assoc,← mul_sum]

theorem scaled_bound (ht : C.D.Stable C.F N β t) (hw : C.P.district.OnlySelf C.F home W) :
    C.chanceTag^2 * second g β t (face C.D C.F β t W) ≤
      scaledQuote C.chanceTag C.total (tagAvg C.D C.F β W)
        (tagAvg C.D C.F β (fun a i => W a i ^ 2)) r := by
  suffices hh : ∀ c : ℝ, c ≠ 0 →
      C.chanceTag^2 * second g β t (face C.D C.F β t W) ≤
        scaledQuote C.chanceTag C.total (tagAvg C.D C.F β W)
          (tagAvg C.D C.F β (fun a i => W a i ^ 2)) c by
    by_cases hr : r = 0
    · subst r
      have hc : Continuous (scaledQuote C.chanceTag C.total (tagAvg C.D C.F β W)
          (tagAvg C.D C.F β (fun a i => W a i ^ 2))) := by unfold scaledQuote;fun_prop
      apply ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0))
      filter_upwards [self_mem_nhdsWithin] with c h
      exact hh c (ne_of_gt h)
    exact hh _ hr
  intro c hc
  have hi : C.P.district.OnlySelf C.F home (C.enlarge W c⁻¹) :=
    fun a i h => by rw [enlarge,hw a i h,mul_zero]
  have he := hi.total_cost ht C.P.principal C.range_ok
  rw [C.tag_sq,C.tag_enlarge,C.projected_enlarge] at he
  apply le_of_mul_le_mul_right _ (inv_pos.mpr (sq_pos_of_ne_zero hc))
  unfold scaledQuote chanceTag total
  convert he using 1 <;> field_simp

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (t : ℝ) (σ : Equiv.Perm Axis) (d : Axis) (tail : Bool)

abbrev Record (L N : ℕ) := Fock L N → Labels L N → Fin N → ℝ

def volumeSum (W : Record L N) := ∑ M, ∑ Y, ∑ i, W M Y i

def receiptView (s : Bool) : Record L N :=
  face C.D C.F β t (C.portionAt σ d s (C.P.fractionAt (σ d) tail))

def signedView : Record L N :=
  fun M Y i => C.receiptView t σ d tail true M Y i - C.receiptView t σ d tail false M Y i

def flow : Record L N :=
  fun M Y i => C.P.factorAt (σ d) (Y i) * C.signedView t σ d tail M Y i

theorem receiptView_lb (s : Bool) :
    9999/10000 * intensityAt m d s * C.total ≤ volumeSum (C.receiptView t σ d tail s) := by
  rw [volumeSum,receiptView,face_total]
  exact C.portion_mass σ d s (C.P.fraction_range _ _)

theorem receiptView_nn (ht : C.D.Stable C.F N β t) (s : Bool)
    (M : Fock L N) (Y : Labels L N) (i : Fin N) : 0 ≤ C.receiptView t σ d tail s M Y i :=
  sum_nonneg fun a _ => mul_nonneg (C.portion_nn σ d s (C.P.fraction_range _ _) a i)
    (ht.nonneg _ _ _)

theorem receiptView_cost (ht : C.D.Stable C.F N β t) (s : Bool) :
    second g β t (C.receiptView t σ d tail s) ≤
      (1194/1000 * intensityAt m d s ^ 2 + 2/10^9)*C.total := by
  apply scaledQuote_bound (C.P.principal.port C.F).1 (C.P.principal.port C.F).2
    C.total_pos.le (intensity_nn _ _ _) (C.portion_mass σ d s (C.P.fraction_range (σ d) tail))
    (C.portion_cost σ d s (C.P.fraction_range (σ d) tail))
  exact C.scaled_bound _ _ t ht (C.portion_self _ _ _ _)

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (t : ℝ) (σ : Equiv.Perm Axis) (d : Axis) (tail : Bool)

theorem long_zero (M : Fock L N) (Y : Labels L N) (i : Fin N) :
    C.receiptView t σ 0 tail false M Y i = 0 := by
  have he (o : Bool) (x : Cell m) (a : C.Book) (r : Rider m) :
      ¬(C.ticket σ 0 false o x r).available (C.key a) := by
    intro hh
    have h : (1:ℝ) = -1 := hh.2.2
    norm_num at h
  have hu (o : Bool) (x : Cell m) (a : C.Book) (r : Rider m) :
      (C.ticket σ 0 false o x r).pay a i = 0 := by
    simp only [Delivery.pay,Delivery.raw,dite_eq_right (he o x a r),ite_self]
  simp only [receiptView,face,portionAt,receipts,together,atPort,blend,hu,uniform_const,
    mul_zero,zero_mul,sum_const_zero,add_zero]

theorem work (ht : C.D.Stable C.F N β t) :
    9999/10000 * C.total ≤ volumeSum (C.flow t σ 0 tail) := by
  have hh := C.receiptView_lb t σ 0 tail true
  rw [(intensity_long m).1,mul_one] at hh
  apply hh.trans
  apply sum_le_sum
  intro M _
  apply sum_le_sum
  intro Y _
  apply sum_le_sum
  intro i _
  rw [flow,signedView,C.long_zero,sub_zero]
  exact le_mul_of_one_le_left (C.receiptView_nn t σ 0 tail ht _ _ _ _) (C.P.factor_range _ _).1

theorem long_cost (ht : C.D.Stable C.F N β t) :
    second g β t (C.signedView t σ 0 tail) ≤ 1195/1000*C.total := by
  have hh := C.receiptView_cost t σ 0 tail ht true
  rw [(intensity_long m).1,one_pow] at hh
  simp only [second,signedView,C.long_zero,sub_zero]
  exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num) C.total_pos.le)

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (t : ℝ) (σ : Equiv.Perm Axis) (d : Axis) (tail : Bool)

theorem signed_price (u v e : ℝ) {p : ℝ} (hp : 0 < p) :
    (u-v)^2 / p ≤ 2*(u^2/p+v^2/p)-4*e*(u+v)+4*e^2*p := by
  field_simp
  linarith only [sq_nonneg (u+v-2*e*p)]

theorem side_cost (ht : C.D.Stable C.F N β t) (hd : d ≠ 0) :
    second g β t (C.signedView t σ d tail) ≤ 13/1000*C.total := by
  let V := C.receiptView t σ d tail
  let e := intensityAt m d true
  have h := sum_le_sum (s := univ) fun (M : Fock L N) _ => sum_le_sum (s := univ) fun Y _ =>
    sum_le_sum (s := univ) fun i _ => signed_price (V true M Y i) (V false M Y i) e (ht.joint M Y)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,joint_sum] at h
  have hm : 3 ≤ m := by have := C.P.size;omega
  have hu : intensityAt m d false = e := intensity_side hm hd false
  have he : e^2 ≤ (1/8:ℝ)^2 :=
    pow_le_pow_left₀ (intensity_nn _ _ _) (lateral_max hm C.P.even hd _) _
  have hl (s : Bool) : 9999/10000 * e * C.total ≤ volumeSum (V s) := by
    have hh := C.receiptView_lb t σ d tail s
    cases s
    · rw [hu] at hh;exact hh
    exact hh
  have hk (s : Bool) :
      second g β t (V s) ≤ (1194/1000*e^2+2/10^9)*C.total := by
    have hh := C.receiptView_cost t σ d tail ht s
    cases s
    · rw [hu] at hh;exact hh
    exact hh
  change second g β t (C.signedView t σ d tail) ≤
    2*(second g β t (V true)+second g β t (V false)) -
      4*e*(volumeSum (V true)+volumeSum (V false)) + 4*e^2*C.total at h
  have hn : 0 ≤ e := intensity_nn _ _ _
  linarith only [h,hk true,hk false,mul_le_mul_of_nonneg_left (hl true) hn,
    mul_le_mul_of_nonneg_left (hl false) hn,mul_le_mul_of_nonneg_right he C.total_pos.le,
    C.total_pos]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (t : ℝ) (σ : Equiv.Perm Axis) (d : Axis) (tail : Bool)

theorem flow_cost (ht : C.D.Stable C.F N β t) :
    second g β t (C.flow t σ d tail) ≤
      1004/1000 * second g β t (C.signedView t σ d tail) := by
  simp only [second,flow,mul_sum,mul_pow,← mul_div_assoc]
  apply sum_le_sum
  intro M _
  apply sum_le_sum
  intro Y _
  apply sum_le_sum
  intro i _
  apply div_le_div_of_nonneg_right _ (ht.joint _ _).le
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hh := C.P.factor_range (σ d) (Y i)
  exact (pow_le_pow_left₀ (zero_le_one.trans hh.1) hh.2 2).trans (by norm_num)

theorem flow_total (ht : C.D.Stable C.F N β t) :
    ∑ d, second g β t (C.flow t σ d tail) ≤ 123/100*C.total := by
  have he := sum_le_sum (s := univ) fun d _ => C.flow_cost t σ d tail ht
  rw [← mul_sum] at he
  apply he.trans
  rw [Fin.sum_univ_three]
  linarith only [C.long_cost t σ tail ht,C.side_cost t σ 1 tail ht (by decide),
    C.side_cost t σ 2 tail ht (by decide),C.total_pos]

end City

end

end BH

end

/-!
## Conservation and physical one-step identities for symmetric observables
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (t : ℝ) (M : Fock L N) (σ : Equiv.Perm Axis) (d : Axis) (s o : Bool)
  (f : Fin N → BH.Field L N)
  (hf : ∀ i j Y, f i Y = f j (Y ∘ Equiv.swap i j))

abbrev Stream := Rider m → C.Book → Site L → ℝ

def through (V : C.Stream) :=
  (Fintype.card (Floor m):ℝ) * uniform (fun r : Rider m =>
    ∑ a : C.Book, (lit (C.openLoop σ r (C.key a)) * rho L N *
      (∑ z, V r a z * C.readAt (C.key a) (C.loopCable σ r (C.key a)) a z f)) *
        C.D.assemble C.F β t M a)

def sample (θ : Site L → ℝ) : Fin N → BH.Field L N :=
  fun i Y => θ (Y i) * f i Y

def hits (θ : Site L → ℝ) : C.Stream := fun r a z =>
  lit (visits σ d (atGate σ d o (C.P.atCell z)) s (C.loopRoute σ r (C.key a))) * θ z

include hf in
theorem ticket_value (x : Cell m) (r : Rider m) (θ : Site L → ℝ) :
    C.evaluate t M (C.ticket σ d s o x r).pay (sample f θ) =
      ∑ a : C.Book, (lit (C.openLoop σ r (C.key a))*rho L N*
        (∑ z ∈ C.P.tiles x, C.hits σ d s o θ r a z *
          C.readAt (C.key a) (C.loopCable σ r (C.key a)) a z f))*C.D.assemble C.F β t M a := by
  have hs (i j : Fin N) (Y : Labels L N) :
      sample f θ i Y = sample f θ j (Y ∘ Equiv.swap i j) := by
    rw [sample,sample,hf i j Y]
    simp
  rw [evaluate,Delivery.first_real _ _ _ _ hs]
  apply sum_congr rfl
  intro a _
  rw [Delivery.result_eq]
  apply congrArg (· * C.D.assemble C.F β t M a)
  let K := C.key a
  let J := C.ticket σ d s o x r
  have he (z : Site L) : C.readAt (C.key a) ((C.ticket σ d s o x r).cable (C.key a)) a z (sample f θ) =
      θ z * C.readAt K (C.loopCable σ r K) a z f := by
    apply C.read_together K (C.loopCable σ r K) a
    intro i Y hy
    rw [sample,← hy,Function.update_eq_self]
  have hh (z : Site L) (hz : z ∈ C.P.tiles x) : C.hits σ d s o θ r a z =
      lit (C.traverses K σ d (atGate σ d o x) s (ride r)) * θ z := by
    rw [hits,C.P.mem_tiles.mp hz];rfl
  rw [sum_congr rfl fun z hz => congrArg (· * _) (hh z hz)]
  have ha : J.available K ↔ C.openLoop σ r K ∧
      C.traverses K σ d (atGate σ d o x) s (ride r) := Iff.rfl
  simp only [he]
  simp only [show C.key a = K from rfl,show C.ticket σ d s o x r = J from rfl,ha,lit]
  split_ifs <;> simp_all only [and_self,not_true_eq_false,false_and,not_false_eq_true,true_and,
    one_mul,zero_mul,sum_const_zero,mul_zero]
  rfl

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (t : ℝ) (M : Fock L N) (σ : Equiv.Perm Axis) (d : Axis) (s o : Bool)
  (f : Fin N → BH.Field L N)
  (hf : ∀ i j Y, f i Y = f j (Y ∘ Equiv.swap i j))

include hf in
theorem receipts_value (θ : Site L → ℝ) :
    C.evaluate t M (C.receipts σ d s o) (sample f θ) =
    C.through t M σ f (C.hits σ d s o θ) := by
  rw [receipts,C.evaluate_together]
  simp only [atPort,C.evaluate_blend,C.ticket_value t M σ d s o f hf,← mul_sum,
    ← uniform_sum]
  unfold through
  apply congrArg (_ * ·)
  apply congrArg uniform
  ext r
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_mul,← mul_sum,← C.P.tile_partition]

theorem through_add (V W : C.Stream) :
    C.through t M σ f (fun r a z => V r a z + W r a z) =
      C.through t M σ f V + C.through t M σ f W := by
  simp only [through,add_mul,mul_add,sum_add_distrib,uniform_add]

theorem through_sub (V W : C.Stream) :
    C.through t M σ f (fun r a z => V r a z - W r a z) =
      C.through t M σ f V - C.through t M σ f W := by
  simp only [through,sub_mul,mul_sub,sum_sub_distrib,uniform_sub]

theorem through_sum (V : Axis → C.Stream) :
    C.through t M σ f (fun r a z => ∑ d, V d r a z) = ∑ d, C.through t M σ f (V d) := by
  simp only [through,← mul_sum,← uniform_sum]
  apply congrArg (_ * ·)
  apply congrArg uniform
  ext r
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_mul,← mul_sum]
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset (Site L))) (t := (univ : Finset Axis))]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (t : ℝ) (M : Fock L N) (σ : Equiv.Perm Axis) (d : Axis) (s o : Bool)
  (f : Fin N → BH.Field L N)
  (hf : ∀ i j Y, f i Y = f j (Y ∘ Equiv.swap i j))

variable (tail : Bool)

def deliveryStream : C.Stream :=
  let j := σ d
  fun r a z => C.hits σ d s true
      (fun w => C.P.factorAt j w * C.P.fractionAt j tail w) r a z +
    C.hits σ d s false
      (fun w => C.P.factorAt j w * (1-C.P.fractionAt j tail w)) r a z

def stream : C.Stream := fun r a z =>
  C.P.channel (σ d) tail z (currentAt σ (C.loopRoute σ r (C.key a)) d)

include hf in
theorem signed_port :
    (∑ Y, ∑ i, C.receiptView t σ d tail s M Y i *
      (C.P.factorAt (σ d) (Y i)*f i Y)) =
    C.through t M σ f (C.deliveryStream σ d s tail) := by
  let j := σ d
  let θ := C.P.fractionAt j tail
  let ψ := C.P.factorAt j
  let p := fun w => ψ w * θ w
  let q := fun w => ψ w * (1-θ w)
  change (∑ Y, ∑ i, face C.D C.F β t (C.portionAt σ d s θ) M Y i * sample f ψ i Y) =
    C.through t M σ f (fun r a z => C.hits σ d s true p r a z +
      C.hits σ d s false q r a z)
  rw [C.evaluate_face,C.through_add,← C.receipts_value t M σ d s true f hf,
    ← C.receipts_value t M σ d s false f hf]
  unfold evaluate
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← add_mul,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [portionAt,sample,p,q]
  ring

theorem deliveryStream_sub (r : Rider m) (a : C.Book) (z : Site L) :
    C.deliveryStream σ d true tail r a z - C.deliveryStream σ d false tail r a z =
      C.stream σ d tail r a z := by
  have he (x : Cell m) : atGate σ d false x = x - neighbor m (σ d) := by
    simp only [atGate,inlet,Bool.false_eq_true,ite_false,sub_eq_add_neg,add_comm]
  simp only [deliveryStream,hits,he,show ∀ x : Cell m, atGate σ d true x = x by
    intro x;simp [atGate,inlet],stream,Mesh.channel,currentAt]
  ring

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (t : ℝ) (M : Fock L N) (σ : Equiv.Perm Axis) (d : Axis) (s o : Bool)
  (f : Fin N → BH.Field L N)
  (hf : ∀ i j Y, f i Y = f j (Y ∘ Equiv.swap i j))

include hf in
theorem flow_eval (tail : Bool) :
    (∑ Y, ∑ i, C.flow t σ d tail M Y i * f i Y) = C.through t M σ f (C.stream σ d tail) := by
  have he : C.stream σ d tail = fun r a z =>
      C.deliveryStream σ d true tail r a z - C.deliveryStream σ d false tail r a z :=
    funext fun r => funext fun a => funext fun z => (C.deliveryStream_sub _ _ _ _ _ _).symm
  rw [he,C.through_sub,← C.signed_port t M σ d true f hf,
    ← C.signed_port t M σ d false f hf,← sum_sub_distrib]
  apply sum_congr rfl
  intro Y _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [flow,signedView]
  ring

include hf in
theorem flow_balance :
    (∑ d, ∑ Y, ∑ i, C.flow t σ d true M Y i * f i Y) =
     ∑ d, ∑ Y, ∑ i, C.flow t σ d false M Y i * f i Y := by
  simp only [fun d => C.flow_eval t M σ d f hf]
  rw [← C.through_sum t M σ f (fun d => C.stream σ d true),
    ← C.through_sum t M σ f (fun d => C.stream σ d false)]
  apply congrArg (C.through t M σ f)
  ext r a z
  exact channel_balance C.P σ _ z

theorem step_update (j : Axis) (i : Fin N) (Y : Labels L N) :
    Y + delta i j = Function.update Y i (Y i + step L j) := by
  ext k
  by_cases hk : k = i
  · simp [hk,delta]
  simp [hk,delta]

theorem through_step :
    C.through t M σ (fun i Y => f i (Y+delta i (σ d))) (C.stream σ d true) =
      C.through t M σ f (C.stream σ d false) := by
  unfold through
  apply congrArg (_ * ·)
  apply congrArg uniform
  ext r
  apply sum_congr rfl
  intro a _
  congr 2
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (step L (σ d)))]
  simp only [Equiv.coe_addRight]
  apply sum_congr rfl
  intro z _
  rw [stream,stream,C.P.channel_next]
  congr 1
  conv_rhs => rw [← one_mul (C.readAt _ _ _ _ _)]
  apply C.read_together
  intro i Y hy
  rw [step_update,hy,one_mul]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (t : ℝ) (M : Fock L N) (σ : Equiv.Perm Axis) (d : Axis) (s o : Bool)
  (f : Fin N → BH.Field L N)
  (hf : ∀ i j Y, f i Y = f j (Y ∘ Equiv.swap i j))

theorem step_perm (Y : Labels L N) (j : Axis) (e : Equiv.Perm (Fin N)) (i : Fin N) :
    Y ∘ e + delta i j = (Y + delta (e i) j) ∘ e := by
  rw [step_update,step_update,Function.update_comp_eq_of_injective Y e.injective]
  rfl

theorem step_swap (Y : Labels L N) (a : Axis) (i j : Fin N) :
    Y ∘ Equiv.swap i j + delta j a = (Y + delta i a) ∘ Equiv.swap i j := by
  rw [step_perm,Equiv.swap_apply_right]

include hf in
theorem flow_step :
    (∑ Y, ∑ i, C.flow t σ d true M Y i * f i (Y+delta i (σ d))) =
     ∑ Y, ∑ i, C.flow t σ d false M Y i * f i Y := by
  have he (i j : Fin N) (Y : Labels L N) :
      f i (Y+delta i (σ d)) = f j (Y ∘ Equiv.swap i j + delta j (σ d)) := by
    rw [step_swap]
    exact hf i j _
  rw [C.flow_eval t M σ d _ he true,C.flow_eval t M σ d f hf false,C.through_step]

end City

end

end BH

end

/-!
## Symmetrization gives a pointwise circulation without increasing its cost
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

open District

namespace City

def witness (Y : Labels L N) (i j : Fin N) (Z : Labels L N) :=
  uniform fun e : Equiv.Perm (Fin N) => lit (Z = Y ∘ e ∧ e j = i)

def central (W : Record L N) : Record L N := fun M Y i =>
  uniform fun e : Equiv.Perm (Fin N) => W M (Y ∘ e) (e.symm i)

theorem witness_swap (Y : Labels L N) (i j k : Fin N) (Z : Labels L N) :
    witness Y i j Z = witness Y i k (Z ∘ Equiv.swap j k) := by
  unfold witness
  conv_rhs => rw [← uniform_perm _ (Equiv.mulRight (Equiv.swap j k))]
  apply congrArg uniform
  ext e
  have he : Z ∘ Equiv.swap j k = Y ∘ (e*Equiv.swap j k : Equiv.Perm (Fin N)) ↔
      Z = Y ∘ e := by
    constructor
    · intro h
      funext a
      obtain ⟨b,rfl⟩ := (Equiv.swap j k).surjective a
      exact congrFun h b
    intro h
    rw [h];rfl
  simp only [Equiv.coe_mulRight,he,Equiv.Perm.mul_apply,Equiv.swap_apply_right]

theorem step_back (Y : Labels L N) (j : Axis) (e : Equiv.Perm (Fin N)) (i : Fin N) :
    (Y - delta (e i) j) ∘ e = Y ∘ e - delta i j := by
  rw [eq_sub_iff_add_eq,step_perm,sub_add_cancel]

theorem witness_step (Y : Labels L N) (i j : Fin N) (Z : Labels L N) (d : Axis) :
    witness Y i j (Z + delta j d) = witness (Y-delta i d) i j Z := by
  apply congrArg uniform
  ext e
  by_cases he : e j = i
  · subst i
    rw [step_back,eq_sub_iff_add_eq]
  simp [he]

end City

end

section

open District

namespace City

theorem central_eq (W : Record L N) (M : Fock L N) (Y : Labels L N) (i : Fin N) :
    (∑ Z, ∑ j, W M Z j * witness Y i j Z) = central W M Y i := by
  simp only [witness,central,← uniform_scale,← uniform_sum]
  apply congrArg uniform
  ext e
  have hh (Z : Labels L N) (j : Fin N) :
      W M Z j * lit (Z = Y ∘ e ∧ e j = i) =
      if Z = Y ∘ e then (if j = e.symm i then W M Z j else 0) else 0 := by
    by_cases hz : Z = Y ∘ e <;> by_cases hj : e j = i <;>
      simp [lit,hz,Equiv.eq_symm_apply,hj]
  simp only [hh]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,ite_true]

theorem central_test (W : Record L N) (M : Fock L N) (Y : Labels L N) :
    (∑ Z, ∑ j, W M Z j * (∑ i, witness Y i j Z)) = ∑ i, central W M Y i := by
  simp only [← central_eq,mul_sum]
  conv_lhs =>
    arg 2;ext j
    rw [sum_comm]
  rw [sum_comm]

theorem weight_invariant (W : Record L N) (e : Equiv.Perm (Fin N)) :
    volumeSum (fun M Y i => W M (Y ∘ e) (e.symm i)) = volumeSum W := by
  apply sum_congr rfl
  intro M _
  simp only [Equiv.sum_comp]
  exact Equiv.sum_comp (e.symm.arrowCongr (Equiv.refl (Site L))) (fun Y => ∑ i, W M Y i)

theorem central_mass (W : Record L N) : volumeSum (central W) = volumeSum W := by
  simp only [volumeSum,central,← uniform_sum]
  apply Eq.trans _ (uniform_const (Equiv.Perm (Fin N)) _)
  exact congrArg uniform (funext fun e => weight_invariant W e)

end City

end

section

open District

namespace City

theorem central_sq {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (uniform f)^2 ≤ uniform fun x => f x ^ 2 := by
  have he := uniform_mono (fun x => show 2*uniform f*f x - (uniform f)^2 ≤ f x ^ 2 from
    by linarith only [sq_nonneg (f x-uniform f)])
  rw [uniform_sub,uniform_scale,uniform_const] at he
  linarith only [he]

theorem central_price (W : Record L N) (g β t : ℝ) (hp : ∀ M Y, 0 < joint (N := N)
    (L := L) g β t M Y) : second g β t (central W) ≤ second g β t W := by
  let V : Record L N := fun M Y i => W M Y i ^ 2 / joint g β t M Y
  have he (M Y i) : central W M Y i ^ 2 / joint g β t M Y ≤ central V M Y i := by
    apply le_trans (div_le_div_of_nonneg_right (central_sq _) (hp M Y).le)
    simp only [central,V,joint,boltz_perm,div_eq_mul_inv,uniform_mul]
    exact le_rfl
  apply le_trans _ (central_mass V).le
  exact sum_le_sum fun M _ => sum_le_sum fun Y _ => sum_le_sum fun i _ => he M Y i

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (t : ℝ) (σ : Equiv.Perm Axis) (d : Axis) (tail : Bool)

def balanced := central (C.flow t σ d tail)

theorem balanced_price (ht : C.D.Stable C.F N β t) :
    ∑ d, second g β t (C.balanced t σ d tail) ≤ 123/100*C.total :=
  (sum_le_sum (s := univ) fun _ _ => central_price _ g β t ht.joint).trans
    (C.flow_total t σ tail ht)

theorem balanced_work (ht : C.D.Stable C.F N β t) :
    9999/10000 * C.total ≤ volumeSum (C.balanced t σ 0 tail) := by
  rw [balanced,central_mass]
  exact C.work t σ tail ht

theorem balanced_edge (M : Fock L N) (Y : Labels L N) (i : Fin N) :
    C.balanced t σ d true M (Y-delta i (σ d)) i = C.balanced t σ d false M Y i := by
  have he := C.flow_step t M σ d (witness Y i) (witness_swap Y i)
  simp only [witness_step,central_eq] at he
  exact he

theorem balanced_closed (M : Fock L N) (Y : Labels L N) :
    ∑ d, ∑ i, C.balanced t σ d true M Y i = ∑ d, ∑ i, C.balanced t σ d false M Y i := by
  have he := C.flow_balance t M σ (fun j Z => ∑ i, witness Y i j Z)
    (fun j k Z => sum_congr rfl fun i _ => witness_swap Y i j k Z)
  simp only [central_test] at he
  exact he

end City

end

end BH

end

/-!
## A finite-volume circulation in the heat-kernel normalization
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (t : ℝ) (σ : Equiv.Perm Axis) (d : Axis) (tail : Bool)

def normalizer (N : ℕ) (β : ℝ) := Real.exp (-β*(6*N))

theorem norm_gt (N : ℕ) (β : ℝ) : 0 < normalizer N β := Real.exp_pos _

theorem total_norm : C.total = normalizer N β * (N * Z L N g β) := by
  rw [total,sectorZ,ext_total,normalizer,mul_left_comm]

def network (M : Fock L N) : Flux L N :=
  fun a i Y => C.balanced t σ (σ.symm a) true M Y i / normalizer N β

theorem network_closed (M : Fock L N) (Y : Labels L N) :
    divergence (C.network t σ M) Y = 0 := by
  rw [divergence,← Equiv.sum_comp σ]
  simp only [network,Equiv.symm_apply_apply,C.balanced_edge,← sub_div,← sum_div,
    sum_sub_distrib,C.balanced_closed,sub_self,zero_div]

theorem network_work (ht : C.D.Stable C.F N β t) :
    997/1000*(N*Z L N g β) ≤ ∑ M, ∑ i, ∑ Y, C.network t σ M (σ 0) i Y := by
  simp only [network,Equiv.symm_apply_apply,← sum_div]
  rw [le_div_iff₀ (norm_gt N β)]
  simp_rw [sum_comm (s := (univ : Finset (Fin N))) (t := (univ : Finset (Labels L N)))]
  apply le_trans _ (C.balanced_work t σ true ht)
  rw [C.total_norm]
  linarith only [show 0 ≤ normalizer N β * (N * Z L N g β) from C.total_norm ▸ C.total_pos.le]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (t : ℝ) (σ : Equiv.Perm Axis) (d : Axis) (tail : Bool)

theorem edge_conversion (hs : t ∈ Set.Ioo (0:ℝ) β) (M : Fock L N) (Y : Labels L N)
    (w : ℝ) : (w / normalizer N β)^2 / (psi g β t M Y)^2 =
      w^2 / joint g β t M Y / normalizer N β := by
  rw [joint_col,psi,amplitude,Real.sq_sqrt
    (mul_pos (column_pos _ (sub_pos.mpr hs.2) _ _) (column_pos _ hs.1 _ _)).le,
    div_pow,div_div,div_div,normalizer]
  ring

theorem edge_total (hs : t ∈ Set.Ioo (0:ℝ) β) :
    ∑ M, edgeCost (psi g β t M) (C.network t σ M) (σ d) =
    (second g β t (C.balanced t σ d true) +
      second g β t (C.balanced t σ d false)) / normalizer N β := by
  simp only [edgeCost,network,Equiv.symm_apply_apply,C.balanced_edge,
    edge_conversion t hs,second,← add_div,← sum_div]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro M _
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro Y _
  rw [← sum_div,sum_add_distrib,add_div]

theorem network_price (ht : C.D.Stable C.F N β t) (hs : t ∈ Set.Ioo (0:ℝ) β) :
    ∑ M, resistance (psi g β t M) (C.network t σ M) ≤ 12343/10000*(N*Z L N g β) := by
  have he := sum_le_sum (s := univ) fun M _ =>
    resistance_bound _ (C.network t σ M) (psi_pos g hs M)
  rw [← mul_sum,sum_comm,← Equiv.sum_comp σ] at he
  simp only [fun d => C.edge_total t σ d hs,← sum_div,sum_add_distrib] at he
  have hh := (le_div_iff₀ (norm_gt N β)).mp he
  apply le_of_mul_le_mul_right _ (norm_gt N β)
  have hu := C.balanced_price t σ true ht
  have hv := C.balanced_price t σ false ht
  have hp := C.total_pos
  rw [C.total_norm] at hu hv hp
  linarith only [hu,hv,hp,hh]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable (t : ℝ) (σ : Equiv.Perm Axis) (d : Axis) (tail : Bool)

theorem makes_loop (ht : C.D.Stable C.F N β t) :
    Circulation L N g β t (σ 0) (C.network t σ) := by
  have hs : t ∈ Set.Ioo (0:ℝ) β := ⟨by linarith only [ht.left,pow_pos C.F.pos 2],
    by linarith only [ht.right,pow_pos C.F.pos 2]⟩
  exact ⟨C.network_closed t σ,C.network_work t σ ht,C.network_price t σ ht hs⟩

end City

end

end BH

end

/-!
## All side lengths and the fixed-temperature unit-filling corollary
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {g β h : ℝ} (s : Scale L N g h)

namespace Scale

include s

theorem thermal_response (hb : 2^18*h^2 ≤ β) (j : Axis) :
    161*N/100 ≤ stat L N g β⁻¹ j := by
  rcases le_total (L+3:ℝ) (800*h) with hl|hl
  · exact (s.before_mesh hb hl).2 j
  have hh := pow_pos s.pos 2
  apply circulation_static L N g (a := 2*h^2) (by linarith) (by positivity) (by linarith) j
  intro t ht
  obtain ⟨n,m,b,hm,hb',C,hs⟩ := s.in_frame hb hl ht.1 (by linarith only [ht.2])
  refine ⟨C.network t (Equiv.swap 0 j),?_⟩
  simpa only [Equiv.swap_apply_left] using C.makes_loop t (Equiv.swap 0 j) hs

theorem static_response {T : ℝ} (hT : 0 ≤ T) (hT' : T ≤ g * rho L N / 2^18)
    (j : Axis) : 161*N/100 ≤ stat L N g T j := by
  rcases hT.eq_or_lt with rfl|ht
  · apply ge_of_tendsto (stat_limit L N g j)
    filter_upwards [eventually_ge_atTop (2^18*h^2)] with β hb
    exact s.thermal_response hb j
  simpa only [inv_inv] using s.thermal_response (s.inverse_temp ht hT') j

end Scale

end

section

variable {g β : ℝ}

theorem all_sides {t T : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (ht : 0 < t)
    (hg : 0 < g) (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) :
    orderBounds L N t g T := by
  obtain ⟨h,s⟩ := scale_exists hn hg hs hr
  apply order_of_static ht hT ((by norm_num : (4:ℝ)/5 ≤ 83/100).trans (s.condensation hT hu))
  intro j
  linarith only [s.static_response hT hu j, Nat.cast_nonneg (α := ℝ) N]

theorem quantitative_bounds {t T : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (ht : 0 < t)
    (hg : 0 < g) (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) :
    83/100 ≤ q L N g T ∧ (∀ x y : Site L, 33*rho L N/50 ≤ gamma N g T x y) ∧
    ∀ j, 161*rho L N/100 ≤ stiffness L N t (t*g) T j / t := by
  obtain ⟨h,s⟩ := scale_exists hn hg hs hr
  refine ⟨s.condensation hT hu, fun x y => ?_, fun j => ?_⟩
  · apply le_trans _ (gamma_lower N g T x y)
    linarith only [mul_le_mul_of_nonneg_right (s.condensation hT hu) s.ρ.le]
  rw [stiffness_eq _ _ ht _ hT, mul_div_cancel_left₀ _ ht.ne',rho]
  apply le_trans _ (div_le_div_of_nonneg_right (s.static_response hT hu j) (volume_pos L).le)
  exact le_of_eq (by ring)

theorem all_unit {t : ℝ} (ht : 0 < t) (hg : 0 < g) (hs : g ≤ 1/2^26) (L : ℕ) :
    0 < g^2/2 ∧ orderBounds L ((L+3)^3) t g (g^2/2) := by
  obtain ⟨hp,hu⟩ := unit_temperature hg hs L
  exact ⟨hp,all_sides (by positivity) (by rw [rho_unit];norm_num) ht hg hs hp.le hu⟩

end

section

/-- Closed bounds pass to real liminf without assuming existence of a limit. -/
theorem lower_along {a b : ℝ} {u : ℕ → ℝ} (hl : ∀ n, a ≤ u n) (hu : ∀ n, u n ≤ b) :
    a ≤ liminf u atTop :=
  le_liminf_of_le (isBoundedUnder_of_eventually_le (Eventually.of_forall hu)).isCoboundedUnder_ge
    (Eventually.of_forall hl)

theorem unit_thermodynamic {t g : ℝ} (ht : 0 < t) (hg : 0 < g) (hs : g ≤ 1/2^26)
    (x y : (L : ℕ) → Site L) (j : ℕ → Axis) :
    let T := g^2/2
    let n := fun L : ℕ => (L+3)^3
    let S := fun L => stiffness L (n L) t (t*g) T (j L) / t
    let D := fun L => drude L (n L) g T (j L)
    0 < T ∧
      4/5 ≤ liminf (fun L => q L (n L) g T) atTop ∧
      3/5 ≤ liminf (fun L => gamma (n L) g T (x L) (y L)) atTop ∧
      8/5 ≤ liminf S atTop ∧ liminf S atTop ≤ liminf D atTop ∧
      limsup D atTop ≤ 2 := by
  dsimp only
  have he (L : ℕ) := (all_unit ht hg hs L).2
  unfold orderBounds at he
  simp only [rho_unit,mul_one] at he
  let S := fun L => stiffness L ((L+3)^3) t (t*g) (g^2/2) (j L) / t
  let D := fun L => drude L ((L+3)^3) g (g^2/2) (j L)
  have hl (L) : 8/5 ≤ S L := ((he L).2.2 _).1
  have hm (L) : S L ≤ D L := ((he L).2.2 _).2.1
  have hu (L) : D L ≤ 2 := ((he L).2.2 _).2.2
  have h₁ := isBoundedUnder_of_eventually_ge (f := atTop) (Eventually.of_forall hl)
  have h₂ := isBoundedUnder_of_eventually_le (f := atTop) (Eventually.of_forall hu)
  exact ⟨(all_unit ht hg hs 0).1,
    lower_along (fun L => (he L).1) (fun L => (q_bounds L (by positivity) _ _).2),
    lower_along (fun L => (he L).2.1 _ _) (b := 1) (fun L =>
      (gamma_le _ _ _ _ _).trans_eq (rho_unit _)),
    lower_along hl (fun L => (hm L).trans (hu L)),
    liminf_le_liminf (Eventually.of_forall hm) h₁ h₂.isCoboundedUnder_ge,
    limsup_le_of_le (isBoundedUnder_of_eventually_ge (Eventually.of_forall
      fun L => (hl L).trans (hm L))).isCoboundedUnder_le (Eventually.of_forall hu)⟩

end

end BH

end
