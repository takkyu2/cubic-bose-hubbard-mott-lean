module

public import BH.Grid

/-!
# Avoidance and weighted encounters of open and closed routes
-/

@[expose] public section
noncomputable section

/-!
## Comparison of pair expenses along two adjusted paths
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

open Roof

namespace Board

variable {h : ℝ} {ι : Type} [Fintype ι] (D : Board L h ι)
  {S T U V W J : Finset ι} {r : ι → ℝ}

theorem cost_nn (hr : ∀ i, 0 ≤ r i) (i j : ι) : 0 ≤ D.price r i j := by
  unfold price
  split
  · exact div_nonneg (add_nonneg (pairCap_nn (hr _)) (pairCap_nn (hr _))) (by norm_num)
  exact le_rfl

theorem collision_nn (hr : ∀ i, 0 ≤ r i) (S T : Finset ι) : 0 ≤ D.collisionCost r S T :=
  add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun i _ => by
    split <;> first | exact shareCap_nn (hr _) | exact le_rfl))
    (mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => D.cost_nn hr i j))

theorem price_symm (r : ι → ℝ) (i j : ι) : D.price r i j = D.price r j i := by
  have he : D.Touch i j ↔ D.Touch j i := ⟨D.touch_symm,D.touch_symm⟩
  simp only [price,he,add_comm]

theorem price_cap (r : ι → ℝ) (i j : ι) : D.price r i j ≤ 142/10^11 := by
  unfold price
  split
  · exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by
      rw [mul_two]
      exact add_le_add (min_le_left _ _) (min_le_left _ _))
  norm_num

theorem total_price_cap (r : ι → ℝ) (ht : D.Slender T) (i : ι) :
    (∑ j ∈ T, D.price r i j) ≤ 619 * (142/10^11) := by
  have he : (∑ j ∈ T, D.price r i j) = ∑ j ∈ D.neighbors T i,
      (pairCap (r i) + pairCap (r j))/2 := by
    simp only [neighbors,price,sum_filter]
  rw [he]
  apply (sum_le_sum (s := D.neighbors T i) (fun j _ =>
    (show (pairCap (r i)+pairCap (r j))/2 ≤ 142/10^11 from
      (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by
        rw [mul_two]; exact add_le_add (min_le_left _ _) (min_le_left _ _))))).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht i) (by norm_num)

end Board

end

section

open Roof

namespace Board

variable {h : ℝ} {ι : Type} [Fintype ι] (D : Board L h ι)
  {S T U V W J : Finset ι} {r : ι → ℝ}

omit [Fintype ι] in
theorem union_cost {f : ι → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x ∈ S, f x ≠ 0 → x ∈ U ∨ x ∈ T) :
    ∑ x ∈ S, f x ≤ ∑ x ∈ U, f x + ∑ x ∈ T, f x := by
  have he : (∑ x ∈ S, f x) = ∑ x ∈ S.filter (fun x => f x ≠ 0), f x := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp_all only [ne_eq,not_not]
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hf x)).trans (sum_union_set hf)
  intro x hx
  obtain ⟨hm,hx⟩ := mem_filter.mp hx
  exact mem_union.mpr (hs _ hm hx)

omit [Fintype ι] in
theorem share_fee (hr : ∀ i, 0 ≤ r i)
    (h : ∀ k ∈ S, k ∈ T → (k ∈ U ∧ k ∈ V) ∨ k ∈ J) :
    sharedExp S T (fun k => shareCap (r k)) ≤
      sharedExp U V (fun k => shareCap (r k)) + J.card/1000 := by
  unfold sharedExp
  rw [← sum_filter,← sum_filter]
  let f (i) := shareCap (r i)
  have hh := union_cost (S := T.filter (fun j => j ∈ S)) (U := V.filter (fun j => j ∈ U))
    (T := J) (f := f) (fun x => shareCap_nn (hr _)) (fun k hk _ => by
      obtain ⟨ht,hs⟩ := mem_filter.mp hk
      exact (h k hs ht).imp_left fun e => mem_filter.mpr e.symm)
  have hl : ∑ i ∈ J, shareCap (r i) ≤ J.card*(1/2000) :=
    (sum_le_sum (s := J) fun i _ => min_le_left (1/2000:ℝ) (1/(36*10^6)+r i/2000)).trans_eq
      (by rw [sum_const,nsmul_eq_mul])
  unfold f at hh
  linarith only [hh,hl]

theorem collision_compare (hr : ∀ i, 0 ≤ r i)
    (hs : D.Slender S) (ht : D.Slender T)
    (he : ∀ k ∈ S, k ∈ T → (k ∈ U ∧ k ∈ V) ∨ k ∈ J)
    (hc : ∀ k ∈ S, ∀ l ∈ T, D.Touch k l → (k ∈ U ∧ l ∈ V) ∨ k ∈ W ∨ l ∈ J)
    {d : ℕ} (hw : W.card ≤ 2500*d) (hj : J.card ≤ 2500*d) :
    D.collisionCost r S T ≤ D.collisionCost r U V + 34/10*d := by
  let f (p : ι × ι) := D.price r p.1 p.2
  have hn : ∀ x, 0 ≤ f x := fun x => D.cost_nn hr _ _
  have hh := union_cost (S := S ×ˢ T) (U := U ×ˢ V) (T := W ×ˢ T ∪ S ×ˢ J) hn (by
    rintro ⟨k,l⟩ ha hf
    obtain ⟨hk,hl⟩ := mem_product.mp ha
    have he' : D.Touch k l := by
      by_contra h'; exact hf (ite_eq_right h')
    rcases hc k hk l hl he' with h|h|h
    · exact Or.inl (mem_product.mpr h)
    · exact Or.inr (mem_union.mpr (Or.inl (mem_product.mpr ⟨h,hl⟩)))
    exact Or.inr (mem_union.mpr (Or.inr (mem_product.mpr ⟨hk,h⟩))))
  have hp := hh.trans (add_le_add le_rfl (union_cost (U := W ×ˢ T) (T := S ×ˢ J) hn
    (fun _ hx _ => mem_union.mp hx)))
  simp only [sum_product,f] at hp
  have hx := sum_le_sum (s := W) fun i _ => D.total_price_cap r ht i
  have hy := sum_le_sum (s := J) fun j _ => D.total_price_cap r hs j
  rw [sum_const,nsmul_eq_mul] at hx hy
  have hy' : ∑ i ∈ S, ∑ j ∈ J, D.price r i j ≤ J.card * (619*(142/10^11)) := by
    rw [sum_comm]
    apply le_trans _ hy
    apply sum_le_sum
    intro j _
    exact sum_le_sum fun i _ => (D.price_symm r i j).le
  unfold collisionCost
  linarith only [share_fee hr he,hp,hx,hy',show (W.card:ℝ) ≤ 2500*d by exact_mod_cast hw,
    show (J.card:ℝ) ≤ 2500*d by exact_mod_cast hj,Nat.cast_nonneg (α := ℝ) d]

end Board

end

section

open Roof Road Sway

structure Race (m : ℕ) where
  σ : Equiv.Perm Axis
  I : Finset (ZMod m)
  R : Bool → Track m
  slow : ∀ s, Speed (R s) 2 2

namespace Race

variable {m : ℕ} (X : Race m)

def close (t : ZMod m) (u : ℕ) := ∀ d : Fin 2,
  Near (5000*u) (X.R false t d) (X.R true t d)

def raw (s : Bool) := stretch X.σ X.I (X.R s)

theorem close_of {s : Bool} {t : ZMod m} {u : ℕ} (h : ∀ d : Fin 2,
    Near (5000*u) (X.R s t d) (X.R (!s) t d)) : X.close t u := by
  cases s
  · exact h
  exact fun d => (h d).rev

theorem expand {t : ZMod m} {u v : ℕ} (h : X.close t u) (e : u ≤ v) : X.close t v :=
  fun d => (h d).enlarge (by omega)

end Race

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

def survey := C.pair X.σ X.R X.slow

def road (a : C.Book) (s : Bool) := C.route (C.key a) X.σ X.I (X.R s)

def block (k : Post m) := C.Q.line.which (axis X.σ k.1)

def close (i : ZMod b) (u : ℕ) :=
  ∃ t ∈ X.I, Near 1 i (C.Q.line.which t) ∧ X.close t u

def active (a : C.Book) (i : ZMod b) :=
  0 < (C.survey X).high a i ∧ C.close X i ((C.survey X).high a i)

def field := univ.filter (fun i => C.close X i 1)

def span := (univ ×ˢ range (b*C.Q.height+1)).filter
  (fun x : Node b => 0 < x.2 ∧ C.close X x.1 x.2)

theorem mem_field {i : ZMod b} : i ∈ C.field X ↔ C.close X i 1 := by simp [field]

theorem mem_span {x : Node b} : x ∈ C.span X ↔ 0 < x.2 ∧ x.2 ≤ b*C.Q.height ∧
    C.close X x.1 x.2 := by
  simp only [span,mem_filter,mem_product,mem_range,mem_univ,true_and,Nat.lt_succ_iff]
  tauto

theorem high_away (a : C.Book) (s : Bool) {i j : ZMod b} (hij : Near 1 i j) :
    C.high (C.key a) X.σ (X.R s) i ≤ (C.survey X).high a j + 1 := by
  exact ((C.regular _ _ _).step hij).trans (Nat.add_le_add_right
    ((C.survey X).top_le a s j) 1)

theorem location (a : C.Book) (s : Bool) {p : Post m} (hp : p ∈ C.road X a s) (d : Fin 2) :
    Near (792*C.high (C.key a) X.σ (X.R s) (C.block X p)+401)
      (X.R s (axis X.σ p.1) d) (side X.σ p.1 d) := by
  have hb := C.Q.bend_dist (X.R s) (C.regular (C.key a) X.σ (X.R s)) (axis X.σ p.1) d
  have hs := (C.reroute_speed (C.key a) X.σ (X.slow s)).neighbors hp d
  have hx : ![(5:ℕ),2] d ≤ 5 := by fin_cases d <;> decide
  exact (hb.step (hs.enlarge hx)).enlarge (by unfold block;omega)

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

variable {C X} {a : C.Book} {s : Bool} {k l : Post m} {i : ZMod b}
  {U : Finset (Node b)}

theorem near_clashes (hk : k ∈ C.D.touched (C.road X a s) (C.road X a (!s)))
    (hi : Near 1 (C.block X k) i) :
    C.close X i (max 1 ((C.survey X).high a i)) := by
  obtain ⟨hu,l,hl,ht⟩ := Road.touched_point (P := C.P) hk
  have hj : Near 36 (axis X.σ k.1) (axis X.σ l.1) := C.P.touch ht _
  have hn : Near 1 (C.block X k) (C.block X l) :=
    C.Q.line.which_close (lt_of_lt_of_le (by decide) C.Q.low) hj
  have he := C.high_away X a s hi
  have he' := (C.regular (C.key a) X.σ (X.R (!s))).step hn.rev
  have he'' := C.high_away X a (!s) hi
  refine ⟨axis X.σ k.1,(Road.locate hu).1,hi.rev,X.close_of (s := s) ?_⟩
  intro d
  have h₁ := C.location X a s hu d
  have h₂ := C.location X a (!s) hl d
  have h₃ := Road.side_touch (σ := X.σ) (P := C.P) ht d
  have h₄ := (X.slow (!s)).dist hj d
  have hv : ![(2:ℕ),2] d = 2 := by fin_cases d <;>rfl
  rw [hv] at h₄
  exact (((h₁.step h₃).step h₂.rev).step h₄.rev).enlarge (by omega)

theorem outside (hk : k ∈ C.D.touched (C.road X a s) (C.road X a (!s)))
    (hc : (C.survey X).Covers a (C.active X a) U) (hu : C.block X k ∉ surround U) :
    (∀ i, Near 1 (C.block X k) i → (C.survey X).high a i = 0) ∧
      C.block X k ∈ C.field X ∧ k ∈ X.raw s := by
  have h₁ (i) (hi : Near 1 (C.block X k) i) : (C.survey X).high a i = 0 := by
    by_contra! h
    have hx := near_clashes hk hi
    have hh := Nat.pos_of_ne_zero h
    rw [max_eq_right hh] at hx
    exact hu ((C.survey X).covers_halo hc ⟨hh,hx⟩ hh hi.rev)
  have hz := near_clashes hk (near_self 1 _)
  rw [h₁ _ (near_self _ _),max_eq_left (by decide)] at hz
  refine ⟨h₁,(C.mem_field X).mpr hz,?_⟩
  have hv : Blocks.Flat (C.high (C.key a) X.σ (X.R s)) (C.block X k) :=
    fun i hi => Nat.eq_zero_of_le_zero (((C.survey X).top_le a s i).trans_eq (h₁ _ hi))
  have hp := Road.locate (Road.touched_point (P := C.P) hk).1
  apply Road.contained X.σ (X.R s) hp.1
  have hg := hp.2
  change k ∈ Road.slice X.σ (axis X.σ k.1)
    (C.Q.bend (X.R s) _ _) (C.Q.bend (X.R s) _ _) at hg
  unfold block at hv
  rw [C.Q.bend_flat _ hv,C.Q.bend_flat_step _ hv] at hg
  exact hg

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

def batch (a : C.Book) (s : Bool) (i : ZMod b) :=
  (C.road X a s).filter fun k => C.block X k = i

theorem batch_size (a : C.Book) (s : Bool) (i : ZMod b) :
    (C.batch X a s i).card ≤ 2500 := by
  let Y := C.reroute (C.key a) X.σ (X.R s)
  have ht : C.batch X a s i ⊆ stretch X.σ (C.Q.slab i) Y := by
    intro k hk
    obtain ⟨hx,hy⟩ := mem_filter.mp hk
    exact Road.contained X.σ Y (mem_filter.mpr ⟨mem_univ _,hy⟩) (Road.locate hx).2
  exact (card_le_card ht).trans (((C.reroute_speed _ _ (X.slow s)).bunch _ _).trans
    ((Nat.mul_le_mul_right _ (C.Q.slab_le i)).trans (by decide)))

def extra (a : C.Book) (s : Bool) (U : Finset (Node b)) :=
  (surround U).biUnion (C.batch X a s)

theorem extra_size (a : C.Book) (s : Bool) (U : Finset (Node b)) :
    (C.extra X a s U).card ≤ 2500*(surround U).card := by
  apply card_biUnion_le.trans
  exact (sum_le_sum (s := surround U) fun i _ => C.batch_size X a s i).trans_eq (by
    rw [sum_const,smul_eq_mul,mul_comm])

variable {C X} {a : C.Book} {s : Bool} {k l : Post m} {i : ZMod b}
  {U : Finset (Node b)}

theorem escape (hk : k ∈ C.road X a s) (hl : l ∈ C.road X a (!s)) (ht : C.D.Touch k l)
    (hc : (C.survey X).Covers a (C.active X a) U) (hu : C.block X k ∉ surround U) :
    k ∈ X.raw s :=
  (outside (s := s) (k := k)
    (mem_filter.mpr ⟨hk,l,mem_filter.mpr ⟨hl,ht⟩⟩) hc hu).2.2

theorem extra_in (hk : k ∈ C.road X a s) (hu : C.block X k ∈ surround U) :
    k ∈ C.extra X a s U :=
  mem_biUnion.mpr ⟨_,hu,mem_filter.mpr ⟨hk,rfl⟩⟩

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

def chance (a : C.Book) := C.D.risk C.F C.table.m (C.key a)

theorem chance_range (a : C.Book) (k : Post m) :
    0 ≤ C.chance a k ∧ C.chance a k ≤ 1 :=
  C.D.risk_range C.F (show 0 < C.table.m by linarith only [C.table.lower]) _ _

def clash (a : C.Book) := C.D.collisionCost (C.chance a) (X.raw false) (X.raw true)

def actual (a : C.Book) :=
  C.D.collisionCost (C.chance a) (C.road X a false) (C.road X a true)

def ok (a : C.Book) := ∀ s, C.openAt ∅ (C.key a) X.σ (X.R s)

variable {C X} {a : C.Book} {s : Bool} {k l : Post m} {i : ZMod b}
  {U : Finset (Node b)}

theorem difference (hc : (C.survey X).Covers a (C.active X a) U) :
    C.actual X a ≤ C.clash X a + 34/10*(surround U).card := by
  refine C.D.collision_compare (fun k => (C.chance_range a k).1)
    (C.slender _ _ _ (X.slow false)) (C.slender _ _ _ (X.slow true))
    ?_ ?_ (C.extra_size X a false U) (C.extra_size X a true U)
  · intro k hk hl
    by_cases hu : C.block X k ∈ surround U
    · exact Or.inr (extra_in (s := true) hl hu)
    have ht := C.D.touch_self (show 0 < h by linarith only [C.F.size]) k
    exact Or.inl ⟨escape (s := false) hk hl ht hc hu,escape (s := true) hl hk ht hc hu⟩
  intro k hk l hl ht
  by_cases hu : C.block X k ∈ surround U
  · exact Or.inr (Or.inl (extra_in (s := false) hk hu))
  by_cases hv : C.block X l ∈ surround U
  · exact Or.inr (Or.inr (extra_in (s := true) hl hv))
  exact Or.inl ⟨escape (s := false) hk hl ht hc hu,
    escape (s := true) hl hk (C.D.touch_symm ht) hc hv⟩

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

variable {C X} {a : C.Book} {s : Bool} {k l : Post m} {i : ZMod b}
  {U : Finset (Node b)}

theorem across (ho : C.ok X a) (hc : (C.survey X).Covers a (C.active X a) U) (s : Bool) :
    C.cert.climate.Across (C.lanes X.σ X.R X.slow)
      (C.cert.climate.partialPlan (C.lanes X.σ X.R X.slow) U a) (C.field X ∪ surround U)
      (C.D.touched (C.road X a s) (C.road X a (!s))) := by
  let S := C.D.touched (C.road X a s) (C.road X a (!s))
  refine ⟨fun i => S.filter fun k => C.block X k = i,?_,?_⟩
  · intro k hk
    refine ⟨C.block X k,mem_union.mpr ?_,mem_filter.mpr ⟨hk,rfl⟩⟩
    exact or_iff_not_imp_right.mpr fun h => (outside hk hc h).2.1
  intro i _
  constructor
  · intro k hk
    obtain ⟨hh,rfl⟩ := mem_filter.mp hk
    have hm := (Road.touched_point (P := C.P) hh).1
    have hg := C.Q.beneath (C.regular (C.key a) X.σ (X.R s)) (X.slow s) ((ho s).1 _) hm rfl
    let M := C.lanes X.σ X.R X.slow
    let H := C.cert.climate.partialPlan M U a
    have hj : k ∈ M.scope (s,C.block X k,H s (C.block X k)) := by
      have ht : H s (C.block X k) = C.high (C.key a) X.σ (X.R s) (C.block X k) := by
        unfold H Climate.partialPlan
        split
        · rfl
        next hz =>
          exact (Nat.eq_zero_of_le_zero (((C.survey X).top_le a s _).trans_eq
            ((outside hh hc hz).1 _ (near_self 1 _)))).symm
      rw [ht]
      exact hg
    unfold Climate.pools
    rw [@mem_union _ (fun x y => propDecidable (x = y))]
    cases s
    · exact Or.inl hj
    exact Or.inr hj
  apply le_trans _ (C.batch_size X a s i)
  refine card_le_card fun k hk => ?_
  obtain ⟨hh,he⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨(mem_filter.mp hh).1,he⟩

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

def excess (u : Post m) (a : C.Book) := if C.ok X a then
  max 0 (572/100*C.D.due C.F u (C.road X a false) (C.road X a true) a +
    C.actual X a - C.clash X a) else 0

theorem excess_nn (u : Post m) (a : C.Book) : 0 ≤ C.excess X u a :=
  ite_nonneg (le_max_left _ _) le_rfl

theorem assessed (u : Post m) (E : C.Book → Prop) :
    (C.survey X).Payment (C.span X) E (C.active X)
      (C.cert.climate.schedule (C.lanes X.σ X.R X.slow) u (C.field X)) (C.excess X u)
      (Climate.allowance (C.field X)) := by
  apply C.cert.climate.payment
  · exact fun x hx => ((C.mem_span X).mp hx).1
  · intro a _ i hi
    refine ⟨hi.1,fun u hu' hu => (C.mem_span X).mpr ⟨hi.1.trans_le hu',hu,?_⟩⟩
    obtain ⟨t,ht,hj,ht'⟩ := hi.2
    exact ⟨t,ht,hj,X.expand ht' hu'⟩
  intro a _ U _ hc
  let M := C.lanes X.σ X.R X.slow
  let H := C.cert.climate.partialPlan M U a
  have e : C.cert.climate.Across M H (C.field X ∪ surround U) ∅ :=
    ⟨fun _ => ∅,by simp,by simp⟩
  have hn : 0 ≤ 34/10*((surround U).card:ℝ) +
      3/10*C.cert.climate.schedule M u (C.field X) U a a := by
    have hp := e.pay e u a
    rw [sum_empty] at hp
    exact add_nonneg (by positivity) ((mul_nonneg (by norm_num)
      (add_nonneg (C.cert.climate.toll_le u a).1 (by simp))).trans hp)
  unfold excess
  split
  next ho =>
    apply max_le hn
    have hpay : 572/100*C.D.due C.F u (C.road X a false) (C.road X a true) a ≤
        3/10*C.cert.climate.schedule M u (C.field X) U a a :=
      (across ho hc false).pay (across ho hc true) u a
    change _ ≤ 34/10*((surround U).card:ℝ) + 3/10*C.cert.climate.schedule M u (C.field X) U a a
    linarith only [hpay,difference hc]
  exact hn

end City

end

end BH

end

/-!
## Cost of a change of route at a specified post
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

variable (X : Race m)

def bent (k : Post m) (a : C.Book) := ∃ s,
  C.affects (C.key a) X.σ (X.R s) (axis X.σ k.1)

def diverted (k : Post m) (a : C.Book) :=
  (∀ s, k ∈ C.road X a s) ∧ C.bent X k a

def tie (k : Post m) (u : ℕ) := ∀ s,
  Near (2000*u) (X.R s (axis X.σ k.1) 0) (side X.σ k.1 0) ∧
  Near 2 (X.R s (axis X.σ k.1) 1) (side X.σ k.1 1)

def knots (k : Post m) := (C.span X).filter fun x =>
  Near (2*x.2) x.1 (C.block X k) ∧ tie X k x.2

variable {C X} {a : C.Book} {s : Bool} {k l : Post m} {i : ZMod b}
  {U : Finset (Node b)}

theorem loosen (hk : C.diverted X k a) (hc : (C.survey X).Covers a (C.active X a) U)
    (hu : U ⊆ C.span X) : ∃ x ∈ C.knots X k, x ∈ U := by
  obtain ⟨hm,s,hs⟩ := hk
  unfold affects Blocks.Flat at hs
  push Not at hs
  obtain ⟨i,hi,he⟩ := hs
  have hn : 0 < (C.survey X).high a i := lt_of_lt_of_le (Nat.pos_of_ne_zero he)
    ((C.survey X).top_le a s i)
  have ht : k ∈ C.D.touched (C.road X a s) (C.road X a (!s)) :=
    mem_filter.mpr ⟨hm s,k,mem_filter.mpr ⟨hm (!s),
      C.D.touch_self (show 0 < h by linarith only [C.F.size]) k⟩⟩
  have hg := near_clashes ht hi
  rw [max_eq_right hn] at hg
  obtain ⟨x,hx,hv,hj⟩ := hc i ⟨hn,hg⟩
  refine ⟨x,mem_filter.mpr ⟨hu hx,(hj.step hi.rev).enlarge (by omega),?_⟩,hx⟩
  intro r
  have hw := C.high_away X a r hi
  have hb := (C.reroute_speed (C.key a) X.σ (X.slow r)).neighbors (hm r) 1
  exact ⟨(C.location X a r (hm r) 0).enlarge (by unfold block;omega),hb⟩

end City

end

section

open Roof

def muffle (u : ℕ) : ℝ := 1/10^25 * (1/64)^u

theorem muffle_nn (u : ℕ) : 0 ≤ muffle u := by unfold muffle; positivity

theorem fee_le {b : ℕ} (x : Node b) : 4*Pair.fee x ≤ muffle x.2 := by
  have ht : 27/10 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h₁ : 4 * Real.exp (-60) ≤ 1/10^25 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have h := pow_le_pow_left₀ (by norm_num) ht 60
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith only [h]
  have h₂ : Real.exp (-5) ≤ 1/64 := by
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have h := pow_le_pow_left₀ (by norm_num) ht 5
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith only [h]
  rw [Pair.fee,sub_eq_add_neg,← neg_mul,mul_comm (-5:ℝ),Real.exp_add,Real.exp_nat_mul,← mul_assoc]
  exact mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity)

theorem muffle_one : (3:ℝ)/10^36 ≤ muffle 1 /4 := by norm_num [muffle]

end

section

open Roof

def layers (w : ℕ) := Finset.Icc 1 w

theorem layers_sum {b : ℕ} [NeZero b] {ι : Type} [Fintype ι] {w : ℕ}
    (S : Finset (Node b)) (T : Finset ι)
    (j : ι → ZMod b) (P : ι → ℕ → Prop) (r : ℕ → ℕ)
    (h : ∀ x ∈ S, x.2 ∈ layers w ∧ ∃ t ∈ T, P t x.2 ∧ Near (r x.2) (j t) x.1) :
    ∑ x ∈ S, Pair.fee x ≤ ∑ t ∈ T, ∑ u ∈ layers w,
      if P t u then (2*(r u:ℝ)+1)*(muffle u/4) else 0 := by
  let A (p : ι × ℕ) := if P p.1 p.2 then hood (j p.1) (r p.2) ×ˢ {p.2} else ∅
  apply le_trans (collect (I := T ×ˢ layers w) (T := A)
    (fun x => (Real.exp_pos _).le) ?_)
  · rw [sum_product]
    apply sum_le_sum
    intro t _
    apply sum_le_sum
    intro u _
    simp only [A]
    split
    · rw [sum_product]
      simp only [sum_singleton,sum_const,nsmul_eq_mul]
      have hf := fee_le ((j t,u) : Node b)
      unfold Pair.fee at hf
      exact mul_le_mul (by exact_mod_cast hood_size _ _) (by linarith only [hf])
        (by positivity) (by positivity)
    exact (sum_empty).le
  intro x hx
  obtain ⟨h₁,t,ht,h₂,h₃⟩ := h x hx
  refine ⟨(t,x.2),mem_product.mpr ⟨ht,h₁⟩,?_⟩
  simp only [A,h₂,↓reduceIte,mem_product,mem_singleton,in_hood,h₃,and_self]

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

def depth (_C : City L N n m b h g β) := b*_C.Q.height

def traceFee (w : ℕ) (t : ZMod m) :=
  ∑ u ∈ layers w, if X.close t u then muffle u else 0

omit [NeZero m] in
theorem trace_nn (w : ℕ) (t : ZMod m) : 0 ≤ traceFee X w t :=
  sum_nonneg fun _ _ => ite_nonneg (muffle_nn _) le_rfl

def tollTotal := (1:ℝ)/10^36 + ∑ t ∈ X.I, traceFee X C.depth t

theorem toll_nn : 0 ≤ C.tollTotal X :=
  add_nonneg (by positivity) (sum_nonneg fun _ _ => trace_nn _ _ _)

theorem field_fee :
    ((C.field X).card:ℝ)/10^36 ≤ ∑ t ∈ X.I, traceFee X C.depth t/4 := by
  have hc := collect (S := C.field X) (I := X.I)
    (T := fun t => if X.close t 1 then hood (C.Q.line.which t) 1 else ∅)
    (fun _ => (show (0:ℝ) ≤ 1/10^36 by positivity)) (by
      intro i hi
      obtain ⟨t,ht,hi',h⟩ := (C.mem_field X).mp hi
      exact ⟨t,ht,by rw [ite_eq_left h];exact in_hood.mpr hi'.rev⟩)
  apply le_trans _ (hc.trans ?_)
  · rw [sum_const,nsmul_eq_mul,mul_one_div]
  apply sum_le_sum
  intro t _
  split
  next he =>
    have hw : 1 ≤ C.depth :=
      Nat.mul_pos (NeZero.pos b) C.Q.height_gt
    have hh := single_le_sum (f := fun u => if X.close t u then muffle u else 0)
      (fun u _ => ite_nonneg (muffle_nn u) le_rfl) (show 1 ∈ layers C.depth from
        mem_Icc.mpr ⟨le_rfl,hw⟩)
    rw [ite_eq_left he] at hh
    rw [sum_const,nsmul_eq_mul,mul_one_div]
    exact (div_le_div_of_nonneg_right (show ((hood _ 1).card:ℝ) ≤ 3 by
      exact_mod_cast hood_size (C.Q.line.which t) 1) (by positivity)).trans
        (muffle_one.trans (div_le_div_of_nonneg_right hh (by norm_num)))
  rw [sum_empty]
  exact div_nonneg (trace_nn _ _ _) (by norm_num)

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

theorem total_fee :
    Climate.allowance (C.field X) + ∑ x ∈ C.span X, Pair.fee x ≤ C.tollTotal X := by
  have h : ∑ x ∈ C.span X, Pair.fee x ≤
      ∑ t ∈ X.I, 3*(traceFee X C.depth t/4) := by
    apply (layers_sum (w := C.depth) _ X.I C.Q.line.which X.close (fun _ => 1) ?_).trans
    · refine sum_le_sum fun t _ => ?_
      simp only [traceFee,sum_div,mul_sum]
      refine sum_le_sum fun u _ => ?_
      split <;> norm_num
    intro x hx
    obtain ⟨hp,hw,t,ht,hi,hc⟩ := (C.mem_span X).mp hx
    exact ⟨mem_Icc.mpr ⟨hp,hw⟩,t,ht,hc,hi.rev⟩
  have hc := C.field_fee X
  unfold tollTotal Climate.allowance
  rw [← mul_sum,← sum_div] at h
  rw [← sum_div] at hc
  linarith only [h,hc]

def tieFee (k : Post m) (w : ℕ) :=
  ∑ u ∈ layers w, if tie X k u then (4*u+1)*(muffle u/4) else 0

omit [NeZero m] in
theorem tie_nn (k : Post m) (w : ℕ) : 0 ≤ tieFee X k w :=
  sum_nonneg fun u _ => ite_nonneg (mul_nonneg (by positivity)
    (div_nonneg (muffle_nn u) (by norm_num))) le_rfl

theorem knot_fee (k : Post m) :
    ∑ x ∈ C.knots X k, Pair.fee x ≤ tieFee X k C.depth := by
  apply (layers_sum (w := C.depth) _ ({()} : Finset Unit) (fun _ => C.block X k)
    (fun _ => tie X k) (fun u => 2*u) ?_).trans
  · rw [sum_singleton]
    refine sum_le_sum fun u _ => ?_
    push_cast
    split <;> exact le_of_eq (by ring)
  intro x hx
  obtain ⟨hx,hn,ht⟩ := mem_filter.mp hx
  obtain ⟨hp,hw,_⟩ := (C.mem_span X).mp hx
  exact ⟨mem_Icc.mpr ⟨hp,hw⟩,(),mem_singleton_self _,ht,hn.rev⟩

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

theorem overcharge (u : Post m) :
    C.cert.reports.avg (fun a => Real.exp (C.excess X u a) - 1) ≤
      1/10^10 * Real.exp (2*10^10*C.tollTotal X) := by
  have hr := (C.assessed X u (fun _ => True)).pay.trans (Real.exp_le_exp.mpr (C.total_fee X))
  rw [Law.restrict] at hr
  simp only [ite_true] at hr
  rw [Law.sub,Law.const]
  apply (sub_le_sub hr (le_refl (1:ℝ))).trans
  let r := C.tollTotal X
  have hh : Real.exp r - 1 ≤ r*Real.exp r := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-r)) (Real.exp_pos r).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    linarith only [h]
  apply hh.trans
  change _ ≤ 1/10^10 * Real.exp (2*10^10*r)
  rw [show 2*10^10*r = (2*10^10-1)*r+r by ring,Real.exp_add,← mul_assoc]
  have ha : 0 ≤ r := C.toll_nn X
  have hb := Real.add_one_le_exp ((2*10^10-1)*r)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos r).le
  norm_num at hb ⊢
  linarith only [ha,hb]

theorem divert_cost (k u : Post m) :
    C.cert.reports.restrict (C.diverted X k) (fun a => Real.exp (C.excess X u a)) ≤
      tieFee X k C.depth * Real.exp (C.tollTotal X) := by
  apply ((C.assessed X u _).at_anchor (C.knots X k)
    (fun _ ha _ hu hc => loosen ha hc hu)).trans
  exact mul_le_mul (C.knot_fee X k) (Real.exp_le_exp.mpr (C.total_fee X))
    (Real.exp_pos _).le (tie_nn _ _ _)

end City

end

end BH

end

/-!
## Intersection counts for one longitudinal slice under transverse translation
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

theorem near_add {r : ℕ} {x y : ZMod m} (z : ZMod m) :
    Near r (x+z) (y+z) ↔ Near r x y := by
  unfold Near
  simp only [add_right_comm x z,add_left_inj]

theorem area_le (A : Finset (Floor m)) {x y : Floor m} {r s : ℕ}
    (h : ∀ z ∈ A, Near r (x 0 + z 0) (y 0) ∧ Near s (x 1 + z 1) (y 1)) :
    A.card ≤ (2*r+1)*(2*s+1) := by
  let f (z : Floor m) := (x 0 + z 0,x 1 + z 1)
  have hf : Function.Injective f := by
    intro a b he
    have he' : a 0 = b 0 ∧ a 1 = b 1 := by simpa [f] using he
    funext i
    fin_cases i
    · exact he'.1
    exact he'.2
  have hs : A.card ≤ (hood (y 0) r ×ˢ hood (y 1) s).card :=
    card_le_card_of_injOn f (fun z hz => mem_product.mpr
      ⟨in_hood.mpr (h z hz).1.rev,in_hood.mpr (h z hz).2.rev⟩) hf.injOn
  rw [card_product] at hs
  exact hs.trans (Nat.mul_le_mul (hood_size _ _) (hood_size _ _))

def Prox (k l : Post m) := ∀ d, Near 36 (k.1 d) (l.1 d)

theorem prox_move (k l : Post m) (x : Cell m) : Prox (move x k) (move x l) ↔ Prox k l := by
  simp only [Prox,move,Pi.add_apply,near_add]

def hits (T : Finset (Post m)) (k : Post m) : ℝ := if k ∈ T then 1 else 0

def crowdAt (T : Finset (Post m)) (k : Post m) : ℝ :=
  ∑ l ∈ T, if Prox k l then 1 else 0

def hit (S T : Finset (Post m)) : ℝ := ∑ k ∈ S, hits T k
def brush (S T : Finset (Post m)) : ℝ := ∑ k ∈ S, crowdAt T k

theorem hit_nn (S T : Finset (Post m)) : 0 ≤ hit S T :=
  sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

theorem brush_nn (S T : Finset (Post m)) : 0 ≤ brush S T :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable {S T : Finset (Post m)} {I : Finset (ZMod m)} {R : Track m}
  {p : Post m} {n d : ℕ} {t : ZMod m}

theorem hit_cap (hs : S.card ≤ n) (T : Finset (Post m)) : hit S T ≤ n := by
  refine (sum_le_sum (s := S) (f := hits T) (g := fun _ => (1:ℝ))
    fun k _ => by unfold hits;split <;> simp).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hs

theorem hit_sum [NeZero m] (hs : S.card ≤ n) (hl : ∀ k ∈ S, axis σ k.1 = t)
    (h : (piece σ R t).card ≤ n) (I : Finset (ZMod m)) :
    ∑ z : Floor m, hit (S.image (move (put σ 0 z))) (stretch σ I R) ≤ (n:ℝ)^2 := by
  simp only [hit,sum_image (move_one _).injOn]
  rw [sum_comm,sq]
  apply (sum_le_sum (s := S) (g := fun _ => (n:ℝ)) _).trans
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  intro k hk
  unfold hits
  rw [sum_boole]
  norm_cast
  apply le_trans _ h
  apply card_le_card_of_injOn (fun z : Floor m => move (put σ 0 z) k)
  · intro z hz
    have hh := (locate (mem_filter.mp hz).2).2
    have he : axis σ (move (put σ 0 z) k).1 = t := by
      simp [axis,move,show k.1 (σ 0) = t from hl k hk]
    rwa [he] at hh
  exact ((move_inj k).comp (show Function.Injective (put σ 0) from
    Function.LeftInverse.injective (g := side σ) fun z => side_put _ _ _)).injOn

def chamber (σ : Equiv.Perm Axis) (I : Finset (ZMod m)) (R : Track m) (t : ZMod m) :=
  stretch σ (I ∩ hood t 36) R

theorem chamber_size (h : ∀ v ∈ I, (piece σ R v).card ≤ d) (t : ZMod m) :
    (chamber σ I R t).card ≤ 73*d := by
  apply card_biUnion_le.trans
  apply (sum_le_sum fun v hv => h v (mem_inter.mp hv).1).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (hood_size _ _))

theorem chamber_bounds (hp : axis σ p.1 = t) (I : Finset (ZMod m)) (R : Track m) :
    crowdAt (stretch σ I R) p ≤ crowdAt (chamber σ I R t) p := by
  unfold crowdAt
  rw [sum_boole,sum_boole]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro k hk
  obtain ⟨hu,hv⟩ := mem_filter.mp hk
  have hn := hv (σ 0)
  change Near 36 (axis σ p.1) (axis σ k.1) at hn
  rw [hp] at hn
  exact mem_filter.mpr ⟨contained σ R
    (mem_inter.mpr ⟨(locate hu).1,in_hood.mpr hn⟩) (locate hu).2,hv⟩

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable {S T : Finset (Post m)} {I : Finset (ZMod m)} {R : Track m}
  {p : Post m} {n d : ℕ} {t : ZMod m}

theorem brush_cap (hs : S.card ≤ n) (hl : ∀ k ∈ S, axis σ k.1 = t)
    (h : ∀ v ∈ I, (piece σ R v).card ≤ d) :
    brush S (stretch σ I R) ≤ n*(73*(d:ℝ)) := by
  apply (sum_le_sum (g := fun _ => 73*(d:ℝ)) _).trans
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  intro k hk
  apply (chamber_bounds (hl k hk) I R).trans
  rw [crowdAt,sum_boole]
  exact_mod_cast (card_filter_le _ _).trans (chamber_size h t)

theorem brush_sum [NeZero m] (hs : S.card ≤ n) (hl : ∀ k ∈ S, axis σ k.1 = t)
    (h : ∀ v ∈ I, (piece σ R v).card ≤ d) :
    ∑ z : Floor m, brush (S.image (move (put σ 0 z))) (stretch σ I R) ≤
      n*(73*(d:ℝ)*5625) := by
  simp only [brush,sum_image (move_one _).injOn]
  rw [sum_comm]
  apply (sum_le_sum (s := S) (g := fun _ => 73*(d:ℝ)*5625) _).trans
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  intro k hk
  have he (z : Floor m) : axis σ (move (put σ 0 z) k).1 = t := by
    simp [axis,move,show k.1 (σ 0) = t from hl k hk]
  apply (sum_le_sum (s := univ) fun z _ => chamber_bounds (he z) I R).trans
  unfold crowdAt
  rw [sum_comm]
  apply (sum_le_sum (g := fun _ => (5625:ℝ)) _).trans
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast chamber_size h t) (by norm_num)
  intro l _
  rw [sum_boole]
  norm_cast
  apply le_trans _ (show (2*36+1)*(2*36+1) ≤ (5625:ℕ) by decide)
  apply area_le _ (x := side σ k.1) (y := side σ l.1)
  intro z hz
  have hu := (mem_filter.mp hz).2
  simpa only [move,side_0,side_1,Pi.add_apply,put_1,put_2] using
    And.intro (hu (σ 1)) (hu (σ 2))

end Road

end

section

theorem layers_est (w : ℕ) (f : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ u : ℕ, 1 ≤ u → f u ≤ a*(u:ℝ)^3*muffle u) :
    ∑ u ∈ layers w, f u ≤ a/10^25 / 7 := by
  have he : ∑ u ∈ layers w, (1/8:ℝ)^u ≤ 1/7 := by
    rw [show layers w = Finset.Ico 1 (w+1) by ext x; simp [layers]]
    convert geom_sum_Ico_le_of_lt_one (m := 1) (n := w+1)
      (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) using 1
    norm_num
  have h (u : ℕ) (hu : u ∈ layers w) : f u ≤ a/10^25 * (1/8:ℝ)^u := by
    apply (hf u (mem_Icc.mp hu).1).trans
    have hb : (u:ℝ)^3 ≤ ((2:ℝ)^u)^3 := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (Nat.lt_two_pow_self (n := u)).le
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb ha) (muffle_nn _)).trans
    rw [muffle,show (1/8:ℝ) = (2:ℝ)^3*(1/64) by norm_num,mul_pow,← pow_mul,← pow_mul,
      Nat.mul_comm 3 u]
    exact le_of_eq (by ring)
  apply (sum_le_sum h).trans
  rw [← mul_sum,← mul_one_div (a/10^25)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

def glance (w : ℕ) (x y : Floor m) :=
  ∑ u ∈ layers w, if ∀ d, Near (5000*u) (x d) (y d) then muffle u else 0

theorem glance_nn (w : ℕ) (x y : Floor m) : 0 ≤ glance w x y :=
  sum_nonneg fun _ _ => ite_nonneg (muffle_nn _) le_rfl

theorem glance_sum [NeZero m] (w : ℕ) (x y : Floor m) :
    (∑ z, glance w (x+z) y) ≤ (2:ℝ)/10^18 := by
  unfold glance
  rw [sum_comm]
  apply le_trans _ (show (10001:ℝ)^2/10^25/7 ≤ 2/10^18 by norm_num)
  apply layers_est _ _ (by positivity)
  intro u hu
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (muffle_nn _)
  have ha : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hx : (2*(5000*(u:ℝ))+1)*(2*(5000*u)+1) ≤ 10001^2*(u:ℝ)^3 := by
    have hj : 2*(5000*(u:ℝ))+1 ≤ 10001*u := by linarith only [ha]
    apply (mul_self_le_mul_self (by positivity) hj).trans
    rw [← sq,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by decide)) (by positivity)
  apply le_trans _ hx
  norm_cast
  exact area_le _ (x := x) (y := y) fun z hz =>
    ⟨(mem_filter.mp hz).2 0,(mem_filter.mp hz).2 1⟩

theorem glance_cap [NeZero m] (w : ℕ) (x y : Floor m) :
    glance w x y ≤ (2:ℝ)/10^18 := by
  apply le_trans _ (glance_sum w x y)
  have ht := single_le_sum
    (f := fun z => glance w (x+z) y) (fun _ _ => glance_nn _ _ _) (mem_univ (0 : Floor m))
  rw [add_zero] at ht
  exact ht

end Road

end

end BH

end

/-!
## Folded paths and localized bounds for three types of interaction
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

open Sway Road

def maxPiece (wind : Bool) : ℕ := if wind then 3 else 5

def paceMax (wind : Bool) : ℕ := if wind then 1 else 2

def massPiece (wind : Bool) : ℕ := 12*paceMax wind

def maxClose (wind : Bool) : ℕ := 12*(73*maxPiece wind)

structure Tour (m w : ℕ) (wind : Bool) (σ : Equiv.Perm Axis) (I : Finset (ZMod m)) where
  d : ℕ
  J : ℕ → Finset (ZMod m)
  R : Sway.Draw w → Floor m → Track m
  k : ZMod m → ℕ
  small : w ≤ m
  valid : ∀ i < d, i ≤ w
  cover : ∀ t ∈ I, ∃ i ∈ range d, t ∈ J i
  select : ∀ i < d, J i ⊆ I
  size : ∀ i < d, (J i).card ≤ 8
  total : ∀ i < d, ∑ t ∈ J i, k t ≤ 12
  speed : ∀ Y z, Speed (R Y z) (paceMax wind) (paceMax wind)
  count : ∀ Y z, ∀ t ∈ I, (piece σ (R Y z) t).card ≤ k t
  shift : ∀ Y z t, R Y z t = R Y 0 t + z
  localStep : ∀ i < d, ∀ t ∈ J i, ∀ f : Floor m → Floor m → ℝ,
    Local (w := w) (n := m) i (fun Y z => f (R Y z t) (R Y z (t+1)))

namespace Tour

variable {m w : ℕ} {wind : Bool} {σ : Equiv.Perm Axis} {I : Finset (ZMod m)}
  (B : Tour m w wind σ I)

theorem slow (Y : Sway.Draw w) (z : Floor m) : Speed (B.R Y z) 2 2 := by
  intro t
  have hu : paceMax wind ≤ 2 := by cases wind <;> decide
  exact ⟨((B.speed Y z) t).1.enlarge hu,((B.speed Y z) t).2.enlarge hu⟩

theorem piece_shift (Y : Sway.Draw w) (z : Floor m) (t : ZMod m) :
    piece σ (B.R Y z) t = (piece σ (B.R Y 0) t).image (move (put σ 0 z)) := by
  unfold piece
  rw [B.shift Y z t,B.shift Y z (t+1)]
  simpa only [add_zero t] using slice_add σ t 0 (B.R Y 0 t) (B.R Y 0 (t+1)) z

theorem sum_local {i : ℕ} (hi : i < B.d) (f : ZMod m → Floor m → Floor m → ℝ) :
    Local (w := w) (n := m) i (fun Y z => ∑ t ∈ B.J i, f t (B.R Y z t) (B.R Y z (t+1))) where
  early p hp Y u z := sum_congr rfl fun t ht => (B.localStep i hi t ht (f t)).early p hp Y u z
  late p hp Y u z := sum_congr rfl fun t ht => (B.localStep i hi t ht (f t)).late p hp Y u z

end Tour

end

section

open Sway Roof Road

namespace Tour

variable {m w : ℕ} [NeZero m] {wind : Bool} {σ : Equiv.Perm Axis} {I : Finset (ZMod m)}
  (B : Tour m w wind σ I) {T : Track m} {i : ℕ}

theorem limit (h : Speed T (paceMax wind) (paceMax wind)) (σ : Equiv.Perm Axis) (t : ZMod m) :
    (piece σ T t).card ≤ maxPiece wind :=
  (h.piece_size σ t).trans (by cases wind <;> decide)

theorem one_dir (h : Speed T (paceMax wind) (paceMax wind))
    (σ : Equiv.Perm Axis) (t : ZMod m) (d : Axis) :
    (swing σ t (T t) (T (t+1)) d).card ≤ paceMax wind := by
  apply (swing_count _ _ _ _ _).trans
  fin_cases d
  · change 1 ≤ paceMax wind
    cases wind <;> decide
  · exact near_iff.mp (h t).1
  exact near_iff.mp (h t).2

theorem matchBound (h : Speed T (paceMax wind) (paceMax wind)) (Y : Sway.Draw w)
    {t : ZMod m} (ht : t ∈ I) :
    ∑ z : Floor m, hit (piece σ (B.R Y z) t) (stretch σ I T) ≤
      B.k t * (paceMax wind : ℝ) := by
  conv_lhs => arg 2; ext z; rw [B.piece_shift Y z t]
  simp only [hit,sum_image (move_one _).injOn]
  rw [sum_comm]
  apply (sum_le_sum (s := piece σ (B.R Y 0) t) (g := fun _ => (paceMax wind:ℝ)) _).trans
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast B.count Y 0 t ht) (by positivity)
  intro k hk
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp hk
  obtain ⟨hl,ho⟩ := ends_at hd
  unfold hits
  rw [sum_boole]
  norm_cast
  apply le_trans _ (one_dir h σ t d)
  apply card_le_card_of_injOn (fun z : Floor m => move (put σ 0 z) k)
  · intro z hz
    have hh := (locate (mem_filter.mp hz).2).2
    have he : axis σ (move (put σ 0 z) k).1 = t := by
      simp [axis,move,show k.1 (σ 0) = t from hl]
    rw [he] at hh
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hh
    have he' : d = a := σ.injective (Option.some.inj (ho.symm.trans (ends_at ha).2))
    subst d
    exact ha
  exact ((move_inj k).comp (show Function.Injective (put σ 0) from
    Function.LeftInverse.injective (g := side σ) fun z => side_put _ _ _)).injOn

end Tour

end

section

open Sway Roof Road

namespace Tour

variable {m w : ℕ} [NeZero m] {wind : Bool} {σ : Equiv.Perm Axis} {I : Finset (ZMod m)}
  (B : Tour m w wind σ I) {T : Track m} {i : ℕ}

def equalScore (T : Track m) (i : ℕ) : Score w m :=
  fun Y z => ∑ t ∈ B.J i, hit (piece σ (B.R Y z) t) (stretch σ I T)

def nearScore (T : Track m) (i : ℕ) : Score w m :=
  fun Y z => ∑ t ∈ B.J i, brush (piece σ (B.R Y z) t) (stretch σ I T)

def glanceScore (H : ℕ) (T : Track m) (i : ℕ) : Score w m :=
  fun Y z => ∑ t ∈ B.J i, glance H (B.R Y z t) (T t)

theorem equalBudget (h : Speed T (paceMax wind) (paceMax wind)) (hi : i < B.d) :
    Budget i 12 (massPiece wind) (B.equalScore T i) where
  toLocal := B.sum_local hi fun t x y => hit (Road.slice σ t x y) (stretch σ I T)
  nn _ _ := sum_nonneg fun _ _ => hit_nn _ _
  cap Y z := by
    apply (sum_le_sum fun t ht => hit_cap (B.count Y z t (B.select i hi ht)) _).trans
    exact_mod_cast B.total i hi
  mass Y := by
    unfold equalScore
    rw [sum_comm]
    apply (sum_le_sum fun t ht => B.matchBound h Y (B.select i hi ht)).trans
    rw [← sum_mul,massPiece]
    exact_mod_cast Nat.mul_le_mul_right _ (B.total i hi)

theorem nearBudget (h : Speed T (paceMax wind) (paceMax wind)) (hi : i < B.d) :
    Budget i (maxClose wind) (maxClose wind*5625) (B.nearScore T i) where
  toLocal := B.sum_local hi fun t x y => brush (Road.slice σ t x y) (stretch σ I T)
  nn _ _ := sum_nonneg fun _ _ => brush_nn _ _
  cap Y z := by
    apply (sum_le_sum fun t ht => brush_cap (B.count Y z t (B.select i hi ht))
      (fun _ hk => (grounded hk).1) (fun _ _ => limit h _ _)).trans
    rw [← sum_mul,maxClose]
    exact_mod_cast Nat.mul_le_mul_right _ (B.total i hi)
  mass Y := by
    unfold nearScore
    rw [sum_comm]
    apply (sum_le_sum (g := fun t => (B.k t:ℝ)*(73*maxPiece wind*5625)) _).trans
    · rw [← sum_mul,← mul_assoc _ (73*_)]
      exact mul_le_mul_of_nonneg_right (by
        unfold maxClose
        exact_mod_cast Nat.mul_le_mul_right _ (B.total i hi)) (by norm_num)
    intro t ht
    conv_lhs => arg 2; ext z; rw [B.piece_shift Y z t]
    exact brush_sum (B.count Y 0 t (B.select i hi ht))
      (fun _ hk => (grounded hk).1) (fun _ _ => limit h _ _)

end Tour

end

section

open Sway Roof Road

namespace Tour

variable {m w : ℕ} [NeZero m] {wind : Bool} {σ : Equiv.Perm Axis} {I : Finset (ZMod m)}
  (B : Tour m w wind σ I) {T : Track m} {i : ℕ}

theorem glanceBudget (T : Track m) (H : ℕ) (hi : i < B.d) :
    Budget i (16/10^18) (16/10^18) (B.glanceScore H T i) where
  toLocal := B.sum_local hi fun t x _ => glance H x (T t)
  nn _ _ := sum_nonneg fun _ _ => glance_nn _ _ _
  cap Y z := by
    apply (sum_le_sum fun _ _ => glance_cap _ _ _).trans
    rw [sum_const,nsmul_eq_mul]
    linarith only [show ((B.J i).card:ℝ) ≤ 8 by exact_mod_cast B.size i hi]
  mass Y := by
    unfold glanceScore
    rw [sum_comm]
    apply (sum_le_sum (g := fun _ => (2:ℝ)/10^18) _).trans
    · rw [sum_const,nsmul_eq_mul]
      linarith only [show ((B.J i).card:ℝ) ≤ 8 by exact_mod_cast B.size i hi]
    intro t _
    conv_lhs => arg 2; ext z; rw [B.shift Y z t]
    exact glance_sum _ _ _

end Tour

end

end BH

end

/-!
## Exponential moment and transverse conditioning estimates for paired paths
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

namespace Sway

variable {m w i : ℕ} [NeZero m] {G : Score w m} {a b c : ℝ}

theorem Budget.rescale (h : Budget i (c*a) (c*b) G) (hc : 0 < c) (hi : i ≤ w) (hm : w ≤ m) :
    Quote i (fun j => c*rate a b j) G := by
  have hv : Budget i a b (fun Y z => G Y z / c) := by
    refine ⟨⟨?_,?_⟩,fun Y z => div_nonneg (h.nn Y z) hc.le,?_,?_⟩
    · intro p hp Y u z;rw [h.early p hp]
    · intro p hp Y u z;rw [h.late p hp]
    · intro Y z;rw [div_le_iff₀ hc,mul_comm];exact h.cap _ _
    intro Y;rw [← sum_div,div_le_iff₀ hc,mul_comm];exact h.mass _
  simpa only [mul_div_cancel₀ _ hc.ne'] using (hv.quote hi hm).scale hc.le

theorem integral_sides (wind : Bool) :
    integral 12 (massPiece wind) ≤ if wind then 225 else 306 := by
  cases wind <;> norm_num [massPiece,paceMax,integral,interval,sum_range_succ,span,width,min_def]

end Sway

end

section

open Sway Roof Road

namespace Tour

variable {m w : ℕ} [NeZero m] {wind : Bool} {σ : Equiv.Perm Axis} {I : Finset (ZMod m)}
  (B : Tour m w wind σ I) {T : Track m} {i : ℕ}

def eqRate (full : Bool) : ℝ := if full then 1001/10^6 else 2/(36*10^6)
def closeRate (full : Bool) : ℝ := if full then 284/10^10 else 193/10*(45/10^12)
def flareRate : ℝ := 2*10^10

theorem eqRate_nn (full : Bool) : 0 ≤ eqRate full := by cases full <;> norm_num [eqRate]
theorem closeRate_nn (full : Bool) : 0 ≤ closeRate full := by cases full <;> norm_num [closeRate]
theorem flareRate_nn : 0 ≤ flareRate := by norm_num [flareRate]

def factor (wind full : Bool) : ℝ :=
  if wind then (if full then 165/100 else 10051/10000)
  else (if full then 24/10 else 1009/1000)

def tollRate (wind full : Bool) (j : ℕ) :=
  1014/1000*(eqRate full*Sway.rate 12 (massPiece wind) j +
    closeRate full*(maxClose wind*Sway.rate 1 5625 j) +
    flareRate*(16/10^18*Sway.rate 1 1 j))

theorem admissible (wind full : Bool) : Cost (tollRate wind full) (factor wind full) := by
  have h0 : 0 ≤ factor wind full := by cases wind <;> cases full <;> norm_num [factor]
  refine ⟨h0,?_⟩
  intro d
  have a := (total_rate (by norm_num) (by positivity) d).trans (integral_sides wind)
  have b := (total_rate (by norm_num) (by norm_num) d).trans integral_bounds.2.2
  have c := (total_rate (by norm_num) (by norm_num) d).trans integral_bounds.1
  simp only [tollRate,sum_add_distrib,← mul_sum]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left a (eqRate_nn full))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b
        (Nat.cast_nonneg _)) (closeRate_nn full)))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c (by positivity)) flareRate_nn))
        (by positivity)) h0))
  cases wind <;> cases full <;>
    norm_num [eqRate,closeRate,flareRate,maxClose,maxPiece,factor]

end Tour

end

section

open Sway Roof Road

namespace Tour

variable {m w : ℕ} [NeZero m] {wind : Bool} {σ : Equiv.Perm Axis} {I : Finset (ZMod m)}
  (B : Tour m w wind σ I) {T : Track m} {i : ℕ}

def logScore (H : ℕ) (full : Bool) (T : Track m) (i : ℕ) : Score w m :=
  fun Y z => eqRate full * B.equalScore T i Y z + closeRate full * B.nearScore T i Y z +
    flareRate * B.glanceScore H T i Y z

def amount (H : ℕ) (full : Bool) (T : Track m) (i : ℕ) : Score w m :=
  fun Y z => Real.exp (B.logScore H full T i Y z)-1

def ceiling (full : Bool) : ℝ := if full then 1014/1000 else 100001/100000

variable (H : ℕ) (full : Bool)

theorem log_nn (h : Speed T (paceMax wind) (paceMax wind)) (hi : i < B.d)
    (Y : Sway.Draw w) (z : Floor m) : 0 ≤ B.logScore H full T i Y z :=
  add_nonneg (add_nonneg
    (mul_nonneg (eqRate_nn _) ((B.equalBudget h hi).nn _ _))
    (mul_nonneg (closeRate_nn _) ((B.nearBudget h hi).nn _ _)))
    (mul_nonneg flareRate_nn ((B.glanceBudget _ _ hi).nn _ _))

theorem cap (h : Speed T (paceMax wind) (paceMax wind)) (hi : i < B.d)
    (Y : Sway.Draw w) (z : Floor m) : 1+B.amount H full T i Y z ≤ ceiling full := by
  rw [amount,add_sub_cancel]
  apply le_trans (Real.exp_le_exp.mpr (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ((B.equalBudget h hi).cap Y z) (eqRate_nn full))
    (mul_le_mul_of_nonneg_left ((B.nearBudget h hi).cap Y z) (closeRate_nn full)))
    (mul_le_mul_of_nonneg_left ((B.glanceBudget T H hi).cap Y z) flareRate_nn)))
  apply (Real.exp_bound_div_one_sub_of_interval ?_ ?_).trans
  all_goals cases wind <;> cases full <;>
    norm_num [eqRate,closeRate,flareRate,ceiling,maxClose,maxPiece]

end Tour

end

section

open Sway Roof Road

namespace Tour

variable {m w : ℕ} [NeZero m] {wind : Bool} {σ : Equiv.Perm Axis} {I : Finset (ZMod m)}
  (B : Tour m w wind σ I) {T : Track m} {i : ℕ}

theorem posted (H : ℕ) (full : Bool)
    (h : Speed T (paceMax wind) (paceMax wind)) (hi : i < B.d) :
    Quote i (tollRate wind full) (B.amount H full T i) := by
  have a := ((B.equalBudget h hi).quote (B.valid i hi) B.small).scale (eqRate_nn full)
  have b := (Budget.rescale (G := B.nearScore T i) (a := 1) (b := 5625)
    (c := maxClose wind) (by rw [mul_one]; exact B.nearBudget h hi)
    (by cases wind <;> norm_num [maxClose,maxPiece]) (B.valid i hi) B.small).scale (closeRate_nn full)
  have c := (Budget.rescale (G := B.glanceScore H T i) (a := 1) (b := 1)
    (c := 16/10^18) (by rw [mul_one]; exact B.glanceBudget T H hi)
    (by positivity) (B.valid i hi) B.small).scale flareRate_nn
  have hs := (a.add b).add c
  have hv : Local i (B.logScore H full T i) := hs.toLocal
  apply (hs.scale (by norm_num : (0:ℝ) ≤ 1014/1000)).minor
  · constructor
    · intro p hp Y u z; unfold amount; rw [hv.early p hp]
    intro p hp Y u z; unfold amount; rw [hv.late p hp]
  · exact fun Y z => sub_nonneg.mpr (Real.one_le_exp (B.log_nn H full h hi _ _))
  intro Y z
  let x := B.logScore H full T i Y z
  change Real.exp x - 1 ≤ 1014/1000*x
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  have hh : Real.exp x ≤ 1014/1000 := by
    have hc := B.cap H full h hi Y z
    rw [amount,add_sub_cancel] at hc
    exact hc.trans (by cases full <;> norm_num [ceiling])
  linarith only [he,mul_le_mul_of_nonneg_right hh (show 0 ≤ x from B.log_nn H full h hi Y z)]

end Tour

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

open Tour

def contact (full : Bool) (S T : Finset (Post m)) :=
  eqRate full * hit S T + closeRate full * brush S T

def budget (H : ℕ) (σ : Equiv.Perm Axis) (I : Finset (ZMod m)) (R T : Track m)
    (full : Bool) :=
  Real.exp (contact full (stretch σ I R) (stretch σ I T) +
    flareRate*(1/10^36 + ∑ t ∈ I, glance H (R t) (T t)))

theorem budget_nn (H : ℕ) (σ : Equiv.Perm Axis) (I : Finset (ZMod m)) (R T : Track m)
    (full : Bool) : 0 ≤ budget H σ I R T full := (Real.exp_pos _).le

theorem surcharge : Real.exp (flareRate*(1/10^36)) ≤ 1+1/10^8 := by
  apply (Real.exp_bound_div_one_sub_of_interval ?_ ?_).trans <;> norm_num [flareRate]

end Road

end

section

open Sway Roof Road

namespace Tour

variable {m w : ℕ} [NeZero m] {wind : Bool} {σ : Equiv.Perm Axis} {I : Finset (ZMod m)}
  (B : Tour m w wind σ I) {T : Track m} {i : ℕ}

omit [NeZero m] in
theorem gather (R : Track m) (f : Post m → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∑ k ∈ stretch σ I R, f k) ≤ ∑ i ∈ range B.d, ∑ t ∈ B.J i, ∑ k ∈ piece σ R t, f k := by
  apply le_trans (collect (T := piece σ R) (I := I) hf (fun _ hk => mem_biUnion.mp hk))
  exact collect (fun t => sum_nonneg fun k _ => hf k) B.cover

omit [NeZero m] in
theorem weight_bound (T : Track m) (H : ℕ) (full : Bool) (Y : Sway.Draw w) (z : Floor m) :
    budget H σ I (B.R Y z) T full ≤ (1+1/10^8) *
      multiplier (fun i Y => B.amount H full T i Y z) 0 B.d Y := by
  let R := B.R Y z
  let U := stretch σ I T
  have h₁ := B.gather R (hits U) (fun _ => ite_nonneg zero_le_one le_rfl)
  have h₂ := B.gather R (crowdAt U)
    (fun _ => sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)
  have h₃ := collect (f := fun t => glance H (R t) (T t)) (fun _ => glance_nn _ _ _) B.cover
  simp only [multiplier,amount,zero_add,add_sub_cancel,← Real.exp_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right surcharge (Real.exp_pos _).le)
  rw [budget,← Real.exp_add,Real.exp_le_exp]
  simp only [logScore,sum_add_distrib,← mul_sum]
  rw [mul_add flareRate,add_left_comm _ (flareRate * (1/10^36))]
  exact add_le_add le_rfl (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (eqRate_nn _))
    (mul_le_mul_of_nonneg_left h₂ (closeRate_nn _)))
    (mul_le_mul_of_nonneg_left h₃ flareRate_nn))

theorem expected (h : Speed T (paceMax wind) (paceMax wind)) (H : ℕ)
    (full : Bool) (z : Floor m) :
    uniform (fun Y => budget H σ I (B.R Y z) T full) ≤ (1+1/10^8) * factor wind full := by
  apply (uniform_mono fun Y => B.weight_bound T H full Y z).trans
  rw [uniform_scale]
  exact mul_le_mul_of_nonneg_left (plain (admissible wind full) (fun i hi =>
    B.posted H full h hi) z) (by positivity)

end Tour

end

section

open Sway Roof Road

namespace Tour

variable {m w : ℕ} [NeZero m] {wind : Bool} {σ : Equiv.Perm Axis} {I : Finset (ZMod m)}
  (B : Tour m w wind σ I) {T : Track m} {i : ℕ}

def localFactor (wind full : Bool) : ℝ :=
  (1+1/10^8)*(ceiling full*(factor wind full)^2)

theorem localized (h : Speed T (paceMax wind) (paceMax wind)) (H : ℕ) (full : Bool)
    {t : ZMod m} (ht : t ∈ I) (f : Floor m → Floor m → ℝ) (hf : ∀ x y, 0 ≤ f x y) :
    uniform (fun Y => uniform (fun z => f (B.R Y z t) (B.R Y z (t+1)) *
      budget H σ I (B.R Y z) T full)) ≤
    localFactor wind full * uniform (fun Y =>
      uniform fun z => f (B.R Y z t) (B.R Y z (t+1))) := by
  obtain ⟨i,hi,ht⟩ := B.cover _ ht
  have hu := mem_range.mp hi
  have a := anchored (admissible wind full) (fun i hi => B.posted H full h hi)
    hu (B.valid _ hu) B.small (B.localStep i hu t ht f) (fun _ _ => hf _ _) (B.cap H full h hu)
  rw [localFactor,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 1+1/10^8))
  rw [← uniform_scale]
  apply uniform_mono
  intro Y
  rw [← uniform_scale]
  apply uniform_mono
  intro z
  rw [mul_left_comm (1+(1:ℝ)/10^8)]
  exact mul_le_mul_of_nonneg_left (B.weight_bound _ _ _ _ _) (hf _ _)

theorem open_factor (full : Bool) :
    (1+1/10^8)*factor false full ≤ if full then 241/100 else 10091/10000 := by
  cases full <;> norm_num [factor]

theorem loop_factor (full : Bool) :
    localFactor true full ≤ if full then 277/100 else 10103/10000 := by
  cases full <;> norm_num [localFactor,ceiling,factor]

end Tour

end

end BH

end

/-!
## An open path along any displacement on the discrete torus
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

theorem floor_step {x y : ℝ} (h : |y-x| ≤ 1) : |⌊y⌋-⌊x⌋| ≤ 1 := by
  rw [abs_le] at h
  have h1 : (⌊y⌋:ℝ)-⌊x⌋ < 2 := by linarith only [h.2,Int.floor_le y,Int.lt_floor_add_one x]
  have h2 : (⌊x⌋:ℝ)-⌊y⌋ < 2 := by linarith only [h.1,Int.floor_le x,Int.lt_floor_add_one y]
  norm_cast at h1 h2
  rw [abs_le]
  omega

theorem drift_step {w i j : ℕ} (Y : Sway.Draw w) (a : Fin 2) (hi : i ≤ w) (hj : j ≤ w)
    (hv : i ≤ j+1) (hu : j ≤ i+1) :
    Near 1 (Sway.drift m Y i a) (Sway.drift m Y j a) := by
  have hx (t : ℕ) (ht : t ≤ w) : Near 1 (Sway.drift m Y t a) (Sway.drift m Y (t+1) a) := by
    refine ⟨_,by simpa using floor_step (Sway.offset_step Y ht a),?_⟩
    simp only [Int.cast_sub,Sway.drift,add_sub_cancel]
  rcases show j = i ∨ j = i+1 ∨ i = j+1 by omega with he|he|he
  · rw [he]; exact near_self _ _
  · rw [he]; exact hx i hi
  rw [he]
  exact (hx _ hj).rev

def wave {w : ℕ} (R : Track m) (f : ZMod m → ℕ) (Y : Sway.Draw w)
    (z : Floor m) : Track m := fun t => R t + Sway.drift m Y (f t) + z

theorem wave_local {w i : ℕ} {t : ZMod m} (R : Track m) (f : ZMod m → ℕ)
    (h : i ≤ f t ∧ f t ≤ i+1) (k : i ≤ f (t+1) ∧ f (t+1) ≤ i+1)
    (F : Floor m → Floor m → ℝ) :
    Local (w := w) (n := m) i (fun Y z => F (wave R f Y z t) (wave R f Y z (t+1))) where
  early p hp Y u z := by
    simp only [wave,drift_early _ _ _ _ (h.2.trans hp),drift_early _ _ _ _ (k.2.trans hp)]
  late p hp Y u z := by
    simp only [wave,drift_done _ _ _ _ (hp.trans h.1),drift_done _ _ _ _ (hp.trans k.1)]
    congr 1 <;> abel

theorem wave_shift {w : ℕ} (R : Track m) (f : ZMod m → ℕ) (Y : Sway.Draw w)
    (z : Floor m) (t : ZMod m) : wave R f Y z t = wave R f Y 0 t + z := by
  simp only [wave,add_zero]

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

def mirror (d : ℕ) (t : ZMod m) := min t.val (d-t.val)

def turnsAt (d : ℕ) (t : ZMod m) := min t.val (d-1-t.val)

variable [NeZero m] {d : ℕ} {t : ZMod m}

theorem step_val (t : ZMod m) : (t+1).val = t.val+1 ∨
    ((t+1).val = 0 ∧ t.val+1 = m) := by
  have he : t+1 = ((t.val+1:ℕ):ZMod m) := by simp
  rw [he]
  have ht := t.val_lt
  rcases lt_or_eq_of_le (show t.val+1 ≤ m by omega) with h|h
  · exact Or.inl (ZMod.val_natCast_of_lt h)
  exact Or.inr ⟨by rw [h,ZMod.natCast_self,ZMod.val_zero],h⟩

theorem turn_step (hd : d ≤ m) (t : ZMod m) :
    (turnsAt d t ≤ mirror d t ∧ mirror d t ≤ turnsAt d t+1) ∧
    (turnsAt d t ≤ mirror d (t+1) ∧ mirror d (t+1) ≤ turnsAt d t+1) := by
  unfold mirror turnsAt
  rcases step_val t with h|h <;> omega

theorem turn_level (_hd : d ≤ m) {i : ℕ} :
    (univ.filter (fun t : ZMod m => t.val < d ∧ turnsAt d t = i)).card ≤ 2 := by
  have hs : univ.filter (fun t : ZMod m => t.val < d ∧ turnsAt d t = i) ⊆
      {(i:ZMod m),((d-1-i:ℕ):ZMod m)} := by
    intro t ht
    obtain ⟨_,ht,he⟩ := mem_filter.mp ht
    rw [mem_insert,mem_singleton]
    unfold turnsAt at he
    rcases show t.val = i ∨ t.val = d-1-i by omega with h|h
    · exact Or.inl (h ▸ (ZMod.natCast_zmod_val t).symm)
    exact Or.inr (h ▸ (ZMod.natCast_zmod_val t).symm)
  exact (card_le_card hs).trans (card_insert_le _ _)

theorem span_iff (hd : d ≤ m) : t ∈ spanAt 0 d ↔ t.val < d := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hh := mem_range.mp hi
    rw [zero_add,ZMod.val_natCast_of_lt (hh.trans_le hd)]
    exact hh
  exact fun h => mem_image.mpr ⟨t.val,mem_range.mpr h,by simp⟩

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

def swayTo (p : ZMod m) (u : ℕ) : ZMod m :=
  ((max (-(u:ℤ)) (min (u:ℤ) p.valMinAbs) : ℤ) : ZMod m)

def walkTo (p : Floor m) : Track m := fun t a => swayTo (p a) (mirror m t)

theorem swayTo_done {p : ZMod m} {u : ℕ} (h : p.valMinAbs.natAbs ≤ u) :
    swayTo p u = p := by
  have hh : max (-(u:ℤ)) (min (u:ℤ) p.valMinAbs) = p.valMinAbs := by omega
  rw [swayTo,hh,ZMod.coe_valMinAbs]

theorem swayTo_step (p : ZMod m) {i j : ℕ} (h : i ≤ j+1) (k : j ≤ i+1) :
    Near 1 (swayTo p i) (swayTo p j) := by
  unfold swayTo
  refine ⟨(max (-(j:ℤ)) (min (j:ℤ) p.valMinAbs)) - max (-(i:ℤ)) (min (i:ℤ) p.valMinAbs),
    by rw [abs_le];omega,?_⟩
  rw [Int.cast_sub,add_sub_cancel]

theorem near_pair {r s : ℕ} {a a' c c' : ZMod m} (h : Near r a a') (h' : Near s c c') :
    Near (r+s) (a+c) (a'+c') := by
  apply ((near_add c).mpr h).step
  rw [add_comm a' c,add_comm a' c']
  exact (near_add _).mpr h'

variable [NeZero m] {d : ℕ}

omit [NeZero m] in
theorem walk_zero (p : Floor m) : walkTo p 0 = 0 := by
  funext a
  simp [walkTo,mirror,swayTo,max_def,min_def]
  split_ifs <;> simp_all

theorem walk_end (p : Floor m) (hd : d ≤ m/2) (hp : ∀ a, (p a).valMinAbs.natAbs ≤ d) :
    walkTo p d = p := by
  funext a
  apply swayTo_done
  have ht := NeZero.pos m
  rw [mirror,ZMod.val_natCast_of_lt (by omega)]
  have := hp a
  omega

theorem wave_walk (hd : d ≤ m) (p : Floor m) (Y : Sway.Draw d) (z : Floor m) :
    Speed (wave (walkTo p) (mirror d) Y z) 2 2 := by
  intro t
  have h (a : Fin 2) : Near 2 (wave (walkTo p) (mirror d) Y z t a)
      (wave (walkTo p) (mirror d) Y z (t+1) a) := by
    have ht := turn_step hd t
    have hu := turn_step (le_refl m) t
    apply (near_add (z a)).mpr
    apply near_pair (r := 1) (s := 1)
    · exact swayTo_step (p a) (by omega) (by omega)
    exact drift_step Y a ((min_le_right _ _).trans (Nat.sub_le _ _))
      ((min_le_right _ _).trans (Nat.sub_le _ _)) (by omega) (by omega)
  exact ⟨h _,h _⟩

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable [NeZero m] {d : ℕ}

def outward (σ : Equiv.Perm Axis) (p : Floor m) (hd : d ≤ m/2) :
    Tour m d false σ (spanAt 0 d) where
  d := d
  J i := univ.filter fun t => t.val < d ∧ turnsAt d t = i
  R := wave (walkTo p) (mirror d)
  k _ := 5
  small := by omega
  valid _ hi := hi.le
  cover t ht := by
    have hj := (span_iff (by omega : d ≤ m)).mp ht
    exact ⟨turnsAt d t,mem_range.mpr ((min_le_left _ _).trans_lt hj),
      mem_filter.mpr ⟨mem_univ _,hj,rfl⟩⟩
  select i _ t ht := (span_iff (by omega : d ≤ m)).mpr (mem_filter.mp ht).2.1
  size i _ := (turn_level (by omega : d ≤ m) (i := i)).trans (by decide)
  total i _ := by
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (turn_level (by omega : d ≤ m))).trans (by decide)
  speed Y z := wave_walk (by omega) _ Y z
  count Y z t _ := (wave_walk (by omega) p Y z).piece_size σ t
  shift := wave_shift _ _
  localStep i _ t ht := by
    rw [← (mem_filter.mp ht).2.2]
    have h := turn_step (by omega : d ≤ m) t
    exact wave_local _ _ h.1 h.2

theorem outward_ends (p : Floor m) (hd : d ≤ m/2) (hp : ∀ a, (p a).valMinAbs.natAbs ≤ d)
    (Y : Sway.Draw d) :
    (outward σ p hd).R Y 0 0 = 0 ∧ (outward σ p hd).R Y 0 d = p := by
  have h₁ : mirror d (0:ZMod m) = 0 := by simp [mirror]
  have h₂ : mirror d (d:ZMod m) = 0 := by
    have := NeZero.pos m
    rw [mirror,ZMod.val_natCast_of_lt (by omega),Nat.sub_self,_root_.min_zero]
  change wave _ _ _ _ _ = _ ∧ wave _ _ _ _ _ = _
  simp only [wave,h₁,h₂,walk_zero,walk_end p hd hp,Sway.drift_zero,add_zero,and_self]

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable [NeZero m]

theorem direction {x : Cell m} (hx : x ≠ 0) :
    ∃ (σ : Equiv.Perm Axis) (d : ℕ) (p : Floor m), 0 < d ∧ d ≤ m/2 ∧
      (∀ a, (p a).valMinAbs.natAbs ≤ d) ∧ (put σ d p = x ∨ put σ d p = -x) := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => (x j).valMinAbs.natAbs) univ_nonempty
  let σ := Equiv.swap (0:Axis) j
  let d := (x j).valMinAbs.natAbs
  have hd : 0 < d := by
    by_contra! h
    apply hx
    funext i
    have hh : (x i).valMinAbs = 0 := Int.natAbs_eq_zero.mp
      (Nat.eq_zero_of_le_zero ((hj i (mem_univ _)).trans h))
    simpa only [Pi.zero_apply,ZMod.coe_valMinAbs,Int.cast_zero] using
      congrArg (Int.cast (R := ZMod m)) hh
  have ht : (d : ZMod m) = x j ∨ (d : ZMod m) = -x j := by
    rcases Int.natAbs_eq (x j).valMinAbs with hh|hh
    · left
      simpa only [d,ZMod.coe_valMinAbs,Int.cast_natCast] using
        congrArg (Int.cast (R := ZMod m)) hh.symm
    right
    have he := congrArg (Int.cast (R := ZMod m)) hh
    rw [ZMod.coe_valMinAbs,Int.cast_neg,Int.cast_natCast] at he
    rw [he,neg_neg]
  have h (y : Cell m) (he : (d : ZMod m) = y j) (hy : y = x ∨ y = -x) :
      (∀ a, (side σ y a).valMinAbs.natAbs ≤ d) ∧ put σ d (side σ y) = y := by
    have hb : ∀ i, (y i).valMinAbs.natAbs ≤ d := by
      intro i
      rcases hy with rfl|rfl
      · exact hj _ (mem_univ _)
      rw [Pi.neg_apply,ZMod.natAbs_valMinAbs_neg]
      exact hj _ (mem_univ _)
    refine ⟨fun a => ?_,?_⟩
    · fin_cases a <;> exact hb _
    rw [show (d:ZMod m) = axis σ y by simpa [axis,σ] using he]
    exact put_side _ _
  rcases ht with ht|ht
  · have hh := h x ht (Or.inl rfl)
    exact ⟨σ,d,_,hd,ZMod.natAbs_valMinAbs_le _,hh.1,Or.inl hh.2⟩
  have hh := h (-x) ht (Or.inr rfl)
  exact ⟨σ,d,_,hd,ZMod.natAbs_valMinAbs_le _,hh.1,Or.inr hh.2⟩

end Road

end

end BH

end

/-!
## Once-winding paths, reflection and exact direction frequencies
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable [NeZero m]

def stage (a t : ZMod m) := turnsAt m (t+a)
def phase (a t : ZMod m) := mirror m (t+a)/4

def seats (a : ZMod m) (i : ℕ) := univ.filter fun t => stage a t/4 = i

def countStep (a t : ZMod m) := if stage a t % 4 = 3 then 3 else 1

theorem stage_step (a t : ZMod m) :
    (stage a t ≤ mirror m (t+a) ∧ mirror m (t+a) ≤ stage a t + 1) ∧
    (stage a t ≤ mirror m (t+1+a) ∧ mirror m (t+1+a) ≤ stage a t + 1) := by
  rw [add_right_comm t 1]
  exact turn_step (le_refl m) _

theorem phase_step (a t : ZMod m) :
    (stage a t/4 ≤ phase a t ∧ phase a t ≤ stage a t/4 + 1) ∧
    (stage a t/4 ≤ phase a (t+1) ∧ phase a (t+1) ≤ stage a t/4 + 1) := by
  unfold phase
  have := stage_step a t
  omega

theorem phase_flat {a t : ZMod m} (h : stage a t % 4 ≠ 3) :
    phase a t = phase a (t+1) := by
  unfold phase
  have := stage_step a t
  omega

theorem stage_count (a : ZMod m) (i : ℕ) :
    (univ.filter fun t => stage a t = i).card ≤ 2 := by
  apply le_trans _ (turn_level (le_refl m) (i := i))
  exact card_le_card_of_injOn (fun t => t+a)
    (fun t ht => mem_filter.mpr ⟨mem_univ _,ZMod.val_lt _,(mem_filter.mp ht).2⟩)
    (Equiv.addRight a).injective.injOn

theorem seats_count (a : ZMod m) (i : ℕ) : (seats a i).card ≤ 8 := by
  let f (j : ℕ) := univ.filter fun t => stage a t = j
  have h : seats a i ⊆ (Finset.Ico (4*i) (4*i+4)).biUnion f := by
    intro t ht
    have hv := (mem_filter.mp ht).2
    exact mem_biUnion.mpr ⟨stage a t,mem_Ico.mpr (by omega),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  apply (card_le_card h).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum fun j _ => stage_count a j).trans
  rw [sum_const,smul_eq_mul,Nat.card_Ico]
  omega

theorem steps_count (a : ZMod m) (i : ℕ) :
    ∑ t ∈ seats a i, countStep a t ≤ 12 := by
  have he : (seats a i).filter (fun t => stage a t % 4 = 3) ⊆
      univ.filter (fun t => stage a t = 4*i+3) := by
    intro t ht
    obtain ⟨ht,hv⟩ := mem_filter.mp ht
    have hh := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hh := (card_le_card he).trans (stage_count a _)
  have h (t : ZMod m) : countStep a t = 1 + if stage a t % 4 = 3 then 2 else 0 := by
    unfold countStep; split <;> rfl
  simp only [h,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
  have := seats_count a i
  omega

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable [NeZero m]

def circuit (a : ZMod m) (Y : Sway.Draw m) (z : Floor m) :=
  wave 0 (phase a) Y z

theorem circuit_speed (a : ZMod m) (Y : Sway.Draw m) (z : Floor m) :
    Speed (circuit a Y z) 1 1 := by
  intro t
  have hh (x : ZMod m) : phase a x ≤ m :=
    (Nat.div_le_self _ _).trans ((min_le_right _ _).trans (Nat.sub_le _ _))
  have hs := phase_step a t
  have he (d : Fin 2) : Near 1 (circuit a Y z t d) (circuit a Y z (t+1) d) := by
    simp only [circuit,wave,Pi.zero_apply,zero_add,Pi.add_apply]
    exact (near_add _).mpr (drift_step Y d (hh _) (hh _) (by omega) (by omega))
  exact ⟨he _,he _⟩

theorem stationary (σ : Equiv.Perm Axis) (t : ZMod m) (x : Floor m) :
    (Road.slice σ t x x).card ≤ 1 := by
  simpa using slice_size σ t x x

theorem circuit_count (σ : Equiv.Perm Axis) (a : ZMod m) (Y : Sway.Draw m)
    (z : Floor m) (t : ZMod m) : (piece σ (circuit a Y z) t).card ≤ countStep a t := by
  unfold countStep
  split
  · exact (circuit_speed a Y z).piece_size σ t
  next ht =>
    have hh : circuit a Y z t = circuit a Y z (t+1) := by
      unfold circuit wave;rw [phase_flat ht];rfl
    rw [piece,hh]
    exact stationary _ _ _

def around (σ : Equiv.Perm Axis) (a : ZMod m) :
    Tour m m true σ univ where
  d := m
  J := seats a
  R := circuit a
  k := countStep a
  small := le_rfl
  valid _ hi := hi.le
  cover t _ := ⟨_,mem_range.mpr ((Nat.div_le_self (stage a t) 4).trans_lt
    (lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt _))),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  select _ _ := subset_univ _
  size _ _ := seats_count _ _
  total _ _ := steps_count _ _
  speed := circuit_speed _
  count Y z t _ := circuit_count _ _ _ _ _
  shift := wave_shift 0 (phase a)
  localStep i _ t ht := by
    rw [← (mem_filter.mp ht).2]
    exact wave_local _ _ (phase_step a t).1 (phase_step a t).2

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

def spin (s : Bool) : ℝ := if s then 1 else -1

def ballot (σ : Equiv.Perm Axis) (d : Axis) (x : Cell m) (s : Bool)
    (u v : Floor m) :=
  linkAt x (σ d) ∈ swing σ (axis σ x) u v d ∧ swingDir u v d = spin s

def visits (σ : Equiv.Perm Axis) (d : Axis) (x : Cell m) (s : Bool)
    (R : Track m) := ballot σ d x s (R (axis σ x)) (R (axis σ x+1))

theorem travels [NeZero m] {R : Track m} {d : Axis} {s : Bool} {x : Cell m}
    (h : visits σ d x s R) : linkAt x (σ d) ∈ stretch σ univ R :=
  contained σ R (mem_univ _) (in_slice h.1)

theorem moved_point (σ : Equiv.Perm Axis) {x y : Cell m} (h : axis σ y = axis σ x) :
    y + put σ 0 (side σ x - side σ y) = x := by
  apply ext_cell σ
  · simpa only [axis,Pi.add_apply,put_0,add_zero] using h
  · simp
  simp

theorem slice_count [NeZero m] (σ : Equiv.Perm Axis) (d : Axis) (x : Cell m) (u v : Floor m) :
    (∑ z : Floor m, if linkAt x (σ d) ∈ swing σ (axis σ x) (u+z) (v+z) d then (1:ℝ) else 0) =
      (swing σ (axis σ x) u v d).card := by
  have eq (z : Floor m) :
      swing σ (axis σ x) (u+z) (v+z) d =
        (swing σ (axis σ x) u v d).image (move (put σ 0 z)) := by
    simpa only [add_zero (axis σ x)] using swing_add σ (axis σ x) 0 u v z d
  simp only [eq,sum_boole]
  let S := swing σ (axis σ x) u v d
  let f (p : Post m) := side σ x - side σ p.1
  have h (p : Post m) (hp : p ∈ S) :
      move (put σ 0 (f p)) p = linkAt x (σ d) := by
    obtain ⟨ha,hb⟩ := ends_at hp
    exact Prod.ext (moved_point σ ha) hb
  have h₁ : Function.Injective (fun z : Floor m => put σ 0 z) :=
    Function.LeftInverse.injective (g := side σ) fun z => side_put _ _ _
  have h₂ : Set.InjOn f S := by
    intro p hp q hq he
    have hh := h p hp
    rw [he] at hh
    exact move_one _ (hh.trans (h q hq).symm)
  have he : (univ.filter fun z : Floor m =>
      linkAt x (σ d) ∈ S.image (move (put σ 0 z))) = S.image f := by
    ext z
    simp only [mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨p,hp,he⟩
      exact ⟨p,hp,h₁ (move_inj p ((h p hp).trans he.symm))⟩
    rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,h p hp⟩
  rw [he,card_image_of_injOn h₂]

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable [NeZero m]

theorem swing_exact (σ : Equiv.Perm Axis) (d : Axis) (t : ZMod m) (u v : Floor m) :
    (swing σ t u v d).card = costs u v d := by
  fin_cases d
  · exact card_singleton _
  · have h : Function.Injective (fun a => linkAt (offset σ t a (u 1)) (σ 1)) := by
      intro a b he
      simpa [offset] using congrFun (linkAt_inj _ he) (σ 1)
    exact (card_image_of_injOn h.injOn).trans (arc_size (u 0) (v 0))
  have h : Function.Injective (fun a => linkAt (offset σ t (v 0) a) (σ 2)) := by
    intro a b he
    simpa [offset] using congrFun (linkAt_inj _ he) (σ 2)
  exact (card_image_of_injOn h.injOn).trans (arc_size (u 1) (v 1))

def passes (u v : Floor m) (d : Axis) (s : Bool) : ℝ :=
  if swingDir u v d = spin s then costs u v d else 0

theorem ballot_sum (σ : Equiv.Perm Axis) (d : Axis) (x : Cell m) (s : Bool)
    (u v : Floor m) :
    (∑ z, if ballot σ d x s (u+z) (v+z) then (1:ℝ) else 0) = passes u v d s := by
  unfold ballot passes
  simp only [dir_add]
  split
  next h =>
    simp only [h,and_true,slice_count,swing_exact]
  next h => simp [h]

theorem mirror_neg (t : ZMod m) : mirror m (-t) = mirror m t := by
  by_cases h : t = 0
  · rw [h,neg_zero]
  have : NeZero t := ⟨h⟩
  rw [mirror,mirror,ZMod.val_neg_of_ne_zero]
  have := t.val_lt
  omega

theorem opposite {x y : ZMod m} (hm : 3 ≤ m) (h : Near 1 x y) :
    (x-y).valMinAbs = -(y-x).valMinAbs := by
  rw [← neg_sub y x]
  apply ZMod.valMinAbs_neg_of_ne_half
  have he := near_iff.mp h
  rw [ZMod.valMinAbs_def_pos] at he
  split at he <;> omega

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

theorem opposite_pass (s : Bool) (a : ℤ) :
    (if (if 0 ≤ a then (1:ℝ) else -1) = spin s then (a.natAbs:ℝ) else 0) =
    (if (if 0 ≤ -a then (1:ℝ) else -1) = spin (!s) then ((-a).natAbs:ℝ) else 0) := by
  rcases lt_trichotomy a 0 with e|e|e
  · cases s <;> norm_num [spin,e.le,not_le.mpr e]
  · subst a; simp
  cases s <;> norm_num [spin,e.le,not_le.mpr e]

theorem passes_side [NeZero m] {u v : Floor m} (hm : 3 ≤ m)
    (h : Near 1 (u 0) (v 0) ∧ Near 1 (u 1) (v 1)) (s : Bool) {d : Axis} (hd : d ≠ 0) :
    passes u v d s = passes v u d (!s) := by
  fin_cases d
  · contradiction
  · simp only [passes,swingDir,costs,slope,opposite hm h.1]
    exact opposite_pass s _
  simp only [passes,swingDir,costs,slope,opposite hm h.2]
  exact opposite_pass s _

theorem passes_full (u v : Floor m) (s : Bool) (d : Axis) :
    passes u v d s + passes u v d (!s) = costs u v d := by
  have he : swingDir u v d = 1 ∨ swingDir u v d = -1 := by
    fin_cases d <;> simp [swingDir,slope] <;> omega
  rcases he with h|h <;> cases s <;> norm_num [passes,spin,h]

theorem passes_zero (u v : Floor m) : passes u v 0 true = 1 ∧ passes u v 0 false = 0 := by
  norm_num [passes,costs,swingDir,spin]

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

abbrev Rider (m : ℕ) := ZMod m × Sway.Draw m × Floor m

def ride (r : Rider m) := circuit r.1 r.2.1 r.2.2

def amountAt (d : Axis) (s : Bool) (t a : ZMod m) (Y : Sway.Draw m) :=
  passes (circuit a Y 0 t) (circuit a Y 0 (t+1)) d s

variable [NeZero m]

def intensityAt (m : ℕ) [NeZero m] (d : Axis) (s : Bool) :=
  uniform (fun a : ZMod m => uniform (fun Y => amountAt d s 0 a Y))

theorem rider_total (σ : Equiv.Perm Axis) (d : Axis) (x : Cell m) (s : Bool) :
    (Fintype.card (Floor m) : ℝ) *
      uniform (fun r : Rider m => if visits σ d x s (ride r) then (1:ℝ) else 0) =
    intensityAt m d s := by
  let t := axis σ x
  have he (a : ZMod m) (Y : Sway.Draw m) :
      (Fintype.card (Floor m):ℝ) * uniform (fun z => if visits σ d x s (circuit a Y z)
        then (1:ℝ) else 0) = amountAt d s 0 (a+t) Y := by
    rw [uniform_def,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    have hh (v : ZMod m) (z : Floor m) : circuit a Y z v = circuit a Y 0 v + z :=
      wave_shift _ _ _ _ _
    unfold visits
    conv_lhs =>
      arg 2; ext z
      rw [hh,hh (axis σ x+1) z]
    rw [ballot_sum]
    simp only [amountAt,circuit,wave,phase,Pi.zero_apply,add_zero,zero_add,t,
      add_comm,add_left_comm]
  rw [uniform_product,← uniform_scale]
  apply Eq.trans _ (uniform_perm (fun a => uniform (fun Y => amountAt d s 0 a Y)) (Equiv.addRight t))
  congr 1
  ext a
  rw [uniform_product,← uniform_scale]
  exact congrArg (fun f : Sway.Draw m → ℝ => uniform f) (funext (he a))

theorem intensity_nn (m : ℕ) [NeZero m] (d : Axis) (s : Bool) : 0 ≤ intensityAt m d s :=
  uniform_nonneg fun _ => uniform_nonneg fun _ => ite_nonneg (Nat.cast_nonneg _) le_rfl

theorem intensity_long (m : ℕ) [NeZero m] :
    intensityAt m 0 true = 1 ∧ intensityAt m 0 false = 0 := by
  simp [intensityAt,amountAt,(passes_zero _ _).1,(passes_zero _ _).2,uniform_const]

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable [NeZero m]

theorem reflect_amount (hm : 3 ≤ m) {d : Axis} (hd : d ≠ 0)
    (s : Bool) (a : ZMod m) (Y : Sway.Draw m) :
    amountAt d s 0 a Y = amountAt d (!s) 0 (-1-a) Y := by
  apply (passes_side hm (circuit_speed a Y 0 0) s hd).trans
  have h₁ : phase (-1-a) 0 = phase a 1 := by
    rw [phase,phase,zero_add,show -1-a = -(1+a) by abel,mirror_neg]
  have h₂ : phase (-1-a) 1 = phase a 0 := by
    rw [phase,phase,show 1+(-1-a) = -a by abel,mirror_neg,zero_add]
  simp only [amountAt,circuit,wave,Pi.zero_apply,zero_add,h₁,h₂]

theorem intensity_side (hm : 3 ≤ m) {d : Axis} (hd : d ≠ 0) (s : Bool) :
    intensityAt m d s = intensityAt m d (!s) := by
  unfold intensityAt
  simp_rw [reflect_amount hm hd s]
  exact uniform_perm (fun a : ZMod m => uniform fun Y => amountAt d (!s) 0 a Y)
    (Equiv.subLeft (-1))

theorem cadence (a : ZMod m) : turnsAt m a < m/2 ∨ turnsAt m a = m/2 := by
  have := a.val_lt
  unfold turnsAt
  omega

theorem moving_slots (hm : 8 ∣ m) :
    (univ.filter (fun a : ZMod m => stage a 0 % 4 = 3)).card ≤ m/4 := by
  let U (i : ℕ) := univ.filter fun a : ZMod m => stage 0 a = 4*i+3
  have h : univ.filter (fun a : ZMod m => stage a 0 % 4 = 3) ⊆ (range (m/8)).biUnion U := by
    intro a ha
    have he := (mem_filter.mp ha).2
    have hg := cadence a
    simp only [stage,zero_add] at he
    apply mem_biUnion.mpr
    exact ⟨turnsAt m a /4,mem_range.mpr (by omega),mem_filter.mpr
      ⟨mem_univ _,by rw [stage,add_zero];omega⟩⟩
  apply (card_le_card h).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := range (m/8)) (fun i _ => stage_count (0:ZMod m) (4*i+3))).trans
  rw [sum_const,smul_eq_mul,card_range]
  omega

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable [NeZero m]

theorem lateral_max (hm : 3 ≤ m) (hh : 8 ∣ m) {d : Axis} (hd : d ≠ 0) (s : Bool) :
    intensityAt m d s ≤ 1/8 := by
  have h₁ (a : ZMod m) (Y : Sway.Draw m) :
      amountAt d s 0 a Y + amountAt d (!s) 0 a Y ≤
        if stage a 0 % 4 = 3 then (1:ℝ) else 0 := by
    rw [amountAt,amountAt,passes_full]
    split
    · have h := circuit_speed a Y 0 0
      rw [Nat.cast_le_one]
      fin_cases d
      · contradiction
      · exact near_iff.mp h.1
      exact near_iff.mp h.2
    next he =>
      have hx : circuit a Y 0 0 = circuit a Y 0 (0+1) := by
        unfold circuit wave
        rw [phase_flat he]
        rfl
      rw [hx]
      fin_cases d
      · contradiction
      · simp [costs]
      simp [costs]
  have h₂ : intensityAt m d s + intensityAt m d (!s) ≤ 1/4 := by
    unfold intensityAt
    rw [← map_add]
    apply le_trans _ (show uniform (fun a : ZMod m =>
        if stage a 0 % 4 = 3 then (1:ℝ) else 0) ≤ 1/4 by
      rw [uniform_def,sum_boole,ZMod.card,div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))]
      have h : (4:ℝ)*(univ.filter (fun a : ZMod m => stage a 0 % 4 = 3)).card ≤ m := by
        exact_mod_cast (Nat.mul_le_mul_left 4 (moving_slots hh)).trans (Nat.mul_div_le _ _)
      linarith only [h])
    apply uniform_mono
    intro a
    rw [Pi.add_apply,← map_add]
    exact (uniform_mono (h₁ a)).trans_eq (uniform_const _ _)
  linarith only [h₂,intensity_side hm hd s]

end Road

end

end BH

end

/-!
## Conditional pair costs, including passages caused by a detour
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

def lit (p : Prop) : ℝ := if p then 1 else 0

theorem lit_nn (p : Prop) : 0 ≤ lit p := ite_nonneg zero_le_one le_rfl

theorem lit_one (p : Prop) : lit p ≤ 1 := by unfold lit; split <;> simp

theorem lit_yes {p : Prop} (h : p) : lit p = 1 := ite_eq_left h

theorem lit_no {p : Prop} (h : ¬p) : lit p = 0 := ite_eq_right h

@[simp] theorem lit_and (p q : Prop) : lit (p ∧ q) = lit p * lit q := by
  by_cases hp : p <;> simp [lit,hp]

theorem lit_sum {ι : Type} (I : Finset ι) (p : ι → Prop) :
    ∑ i ∈ I, lit (p i) = (I.filter p).card := sum_boole _ _

theorem uniform_add {ι : Type} [Fintype ι] (f g : ι → ℝ) :
    uniform (fun i => f i + g i) = uniform f + uniform g := map_add uniform f g

theorem uniform_sub {ι : Type} [Fintype ι] (f g : ι → ℝ) :
    uniform (fun i => f i - g i) = uniform f - uniform g := map_sub uniform f g

theorem uniform_eq {ι : Type} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, f i = g i) :
    uniform f = uniform g := congrArg (fun u => uniform u) (funext h)

theorem uniform_iff {ι : Type} [Fintype ι] {p q : ι → Prop} (h : ∀ i, p i ↔ q i) :
    uniform (fun i => lit (p i)) = uniform (fun i => lit (q i)) :=
  uniform_eq fun i => congrArg lit (propext (h i))

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable [NeZero m] {T : Track m}

def capacity (full : Bool) : ℝ := if full then 277/100 else 10103/10000

theorem capacity_nn (full : Bool) : 0 ≤ capacity full := by cases full <;> norm_num [capacity]

def light (t : ZMod m) (P : Floor m → Floor m → Prop) (r : Rider m) :=
  lit (P (ride r t) (ride r (t+1)))

theorem rider_cost (h : Speed T 1 1) (H : ℕ) (full : Bool) (t : ZMod m)
    (P : Floor m → Floor m → Prop) :
    uniform (fun r : Rider m => light t P r * budget H σ univ (ride r) T full) ≤
      capacity full * uniform (light t P) := by
  rw [uniform_product,uniform_product (light _ _),← uniform_scale]
  apply uniform_mono
  intro a
  rw [uniform_product,uniform_product (fun p => light t P (a,p))]
  apply le_trans ((around σ a).localized h H full (mem_univ t)
    (fun x y => lit (P x y)) (fun _ _ => lit_nn _))
  exact mul_le_mul_of_nonneg_right (Tour.loop_factor full)
    (uniform_nonneg fun _ => uniform_nonneg fun _ => lit_nn _)

def loops (f : Rider m → Rider m → ℝ) :=
  (Fintype.card (Floor m):ℝ)^2 * uniform (fun r => uniform (f r))

theorem loops_mono {f g : Rider m → Rider m → ℝ} (h : ∀ r s, f r s ≤ g r s) :
    loops f ≤ loops g := mul_le_mul_of_nonneg_left
      (uniform_mono (fun r => uniform_mono (h r))) (by positivity)

theorem loops_cost (σ : Equiv.Perm Axis) (H : ℕ) (full : Bool) (t : ZMod m)
    (P : Floor m → Floor m → Prop) :
    loops (fun r s : Rider m => light t P r * light t P s *
      budget H σ univ (ride r) (ride s) full) ≤
    capacity full * ((Fintype.card (Floor m):ℝ) * uniform (light t P))^2 := by
  rw [loops,uniform_exchange]
  have h (s : Rider m) :
      uniform (fun r => light t P r * light t P s *
        budget H σ univ (ride r) (ride s) full) ≤
      light t P s * (capacity full * uniform (light t P)) := by
    simp only [mul_comm _ (light t P s),mul_assoc,uniform_scale]
    exact mul_le_mul_of_nonneg_left
      (rider_cost (circuit_speed s.1 s.2.1 s.2.2) H full t P) (lit_nn _)
  apply (mul_le_mul_of_nonneg_left (uniform_mono h) (by positivity :
    (0:ℝ) ≤ (Fintype.card (Floor m):ℝ)^2)).trans
  rw [uniform_mul]
  exact le_of_eq (by ring)

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

def band (σ : Equiv.Perm Axis) (k : Post m) (u : ℕ) (x _ : Floor m) :=
  Near (2000*u) (x 0) (side σ k.1 0) ∧ Near 2 (x 1) (side σ k.1 1)

variable [NeZero m]

theorem visit_cost (σ : Equiv.Perm Axis) (H : ℕ) (full : Bool) (d : Axis) (x : Cell m)
    (s : Bool) :
    loops (fun r q : Rider m =>
      lit (visits σ d x s (ride r)) * lit (visits σ d x s (ride q)) *
      budget H σ univ (ride r) (ride q) full) ≤
    capacity full * intensityAt m d s ^ 2 := by
  apply (loops_cost σ H full (axis σ x) (ballot σ d x s)).trans_eq
  exact congrArg (fun c => capacity full * c^2) (rider_total σ d x s)

theorem band_cost (σ : Equiv.Perm Axis) (k : Post m) (u : ℕ) :
    (Fintype.card (Floor m):ℝ) * uniform (light (axis σ k.1) (band σ k u)) ≤
      (2*(2000*(u:ℝ))+1)*(2*2+1) := by
  let t := axis σ k.1
  rw [uniform_product,← uniform_scale]
  apply le_trans _ (uniform_const (ZMod m) _).le
  apply uniform_mono
  intro a
  rw [uniform_product,← uniform_scale]
  apply le_trans _ (uniform_const (Sway.Draw m) _).le
  apply uniform_mono
  intro Y
  rw [uniform_def,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  unfold light
  rw [lit_sum]
  norm_cast
  apply area_le _ (x := circuit a Y 0 t) (y := side σ k.1)
  intro z hz
  have he := (mem_filter.mp hz).2
  change band _ _ _ (ride (a,Y,z) t) _ at he
  unfold ride at he
  dsimp only at he
  have hi : circuit a Y z t = circuit a Y 0 t + z := wave_shift _ _ _ _ _
  rw [hi] at he
  exact he

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

def slip (σ : Equiv.Perm Axis) (k : Post m) (H : ℕ) (R T : Track m) :=
  ∑ u ∈ layers H, (4*u+1)*(muffle u/4) *
    lit (band σ k u (R (axis σ k.1)) 0) * lit (band σ k u (T (axis σ k.1)) 0)

variable [NeZero m]

theorem slip_total (σ : Equiv.Perm Axis) (k : Post m) (H : ℕ) :
    loops (fun r s : Rider m => slip σ k H (ride r) (ride s) *
      budget H σ univ (ride r) (ride s) true) ≤ 1/10^15 := by
  let t := axis σ k.1
  let f (u : ℕ) := light t (band σ k u)
  let G (u : ℕ) (r s : Rider m) := f u r * f u s * budget H σ univ (ride r) (ride s) true
  let a (u : ℕ) := (4*(u:ℝ)+1)*(muffle u/4)
  have he : loops (fun r s : Rider m => slip σ k H (ride r) (ride s) *
      budget H σ univ (ride r) (ride s) true) =
      ∑ u ∈ layers H, a u * loops (G u) := by
    simp only [loops,slip,sum_mul,mul_assoc,uniform_sum,uniform_scale,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [G,f,t,light,a,band,mul_assoc,uniform_scale]
    ring
  rw [he]
  apply le_trans _ (show (2:ℝ)*10^9/10^25/7 ≤ 1/10^15 by norm_num)
  apply layers_est _ _ (by positivity)
  intro u hu
  have hn : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hg : loops (G u) ≤ 277/100 * (20005*(u:ℝ))^2 := by
    apply (loops_cost σ H true t (band σ k u)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num [capacity])
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (uniform_nonneg fun r => lit_nn _))
      ((band_cost σ k u).trans (by linarith only [hn])) _
  apply (mul_le_mul_of_nonneg_left hg (show 0 ≤ a u from
    mul_nonneg (by positivity) (div_nonneg (muffle_nn _) (by norm_num)))).trans
  unfold a
  linarith only [mul_le_mul_of_nonneg_right hn (mul_nonneg (muffle_nn u)
    (sq_nonneg (u:ℝ))),mul_nonneg (muffle_nn u) (sq_nonneg (u:ℝ))]

end Road

end

end BH

end

/-!
## Joint translations of paths and the deterministic cost bound
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

def slide (σ : Equiv.Perm Axis) (x : Cell m) (R : Track m) : Track m :=
  fun t => R (t-axis σ x) + side σ x

def slideSet (σ : Equiv.Perm Axis) (x : Cell m) (I : Finset (ZMod m)) :=
  I.image (fun t => t+axis σ x)

theorem slide_eval (σ : Equiv.Perm Axis) (x : Cell m) (R : Track m) (t : ZMod m) :
    slide σ x R (t+axis σ x) = R t + side σ x := by
  rw [slide,add_sub_cancel_right]

theorem slide_pair (σ : Equiv.Perm Axis) (x : Cell m) (R : Track m) (t : ZMod m) :
    slide σ x R (t+axis σ x+1) = R (t+1) + side σ x := by
  rw [add_right_comm,slide_eval]

theorem slide_speed (σ : Equiv.Perm Axis) (x : Cell m) {R : Track m}
    {a b : ℕ} (h : Speed R a b) : Speed (slide σ x R) a b := by
  intro t
  have e : t+1-axis σ x = (t-axis σ x)+1 := by abel
  simp only [slide,e,Pi.add_apply,near_add]
  exact h _

theorem slide_image (σ : Equiv.Perm Axis) (x : Cell m) (I : Finset (ZMod m)) (R : Track m) :
    stretch σ (slideSet σ x I) (slide σ x R) = (stretch σ I R).image (move x) := by
  rw [stretch,slideSet,stretch,biUnion_image,image_biUnion]
  apply biUnion_congr rfl
  intro t _
  simp only [piece,slide_eval,slide_pair,slice_add,put_side]

theorem slide_span (σ : Equiv.Perm Axis) (x : Cell m) (d : ℕ) :
    slideSet σ x (spanAt 0 d) = spanAt (axis σ x) d := by
  simp only [slideSet,spanAt,image_image,Function.comp_def,zero_add,add_comm _ (axis σ x)]

theorem slide_all [NeZero m] (σ : Equiv.Perm Axis) (x : Cell m) :
    slideSet σ x univ = univ := by
  ext t
  simp only [slideSet,mem_univ,iff_true]
  exact mem_image.mpr ⟨t-axis σ x,mem_univ _,sub_add_cancel _ _⟩

end Road

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

theorem shift_visits (σ : Equiv.Perm Axis) (x v : Cell m)
    (d : Axis) (s : Bool) (R : Track m) :
    visits σ d (v+x) s (slide σ x R) ↔ visits σ d v s R := by
  have he : axis σ (v+x) = axis σ v + axis σ x := rfl
  simp only [visits,ballot,he,slide_eval,slide_pair,dir_add,swing_add,put_side]
  exact and_congr ((move_one x).mem_finset_image (a := linkAt v (σ d))) Iff.rfl

variable [NeZero m]

def shifted (σ : Equiv.Perm Axis) (x : Cell m) : Equiv.Perm (Rider m) :=
  Equiv.prodCongr (Equiv.subRight (axis σ x))
    (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (side σ x)))

omit [NeZero m] in
theorem ride_shifted (σ : Equiv.Perm Axis) (x : Cell m) (r : Rider m) :
    ride (shifted σ x r) = slide σ x (ride r) := by
  funext t
  have hh : t+(r.1-axis σ x) = t-axis σ x+r.1 := by abel
  change circuit (r.1-axis σ x) r.2.1 (r.2.2+side σ x) t = _
  simp only [ride,circuit,slide,wave,Pi.zero_apply,zero_add,phase,hh,add_assoc]

theorem loops_perm (f : Rider m → Rider m → ℝ) (e : Equiv.Perm (Rider m)) :
    loops (fun r s => f (e r) (e s)) = loops f := by
  unfold loops
  simp_rw [uniform_perm]
  exact congrArg (_ * ·) (uniform_perm (fun r => uniform (f r)) e)

end Road

end

section

open Road Sway Roof

namespace Race

variable {m : ℕ} (X : Race m)

def tandem (σ : Equiv.Perm Axis) (I : Finset (ZMod m)) {R T : Track m}
    (h : Speed R 2 2) (g : Speed T 2 2) : Race m where
  σ := σ
  I := I
  R s := if s then T else R
  slow := by intro s;cases s;exact h;exact g

def roll (x : Cell m) : Race m where
  σ := X.σ
  I := slideSet X.σ x X.I
  R s := Road.slide X.σ x (X.R s)
  slow s := slide_speed _ _ (X.slow s)

theorem roll_raw (x : Cell m) (s : Bool) :
    (X.roll x).raw s = (X.raw s).image (move x) :=
  slide_image _ _ _ _

theorem roll_close (x : Cell m) (t : ZMod m) (u : ℕ) :
    (X.roll x).close (t+axis X.σ x) u ↔ X.close t u := by
  simp only [close,roll,slide_eval,Pi.add_apply,near_add]

theorem roll_tie (x : Cell m) (k : Post m) (u : ℕ) :
    City.tie (X.roll x) (move x k) u ↔ City.tie X k u := by
  have he : axis X.σ (k.1+x) = axis X.σ k.1 + axis X.σ x := rfl
  simp only [City.tie,move,roll,he,slide_eval,side_add,Pi.add_apply,near_add]

theorem roll_tieFee (x : Cell m) (k : Post m) (H : ℕ) :
    City.tieFee (X.roll x) (move x k) H = slip X.σ k H (X.R false) (X.R true) := by
  apply sum_congr rfl
  intro u _
  rw [propext (X.roll_tie x k u),City.tie,Bool.forall_bool]
  unfold lit band
  split_ifs <;> simp_all only [and_self,mul_zero,mul_one] <;> tauto

end Race

end

section

open Road Sway Roof

namespace Race

variable {m : ℕ} (X : Race m)

def expense (H : ℕ) (full : Bool) := budget H X.σ X.I (X.R false) (X.R true) full

theorem expense_nn (H : ℕ) (full : Bool) : 0 ≤ X.expense H full :=
  budget_nn _ _ _ _ _ _

def meet (full : Bool) := Road.contact full (X.raw false) (X.raw true)

theorem roll_meet (x : Cell m) (full : Bool) : (X.roll x).meet full = X.meet full := by
  simp only [meet,roll_raw,Road.contact,hit,brush,hits,crowdAt,
    sum_image (move_one _).injOn,(move_one _).mem_finset_image,prox_move]

theorem expense_eq (H : ℕ) (full : Bool) :
    X.expense H full = Real.exp (X.meet full + Tour.flareRate*(1/10^36 +
      ∑ t ∈ X.I, City.traceFee X H t)) := by
  have h (t : ZMod m) : glance H (X.R false t) (X.R true t) = City.traceFee X H t := by
    apply sum_congr rfl
    intro u _
    unfold close
    split <;> rfl
  simp only [expense,budget,h,meet,raw]

theorem roll_expense (x : Cell m) (H : ℕ) (full : Bool) :
    (X.roll x).expense H full = X.expense H full := by
  have hh : ∑ t ∈ (X.roll x).I, City.traceFee (X.roll x) H t =
      ∑ t ∈ X.I, City.traceFee X H t := by
    change ∑ t ∈ slideSet X.σ x X.I, _ = _
    rw [slideSet,sum_image (show Function.Injective (fun t => t+axis X.σ x) from
      (Equiv.addRight _).injective).injOn]
    simp only [City.traceFee,roll_close]
  rw [expense_eq,expense_eq,hh,roll_meet]

end Race

end

end BH

end
