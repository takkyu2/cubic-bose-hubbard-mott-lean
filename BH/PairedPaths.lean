module

public import BH.ReplacementCosts
public import BH.TaggedGas

/-!
# Paired paths, inverse counts and the distribution of marked labels
-/

@[expose] public section
noncomputable section

/-!
## Free reference laws conditional on the discrete marks and bridge ends
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

namespace Law

variable {Ω : Type} [Fintype Ω]

def flat (I : Finset Ω) (hi : I.Nonempty) : Law Ω where
  pm a := if a ∈ I then (I.card : ℝ)⁻¹ else 0
  nn _ := ite_nonneg (by positivity) le_rfl
  mass := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hi.card_pos.ne')]

theorem flat_avg {I : Finset Ω} (hi : I.Nonempty) (f : Ω → ℝ) :
    (flat I hi).avg f = (∑ x ∈ I, f x) / I.card := by
  simp only [flat,avg,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,
    div_eq_mul_inv]

theorem flat_active {I : Finset Ω} (hi : I.Nonempty) {x : Ω} :
    0 < (flat I hi).pm x ↔ x ∈ I := by
  have ht : 0 < (I.card:ℝ) := by exact_mod_cast hi.card_pos
  by_cases h : x ∈ I <;> simp [flat,h,ht]

theorem flat_parent {I J : Finset Ω} (hi : I.Nonempty) (hj : J.Nonempty) (hs : J ⊆ I)
    (f : Ω → ℝ) :
    (flat I hi).avg (fun x => (if x ∈ J then (I.card:ℝ)/J.card else 0)*f x) =
      (flat J hj).avg f := by
  have ht : 0 < (I.card:ℝ) := by exact_mod_cast hi.card_pos
  simp only [flat_avg,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,
    ← mul_sum]
  field_simp

end Law

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

abbrev Seat := {p : ι × Slot L // (D.target p.1).eligible p.2.1 p.2.2}
abbrev Coupon (n : ℕ) := (Film L n × Film L n) ⊕ D.Seat
abbrev ListAt (n N : ℕ) := Family (D.Coupon n) N

def tag : D.Coupon n → Option ι
  | .inl _ => none
  | .inr p => some p.1.1

def entry : D.Coupon n → Slot L
  | .inl a => (F.inner.seg.src a.1,F.inner.seg.src a.2)
  | .inr p => p.1.2

def stub (a : Report L n ι) : D.Coupon n :=
  match a.2 with
  | none => .inl a.1
  | some k =>
    if hv : (D.target k).eligible (F.readout a).1 (F.readout a).2 then
      .inr ⟨(k,F.readout a),hv⟩
    else .inl a.1

def stubs (A : Family (Report L n ι) N) : D.ListAt n N := D.stub F ∘ A

def stubMass : D.Coupon n → ℝ
  | .inl a => (D.core F).w (a,none)
  | .inr p => ((D.target p.1.1).area.card:ℝ) * (D.target p.1.1).seed p.1.2.1 p.1.2.2

theorem stubMass_nn (c : D.Coupon n) : 0 ≤ D.stubMass F c := by
  cases c with
  | inl a => exact (D.core F).nonneg _
  | inr p => exact mul_nonneg (Nat.cast_nonneg _) ((D.target _).seed_nn _ _)

theorem entry_stub (a : Report L n ι) : D.entry F (D.stub F a) = F.readout a := by
  rcases a with ⟨w,_|k⟩
  · rfl
  simp only [stub]
  split <;> rfl

theorem nonempty (k : ι) (hp : 0 < h) : (D.target k).area.Nonempty :=
  card_pos.mp (by exact_mod_cast (D.target k).area_pos hp)

def areaLaw (k : ι) (hp : 0 < h) := Law.flat _ (D.nonempty k hp)

def place : D.Coupon n → Law (Site L)
  | .inl a => Law.unit (F.inner.seg.dst a.1)
  | .inr p => D.areaLaw p.1.1 F.pos

def clamp (k : ι) (hp : 0 < h) (y : Site L) : Site L :=
  if y ∈ (D.target k).area then y else (D.nonempty k hp).choose

theorem clamp_mem (k : ι) (hp : 0 < h) (y : Site L) :
    D.clamp k hp y ∈ (D.target k).area := by
  unfold clamp
  split
  · assumption
  exact (D.nonempty k hp).choose_spec

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def air (p : D.Seat) (y : Site L) : Law (Report L n ι) where
  pm a := if some p.1.1 = a.2 then
    F.inner.fly p.1.2.1 (D.clamp p.1.1 F.pos y) a.1.1 *
    F.inner.fly p.1.2.2 (D.clamp p.1.1 F.pos y) a.1.2 else 0
  nn _ := ite_nonneg (mul_nonneg (F.inner.fly_nn _ _ _) (F.inner.fly_nn _ _ _)) le_rfl
  mass := by
    have hy := (D.target p.1.1).inside _ (D.clamp_mem p.1.1 F.pos y)
    have hu := F.inner.fly_total (F.inner_fit p.2.1 hy).1
    have hv := F.inner.fly_total (F.inner_fit p.2.2 hy).1
    simp only [Fintype.sum_prod_type,sum_ite_eq,mem_univ,ite_true,← mul_sum,hv,mul_one,hu]

def flight : D.Coupon n → Site L → Law (Report L n ι)
  | .inl a => fun _ => Law.unit (a,none)
  | .inr p => D.air F p

theorem air_active {p : D.Seat} {y : Site L} {a : Report L n ι}
    (hp : 0 < (D.air F p y).pm a) :
    a.2 = some p.1.1 ∧
    0 < F.inner.fly p.1.2.1 (D.clamp p.1.1 F.pos y) a.1.1 ∧
    0 < F.inner.fly p.1.2.2 (D.clamp p.1.1 F.pos y) a.1.2 := by
  simp only [air] at hp
  split at hp
  · exact ⟨(by assumption : some p.1.1 = a.2).symm,
      pos_of_mul_pos_left hp (F.inner.fly_nn _ _ _),
      pos_of_mul_pos_right hp (F.inner.fly_nn _ _ _)⟩
  exact (lt_irrefl _ hp).elim

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

theorem flight_stub {c : D.Coupon n} {y : Site L} {a : Report L n ι}
    (hp : 0 < (D.flight F c y).pm a) :
    D.stub F a = c ∧ D.tag c = a.2 := by
  cases c with
  | inl w =>
    simp only [flight,Law.unit] at hp
    split at hp
    · subst a; exact ⟨rfl,rfl⟩
    exact (lt_irrefl _ hp).elim
  | inr p =>
    obtain ⟨ha,hu,hv⟩ := D.air_active F hp
    have he : F.readout a = p.1.2 :=
      Prod.ext (F.inner.fly_stays hu).1 (F.inner.fly_stays hv).1
    refine ⟨?_,ha.symm⟩
    simp [stub,ha,he,p.2]

theorem flight_read {c : D.Coupon n} {y : Site L} {a : Report L n ι}
    (hy : 0 < (D.place F c).pm y) (hp : 0 < (D.flight F c y).pm a) : F.spot a = y := by
  cases c with
  | inl w =>
    simp only [place,flight,Law.unit] at hy hp
    split at hy <;> split at hp <;> try first | exact (lt_irrefl _ hp).elim | exact (lt_irrefl _ hy).elim
    subst a; exact by assumption
  | inr p =>
    have hm := Law.flat_active (D.nonempty p.1.1 F.pos) |>.mp hy
    exact (F.inner.fly_stays (D.air_active F hp).2.1).2.1.trans (ite_eq_left hm)

def exhibit (K : D.ListAt n N) : Port (Fin N) (Report L n ι) (Site L) where
  law i := D.place F (K i)
  fly i := D.flight F (K i)
  read _ := F.spot
  recovery _ _ hy _ hp := D.flight_read F hy hp

def sourceLaw (c : D.Coupon n) := (D.place F c).mix (D.flight F c)

theorem source_active {c : D.Coupon n} {a : Report L n ι}
    (hp : 0 < (D.sourceLaw F c).pm a) :
    D.stub F a = c ∧ D.tag c = a.2 := by
  by_contra nh
  have ht (y : Site L) : (D.flight F c y).pm a ≤ 0 :=
    le_of_not_gt fun h₀ => nh (D.flight_stub F h₀)
  exact (not_le.mpr hp) (((D.place F c).mono ht).trans_eq ((D.place F c).const 0))

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

theorem stub_eq (a : Report L n ι) :
    (D.core F).w a = D.stubMass F (D.stub F a) * (D.sourceLaw F (D.stub F a)).pm a := by
  rcases a with ⟨⟨u,v⟩,_|k⟩
  · simp [stub,stubMass,sourceLaw,place,Law.mix,flight,Law.const,Law.unit]
  change F.inner.seg.fork.w (u,v) * (D.target k).tint F u v = _
  rw [Plot.tint_identity]
  simp only [stub]
  split
  next he =>
    have hp := (D.target k).area_pos F.pos
    simp only [Frame.readout,sourceLaw,place,areaLaw,Law.mix,Law.flat_avg,flight,air,stubMass,ite_true]
    rw [← mul_div_assoc,mul_sum,sum_div]
    refine sum_congr rfl fun y hy => ?_
    simp only [clamp,hy,ite_true]
    field_simp
  next he =>
    change ¬(D.target k).eligible (F.inner.seg.src u) (F.inner.seg.src v) at he
    rw [le_antisymm (le_of_not_gt (mt (D.target k).seed_eligible he))
      ((D.target k).seed_nn _ _)]
    simp [sourceLaw,place,Law.mix,flight,Law.const,Law.unit]

theorem price_eq (c : D.Coupon n) (a : Report L n ι) :
    D.stubMass F c * (D.sourceLaw F c).pm a =
    if D.stub F a = c then (D.core F).w a else 0 := by
  split
  · subst c;exact (D.stub_eq F a).symm
  next ht =>
    have hz := le_antisymm
      (le_of_not_gt (fun hp => ht (D.source_active F hp).1)) ((D.sourceLaw F c).nn a)
    rw [hz,mul_zero]

end Board

end

end BH

end

/-!
## Exact decomposition of the physical two-segment weight by conserved data
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

theorem change_sum {Ω : Type} (i j : Fintype Ω) (f : Ω → ℝ) :
    ∑ a ∈ @Finset.univ Ω i, f a = ∑ a ∈ @Finset.univ Ω j, f a := by
  rw [Subsingleton.elim i j]

def Law.tally {κ Ω : Type} [Fintype κ] [Fintype Ω]
    (p : κ → Law Ω) (f : (κ → Ω) → ℝ) := (Law.pi p).avg f

theorem Law.tally_sum {κ Ω : Type} [Fintype κ] [Fintype Ω]
    (p : κ → Law Ω) (f : (κ → Ω) → ℝ) (q : Fintype (κ → Ω)) :
    (∑ a ∈ @Finset.univ (κ → Ω) q, f a * ∏ i, (p i).pm (a i)) = Law.tally p f :=
  change_sum _ _ (fun a => f a * ∏ i, (p i).pm (a i))

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

theorem core_cost (a b : Report L n ι) :
    (D.core F).cost a b =
      F.inner.seg.cost a.1.1 b.1.1 + F.inner.seg.cost a.1.2 b.1.2 := rfl

def chamber (K : D.ListAt n N) : Gas (Fin N) (Report L n ι) where
  v i j a b := if i = j then 0 else
    if 0 < (D.sourceLaw F (K i)).pm a ∧ 0 < (D.sourceLaw F (K j)).pm b then
      (D.core F).cost a b else 0
  nn i j a b := ite_nonneg le_rfl (ite_nonneg ((D.core F).repels _ _) le_rfl)
  flip i j a b := by
    have hs : (D.core F).cost a b = (D.core F).cost b a := by
      rw [D.core_cost,D.core_cost,F.inner.cost_symm a.1.1,F.inner.cost_symm a.1.2]
    simp only [hs,eq_comm (a := i) (b := j),and_comm]
  diag _ _ _ := by simp

theorem chamber_le (K : D.ListAt n N) (i j : Fin N) (a b : Report L n ι) :
    (D.chamber F K).v i j a b ≤ (D.core F).cost a b := by
  simp only [chamber]
  split_ifs <;> first | exact (D.core F).repels _ _ | exact le_rfl

def lot (K : D.ListAt n N) := fun A : Family (Report L n ι) N => ∏ i, (D.sourceLaw F (K i)).pm (A i)

theorem lot_pos {K : D.ListAt n N} {A : Family (Report L n ι) N}
    (ha : 0 < D.lot F K A) (i : Fin N) :
    0 < (D.sourceLaw F (K i)).pm (A i) := Port.pi_inner (p := fun i => D.sourceLaw F (K i)) (A := A) ha i

theorem lot_stub {K : D.ListAt n N} {A : Family (Report L n ι) N}
    (ha : 0 < D.lot F K A) : D.stubs F A = K :=
  funext fun i => (D.source_active F (D.lot_pos F ha i)).1

theorem lot_weight {K : D.ListAt n N} {A : Family (Report L n ι) N}
    (ha : 0 < D.lot F K A) :
    (D.chamber F K).weight A = Real.exp (-pairSum (D.core F).cost A) := by
  simp only [Gas.weight,Gas.internal,Gas.cross,chamber,pairSum,D.lot_pos F ha,and_self,ite_true]

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def retail (K : D.ListAt n N) := ∏ i, D.stubMass F (K i)

theorem retail_nn (K : D.ListAt n N) : 0 ≤ D.retail F K :=
  prod_nonneg fun _ _ => D.stubMass_nn F _

theorem retail_lot (K : D.ListAt n N) (A : Family (Report L n ι) N) :
    D.retail F K * D.lot F K A =
      if D.stubs F A = K then ∏ i, (D.core F).w (A i) else 0 := by
  simp only [retail,lot,← prod_mul_distrib,D.price_eq,
    stubs,Function.comp_def,funext_iff]
  split
  next hh => simp only [hh,ite_true]
  next hh =>
    obtain ⟨i,hi⟩ := not_forall.mp hh
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def outer (R Q : Field L N) (K : D.ListAt n N) :=
  D.retail F K * R (fun i => (D.entry F (K i)).1) * Q (fun i => (D.entry F (K i)).2)

theorem outer_nn {R Q : Field L N} (hr : ∀ x, 0 ≤ R x) (hq : ∀ x, 0 ≤ Q x) (K : D.ListAt n N) :
    0 ≤ D.outer F R Q K := mul_nonneg (mul_nonneg (D.retail_nn F K) (hr _)) (hq _)

theorem outer_lot (R Q : Field L N) (K : D.ListAt n N) (A : Family (Report L n ι) N) :
    D.outer F R Q K * ((D.chamber F K).weight A * D.lot F K A) =
      if D.stubs F A = K then (D.core F).weighed R Q A else 0 := by
  have hm := D.retail_lot F K A
  rw [outer,show ∀ a b c d e : ℝ, a*b*c*(d*e) = a*e*d*b*c by intros;ring,hm]
  by_cases h₀ : D.stubs F A = K
  · rw [ite_eq_left h₀,ite_eq_left h₀]
    rcases (prod_nonneg (s := univ)
      (fun i _ => (D.sourceLaw F (K i)).nn (A i))).eq_or_lt with hz|hz
    · simp only [ite_eq_left h₀,lot,← hz,mul_zero] at hm
      simp only [Segment.weighed,Segment.value,← hm,zero_mul]
    rw [D.lot_weight F hz,← h₀]
    simp only [stubs,Function.comp_apply,entry_stub]
    rfl
  rw [ite_eq_right h₀,ite_eq_right h₀]
  ring

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def ledger (K : D.ListAt n N) (f : Family (Report L n ι) N → ℝ) :=
  Law.tally (D.exhibit F K).prior (fun A => (D.chamber F K).weight A * f A)

theorem ledger_eq (K : D.ListAt n N) (f : Family (Report L n ι) N → ℝ) :
    D.ledger F K f = ∑ A, (D.chamber F K).weight A * f A * D.lot F K A :=
  (Law.tally_sum _ _ _).symm

theorem split_sum (R Q : Field L N) (f : D.ListAt n N → Family (Report L n ι) N → ℝ) :
    ∑ A, f (D.stubs F A) A * (D.core F).weighed R Q A =
    ∑ K, D.outer F R Q K * D.ledger F K (f K) := by
  simp only [D.ledger_eq,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  simp only [show ∀ a b c d : ℝ, a*(b*c*d) = c*(a*(b*d)) by intros;ring,D.outer_lot,
    mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]

theorem switch_le {R Q : Field L N} (hr : ∀ x, 0 ≤ R x) (hq : ∀ x, 0 ≤ Q x)
    {f v : D.ListAt n N → Family (Report L n ι) N → ℝ}
    (ht : ∀ K, D.ledger F K (f K) ≤ D.ledger F K (v K)) :
    ∑ A, f (D.stubs F A) A * (D.core F).weighed R Q A ≤
    ∑ A, v (D.stubs F A) A * (D.core F).weighed R Q A := by
  rw [D.split_sum,D.split_sum]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (ht _) (D.outer_nn F hr hq _)

end Board

end

end BH

end

/-!
## Pair interaction averaged on the fibers and its finite range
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

theorem air_sum (p : D.Seat) (y : Site L) (f q : Film L n → ℝ) :
    (D.air F p y).avg (fun a => f a.1.1 + q a.1.2) =
    (∑ a, F.inner.fly p.1.2.1 (D.clamp p.1.1 F.pos y) a * f a) +
    ∑ a, F.inner.fly p.1.2.2 (D.clamp p.1.1 F.pos y) a * q a := by
  have hy := (D.target p.1.1).inside _ (D.clamp_mem p.1.1 F.pos y)
  have hu := F.inner.fly_total (F.inner_fit p.2.1 hy).1
  have hv := F.inner.fly_total (F.inner_fit p.2.2 hy).1
  simp only [Law.avg,air,Fintype.sum_prod_type,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,
    add_mul,sum_add_distrib]
  congr 1
  · simp only [← mul_assoc,← mul_sum,hv,mul_one,mul_comm]
  rw [sum_comm]
  simp only [← mul_sum,← sum_mul,hu,one_mul]
  simp only [mul_comm]

theorem air_pair (p : D.Seat) (y : Site L) (b : Report L n ι) :
    (D.air F p y).avg (fun a => (D.core F).cost a b) =
      F.inner.against p.1.2.1 (D.clamp p.1.1 F.pos y) b.1.1 +
      F.inner.against p.1.2.2 (D.clamp p.1.1 F.pos y) b.1.2 :=
  D.air_sum F p y (fun a => F.inner.seg.cost a b.1.1) (fun a => F.inner.seg.cost a b.1.2)

theorem air_bound (p : D.Seat) (y : Site L) (b : Report L n ι) :
    (D.air F p y).avg (fun a => (D.core F).cost a b) ≤ 54/10*g := by
  rw [D.air_pair]
  have hy := (D.target p.1.1).inside _ (D.clamp_mem p.1.1 F.pos y)
  linarith only [F.pair_peak (F.inner_fit p.2.1 hy) b.1.1,
    F.pair_peak (F.inner_fit p.2.2 hy) b.1.2]

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

theorem air_read (p : D.Seat) (i : MomentPair n) (f q : Site L → ℝ) :
    (D.sourceLaw F (.inr p)).avg (fun a =>
      f (readAt L i a.1.1) + q (readAt L i a.1.2)) =
    ∑ w, ((D.target p.1.1).ray F p.1.2.1 i w * f w +
      (D.target p.1.1).ray F p.1.2.2 i w * q w) := by
  have he (u y : Site L) (v : Site L → ℝ) :
      (∑ w, exposure (F.inner.fly u y) i w * v w) =
        ∑ a, F.inner.fly u y a * v (readAt L i a) := by
    simp only [exposure,sum_mul]
    rw [sum_comm]
    simp [sameSite,ite_mul]
  simp only [sourceLaw,Law.mix_avg,place,areaLaw,Law.flat_avg,flight,
    D.air_sum F p _ (fun a => f (readAt L i a)) (fun a => q (readAt L i a)),
    Plot.ray,div_mul_eq_mul_div,← add_div,← sum_div,sum_mul,← sum_add_distrib]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  simp only [sum_add_distrib,he,clamp,hy,ite_true]

theorem air_basis (p : D.Seat) (b : Report L n ι) :
    (D.sourceLaw F (.inr p)).avg (fun a => (D.core F).cost a b) =
    g * ∑ i, F.inner.δ/2 * ((D.target p.1.1).ray F p.1.2.1 i (readAt L i b.1.1) +
      (D.target p.1.1).ray F p.1.2.2 i (readAt L i b.1.2)) := by
  rw [sourceLaw,Law.mix_avg,place,areaLaw,Law.flat_avg,flight]
  simp only [D.air_pair,Arc.against,Arc.seg,exposure_cost,← mul_add,← sum_add_distrib,
    ← mul_sum,Plot.ray,← add_div,← mul_div_assoc,← sum_div]
  conv_rhs => rw [sum_comm]
  refine congrArg (fun x : ℝ => g*(F.inner.δ/2*x)/(D.target p.1.1).area.card) ?_
  exact sum_congr rfl fun y hy => by simp only [clamp,hy,ite_true]

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

theorem air_cross (p q : D.Seat) :
    (D.sourceLaw F (.inr p)).avg (fun a =>
      (D.sourceLaw F (.inr q)).avg ((D.core F).cost a)) =
    (D.target p.1.1).cross (D.target q.1.1) F p.1.2 q.1.2 := by
  rw [Law.swap]
  simp only [D.air_basis]
  rw [Law.smul,Law.sum]
  simp only [Law.smul,D.air_read F q _ ((D.target p.1.1).ray F p.1.2.1 _)
    ((D.target p.1.1).ray F p.1.2.2 _)]
  simp only [Plot.cross,Plot.collision,sum_add_distrib,mul_add,
    mul_comm ((D.target q.1.1).ray _ _ _ _)]

def marked (K : D.ListAt n N) (i : Fin N) (k : ι) := D.tag (K i) = some k

theorem marked_seat {K : D.ListAt n N} {i : Fin N} {k : ι}
    (hm : D.marked K i k) : ∃ p : D.Seat, K i = .inr p ∧ p.1.1 = k := by
  unfold marked at hm
  cases hi : K i with
  | inl a => simp [hi,tag] at hm
  | inr p => exact ⟨p,rfl,by simpa [hi,tag] using hm⟩

theorem chamber_cross (K : D.ListAt n N) {i j : Fin N} {k l : ι}
    (hi : D.marked K i k) (hj : D.marked K j l) :
    ((D.exhibit F K).prior i).avg (fun a =>
      ((D.exhibit F K).prior j).avg ((D.chamber F K).v i j a)) ≤
    (D.target k).cross (D.target l) F (D.entry F (K i)) (D.entry F (K j)) := by
  obtain ⟨p,hp,rfl⟩ := D.marked_seat hi
  obtain ⟨q,hq,rfl⟩ := D.marked_seat hj
  refine le_trans (Law.mono _ fun a => Law.mono _ (D.chamber_le F K i j a)) ?_
  change (D.sourceLaw F (K i)).avg (fun a =>
    (D.sourceLaw F (K j)).avg ((D.core F).cost a)) ≤ _
  rw [hp,hq,D.air_cross]
  exact le_rfl

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def closeSize (h : ℝ) := ⌈437/100*h⌉₊

theorem close_zone {c y x : Site L} (hy : CoreIn h (y-c))
    (hx : Zone y F.inner.r x) : Zone c (closeSize h) x := by
  have hp := F.pos
  have hz : Zone c ⌈261/1000*h⌉₊ y := by
    apply Zone.rev
    intro j
    have he := hy j
    rw [point,abs_component hp,div_le_iff₀ hp] at he
    have ht : (radius ((y-c) j):ℝ) < (⌈261/1000*h⌉₊:ℝ) := by
      linarith only [hp,he,Nat.le_ceil (261/1000*h)]
    exact_mod_cast ht
  apply (hz.trans hx).congr_right
  have he : (⌈261/1000*h⌉₊:ℝ) + (⌈41/10*h⌉₊:ℝ) ≤ (closeSize h:ℝ) := by
    unfold closeSize
    linarith only [F.size,Nat.le_ceil (437/100*h),
      Nat.ceil_lt_add_one (by positivity : 0 ≤ 261/1000*h),
      Nat.ceil_lt_add_one (by positivity : 0 ≤ 41/10*h)]
  change _+⌈41/10*h⌉₊ ≤ _
  exact_mod_cast he

def Tether (k : ι) (a : Report L n ι) :=
  ∀ i : MomentPair n, Zone (D.addr k) (closeSize h) (readAt L i a.1.1) ∧
    Zone (D.addr k) (closeSize h) (readAt L i a.1.2)

def Touch (k l : ι) :=
  Zone (D.addr k) (closeSize h + closeSize h) (D.addr l)

theorem touch_symm {k l : ι} (ht : D.Touch k l) : D.Touch l k := Zone.rev ht

theorem tether_source (p : D.Seat) {a : Report L n ι}
    (hp : 0 < (D.sourceLaw F (.inr p)).pm a) : D.Tether p.1.1 a := by
  by_contra hn
  have he (y : Site L) : (D.air F p y).pm a ≤ 0 := by
    by_contra! ha
    obtain ⟨_,hu,hv⟩ := D.air_active F ha
    have hy := (D.target p.1.1).inside _ (D.clamp_mem p.1.1 F.pos y)
    exact hn fun i => ⟨close_zone F hy ((F.inner.fly_stays hu).2.2 i),
      close_zone F hy ((F.inner.fly_stays hv).2.2 i)⟩
  exact (not_le.mpr hp) (((D.areaLaw p.1.1 F.pos).mono he).trans_eq
    ((D.areaLaw p.1.1 F.pos).const 0))

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

theorem core_far {k l : ι} {a b : Report L n ι} (ha : D.Tether k a) (hb : D.Tether l b)
    (ht : ¬D.Touch k l) : (D.core F).cost a b = 0 := by
  have he (x y : Site L) (hx : Zone (D.addr k) (closeSize h) x)
      (hy : Zone (D.addr l) (closeSize h) y) : sameSite x y = 0 := by
    refine ite_eq_right (fun hxy => ht ?_)
    subst y
    exact hx.trans hy.rev
  rw [D.core_cost]
  simp only [Arc.seg,fee_sum,he _ _ (ha _).1 (hb _).1,he _ _ (ha _).2 (hb _).2,
    mul_zero,sum_const_zero,add_zero]

theorem chamber_far {K : D.ListAt n N} {i j : Fin N} {k l : ι}
    (hi : D.marked K i k) (hj : D.marked K j l) (ht : ¬D.Touch k l)
    (a b : Report L n ι) : (D.chamber F K).v i j a b = 0 := by
  obtain ⟨p,hp,rfl⟩ := D.marked_seat hi
  obtain ⟨q,hq,rfl⟩ := D.marked_seat hj
  simp only [chamber,hp,hq]
  split_ifs <;> try rfl
  next _ he => exact D.core_far F (D.tether_source F p he.1) (D.tether_source F q he.2) ht

theorem flow_cap (K : D.ListAt n N) {i : Fin N} {k : ι}
    (hi : D.marked K i k) (Y : Labels L N) (j : Fin N) (b : Report L n ι) :
    (D.chamber F K).flow ((D.exhibit F K).sample Y) i j b ≤ 54/10*g := by
  obtain ⟨p,hp,_⟩ := D.marked_seat hi
  refine le_trans (Law.mono _ fun a => D.chamber_le F K i j a b) ?_
  change (D.flight F (K i) (Y i)).avg _ ≤ _
  rw [hp]
  exact D.air_bound F p (Y i) b

end Board

end

end BH

end

/-!
## Joint exponential moments of excess exposure, uniformly over inner bridge ends
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

def sharpReturn (δ : ℝ) (i : MomentPair n) := 1000/999 * peakCap (markTime δ i)

theorem sharpReturn_pos {δ : ℝ} (_hd : 0 ≤ δ) (i : MomentPair n) : 0 < sharpReturn δ i :=
  mul_pos (by norm_num) (peakCap_pos _)

theorem peak_far {v : ℝ} (hh : 5000 ≤ h) (hv : h ≤ v) :
    1000/999 * peakCap v ≤ transient (h+v) := by
  have hp : 0 < h := by linarith
  have hv' : 0 < v := by linarith
  have hx : 1+(h+v) ≤ 21/10*v := by linarith
  have hy : Real.sqrt (1+(h+v)) ≤ 15/10 * Real.sqrt v := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hv'.le]
    constructor <;> first | positivity | linarith
  rw [peakCap,max_eq_right (by linarith : 2/5 ≤ v),transient,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul hx hy (by positivity) (by positivity),
    mul_nonneg hv'.le (Real.sqrt_nonneg v)]

theorem peak_chord (hh : 5000 ≤ h) {v : ℝ} (hz : 0 ≤ v) :
    chordError h (1000/999 * peakCap v) ≤
      slackFactor h * (early h v + (h^2/512)*transient (h+v)) := by
  have hp : 0 < h := by linarith
  have hx := peakCap_pos v
  have ht := chord_limits hh (by positivity : 0 ≤ 1000/999*peakCap v)
  have hs : 0 < slackFactor h := Real.exp_pos _
  by_cases hv : v ≤ h
  · rw [early,ite_eq_left hv]
    apply ht.2.1.trans
    have := transient_pos (by positivity : 0 ≤ h+v)
    exact le_mul_of_one_le_right hs.le (le_add_of_nonneg_right (by positivity))
  rw [early,ite_eq_right hv,zero_add,mul_comm (slackFactor h)]
  apply ht.2.2.trans
  apply mul_le_mul_of_nonneg_right _ hs.le
  linarith only [mul_le_mul_of_nonneg_right (peak_far hh (le_of_not_ge hv)) (sq_nonneg h)]

end

section

variable {n : ℕ} {h g : ℝ}

theorem peak_error {δ : ℝ} (hh : 5000 ≤ h) (hd : 0 ≤ δ) (hd' : δ ≤ 1/40) (n : ℕ) :
    ∑ i : MomentPair n, δ/2 * chordError h (sharpReturn δ i) ≤ h^2*145/10^5 := by
  have hp : 0 < h := by linarith
  have hs : 0 < slackFactor h := Real.exp_pos _
  have he := sum_le_sum (s := univ) fun (i : MomentPair n) _ =>
    mul_le_mul_of_nonneg_left (peak_chord hh (markTime_nn hd i)) (show 0 ≤ δ/2 by positivity)
  simp only [mul_left_comm (δ/2) (slackFactor h),← mul_sum,mul_add,
    mul_left_comm (δ/2) (h^2/512),sum_add_distrib] at he
  rw [← mul_sum]
  apply he.trans
  have ht := double_transient hd (by linarith : δ ≤ 1/4) n hp.le
  have h₀ := double_early hd n hp.le
  have h₁ : 70 ≤ Real.sqrt h := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have h₂ : Real.sqrt h ≤ Real.sqrt (1+h) := Real.sqrt_le_sqrt (by linarith)
  have h₃ : slackFactor h * (3/Real.sqrt (1+h)) ≤ 3/29 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [slack_sqrt hh,h₂]
  have h₄ : 2030*slackFactor h ≤ h := by
    linarith only [mul_le_mul_of_nonneg_left (slack_sqrt hh) (Real.sqrt_nonneg h),
      mul_le_mul_of_nonneg_right h₁ hs.le,Real.sq_sqrt hp.le]
  rw [← mul_sum] at h₀ ht
  rw [← mul_add]
  apply (mul_le_mul_of_nonneg_left
    (add_le_add h₀ (mul_le_mul_of_nonneg_left ht (by positivity))) hs.le).trans
  linarith only [mul_le_mul_of_nonneg_right h₄ hp.le,
    mul_le_mul_of_nonneg_left hd' hs.le,mul_le_mul_of_nonneg_right hh hs.le,
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg h),sq_nonneg h]

theorem sharp_tariff {δ : ℝ} (hp : 0 < h) (hd : 0 ≤ δ) (hd' : δ ≤ 1/40)
    (hn : n*δ = 1/8*h^2) :
    integralPrice (fun _ : MomentPair n => δ/2) (sharpReturn δ) h ≤ 1068 := by
  have ht := double_clock hd n peakCap (fun v _ => (peakCap_pos v).le)
    (peakCap_anti.antitoneOn _)
  have hv := peak_grid hd hd' n
  simp only [integralPrice,tariff,sharpReturn,mul_add,mul_left_comm (δ/2) 16,
    mul_left_comm (δ/2) (1000/999:ℝ),sum_add_distrib]
  rw [← mul_sum,← mul_sum,← sum_mul,clock_mass,hn,
    show 1/8*h^2*(8192/h^2) = 1024 by field_simp;norm_num]
  linarith only [ht,hv]

theorem sharp_mean {δ : ℝ} (hh : 5000 ≤ h) (hd : 0 ≤ δ) (hd' : δ ≤ 1/40)
    (hn : n*δ = 1/8*h^2) :
    integralMean (fun _ : MomentPair n => δ/2) (sharpReturn δ) h ≤
      1/8*h^2+h^2*145/10^5 := by
  simp only [integralMean,mul_add,mul_one,sum_add_distrib]
  rw [clock_mass,hn]
  exact add_le_add_right (peak_error hh hd hd' n) _

end

section

theorem paid_exp {Ω ι : Type} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (Y : ι → Ω → Fock L N) (hp : ∀ a, 0 ≤ p a)
    {g β c : ℝ} (hc : 0 ≤ c) (hd : ∀ i, Dominated p (Y i) g β c)
    (F : ι → Landscape L) (U w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i)
    {A : ℝ} (hm : ∀ i, laplace N g β (F i) ≤ Real.exp (U i + A))
    (K : Ω → ℝ) (r : ℝ)
    (he : ∀ a, (K a + r) * (∑ i, w i) + (∑ i, w i*U i) ≤
      ∑ i, w i * countW (F i) (Y i a)) :
    (∑ a, Real.exp (K a)*p a) ≤ c * Real.exp (A-r) := by
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
  apply le_of_mul_le_mul_left _ hs
  let X i a := countW (F i) (Y i a) - U i
  have hh (a) : (∑ i, w i) * (Real.exp (K a) * p a * Real.exp r) ≤
      ∑ i, w i * (Real.exp (X i a)*p a) := by
    rw [mul_right_comm _ (p a),← Real.exp_add,← mul_assoc,mul_comm _ (Real.exp _)]
    simp only [← mul_assoc,← sum_mul]
    refine mul_le_mul_of_nonneg_right (weighted_exp_lower w (fun i => X i a) hw _ ?_) (hp a)
    simp only [X,mul_sub,sum_sub_distrib]
    exact le_sub_iff_add_le.mpr (he a)
  rw [sum_mul (a := Real.exp r),mul_sum]
  apply (sum_le_sum (s := univ) fun a _ => hh a).trans
  rw [sum_comm,sum_mul]
  simp only [← mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
  have hx := (hd i (fun m => Real.exp (countW (F i) m))
    (fun _ => (Real.exp_pos _).le)).trans (mul_le_mul_of_nonneg_left (hm i) hc)
  simp only [X,Real.exp_sub,div_mul_eq_mul_div,← Finset.sum_div]
  rw [div_le_iff₀ (Real.exp_pos _)]
  rw [Real.exp_add,mul_comm (Real.exp (U i)),← mul_assoc] at hx
  exact hx

end

section

variable {n : ℕ} {h g : ℝ}

def Arc.fare (R : Arc L n h g) :=
  integralPrice (fun _ : MomentPair n => R.δ/2) (sharpReturn R.δ) h

def Arc.multiplier (R : Arc L n h g) := Real.log h/(g * R.fare)

theorem Arc.fare_pos (R : Arc L n h g) : 0 < R.fare := by
  let _ : NeZero n := ⟨R.steps.ne'⟩
  exact sum_pos (fun i _ => mul_pos (half_pos R.step_pos)
    (tariff_pos R.hsize (sharpReturn_pos R.step_pos.le i).le)) univ_nonempty

theorem Frame.mult_ge (F : Frame L n h g) (s : Scale L N g h) :
    480000 ≤ F.inner.multiplier := by
  have he : F.inner.fare ≤ 1068 := by
    have hx : n * F.inner.δ = 1/8*h^2 := F.inner.total
    exact sharp_tariff F.pos F.inner.step_pos.le F.small_step hx
  rw [Arc.multiplier,le_div_iff₀ (mul_pos s.coupling F.inner.fare_pos)]
  linarith only [mul_le_mul_of_nonneg_left he s.coupling.le,s.small,log_scale F.size]

theorem Frame.offset_fare (F : Frame L n h g) (s : Scale L N g h) :
    490 * (g*F.inner.fare) +
      1123/1000*(g*rho L N)*integralMean (fun _ : MomentPair n => F.inner.δ/2)
        (sharpReturn F.inner.δ) h ≤ 150/1000 := by
  have hv : n*F.inner.δ = 1/8*h^2 := F.inner.total
  have ht := sharp_tariff F.pos F.inner.step_pos.le F.small_step hv
  have hq := sharp_mean s.size F.inner.step_pos.le F.small_step hv
  unfold Arc.fare
  linarith only [s.small,mul_le_mul_of_nonneg_left ht s.coupling.le,
    mul_le_mul_of_nonneg_left hq (mul_pos s.coupling s.ρ).le,s.identity]

end

section

variable {n : ℕ} {h g : ℝ}

theorem Frame.fare_pay (F : Frame L n h g) (s : Scale L N g h)
    (X : MomentPair n → Landscape L) (Y : MomentPair n → Fock L N)
    (k : ℝ) (hk : 0 < k) :
    let R := F.inner
    let d := fun _ : MomentPair n => R.δ/2
    let u := sharpReturn (n := n) R.δ
    let w := fun i => d i * tariff h (u i)
    (R.multiplier * (g*integralObs d X Y-150/1000*k) + 490*Real.log h*k) * (∑ i, w i) +
      (∑ i, w i * (1123/1000 * (rho L N *
        (intensity h (u i) * (1+chordError h (u i)) * k)))) ≤
      ∑ i, w i * countW (taxed h (u i) (X i)) (Y i) := by
  intro R d u w
  let t := g*R.fare
  have ht : 0 < t := mul_pos s.coupling R.fare_pos
  let M := g*integralObs d X Y - 150/1000*k
  let K := M/(t*k) + 490
  have he : (g*K*integralPrice d u h + 1123/1000*(g*rho L N)*integralMean d u h)*k ≤
      g*integralObs d X Y := by
    have he' : g*K*integralPrice d u h*k = M+490*(g*R.fare)*k := by
      change g*(M/(t*k) + 490)*R.fare*k = _
      rw [show ∀ v : ℝ, g*v*R.fare = v*t by intro v;unfold t;ring,add_mul,add_mul,
        mul_assoc,div_mul_cancel₀ _ (mul_pos ht hk).ne']

    rw [add_mul,he']
    have hy := mul_le_mul_of_nonneg_right (F.offset_fare s) hk.le
    dsimp only [M,R,d,u] at *
    linarith only [hy]
  have hv : R.multiplier*M + 490*Real.log h*k = K*Real.log h*k := by
    change Real.log h/t*M+490*Real.log h*k = (M/(t*k)+490)*Real.log h*k
    field_simp
  rw [hv]
  exact tariff_payment s d u (fun i => (sharpReturn_pos R.step_pos.le i).le) X Y K k he

end

section

variable {n : ℕ} {h g : ℝ}

theorem Frame.exp_integrated {Ω : Type} [Fintype Ω] {β C : ℝ} {I : Finset (Site L)}
    (F : Frame L n h g) (s : Scale L N g h) (hb : 2^18*h^2 ≤ β)
    (hi : I.Nonempty)
    (p : Ω → ℝ) (Y : MomentPair n → Ω → Fock L N) (hp : ∀ a, 0 ≤ p a)
    (hc : 0 ≤ C) (hd : ∀ i, Dominated p (Y i) g β C)
    (X : MomentPair n → Landscape L)
    (hf : ∀ i x, 0 ≤ X i x) (hx : ∀ i x, X i x ≤ sharpReturn F.inner.δ i)
    (hs : ∀ i, Sparse ⌈8*h⌉₊ (X i) 1)
    (hsu : ∀ i x, 0 < X i x → covered (2*fenceSize h) I x)
    (ht : ∀ i, (∑ x, X i x) ≤ I.card) :
    (∑ a, Real.exp (F.inner.multiplier * (g*integralObs (fun _ => F.inner.δ/2)
      X (fun i => Y i a) - 150/1000*I.card))*p a) ≤
    C * Real.exp (-489*Real.log h*I.card) := by
  let R := F.inner
  let u := sharpReturn (n := n) R.δ
  have hu := sizes_le F.size R.room
  apply le_trans (paid_exp p Y hp hc hd (fun i => taxed h (u i) (X i))
    (fun i => 1123/1000 * (rho L N * (intensity h (u i) * (1+chordError h (u i)) * I.card)))
    (fun i => R.δ/2 * tariff h (u i))
    (fun i => mul_nonneg (half_pos R.step_pos).le
      (tariff_pos F.size (sharpReturn_pos R.step_pos.le _).le).le)
    R.fare_pos
    (fun i => s.tax_test (by linarith only [R.room,R.hsize]) hb hu.1.1 hu.1.2 hu.2.1
      (hf i) (sharpReturn_pos R.step_pos.le i).le (hx i) (hs i) (hsu i) (ht i))
    _ _ (fun a => F.fare_pay s X (fun i => Y i a) _ (Nat.cast_pos.mpr hi.card_pos)))
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.exp_le_exp.mpr
  have hg : 1 ≤ (I.card:ℝ) := by exact_mod_cast hi.card_pos
  linarith only [hg,mul_le_mul_of_nonneg_right (log_scale F.size) (Nat.cast_nonneg (α := ℝ) I.card)]

end

section

variable {n : ℕ} {h g : ℝ}

namespace Arc

def stress (R : Arc L n h g) (p : Slot L) (B : Family (Film L n) N) :=
  Real.exp (R.multiplier*((∑ i, R.against p.1 p.2 (B i))-150/1000))

def tax (R : Arc L n h g) (c : Site L) (B : Family (Film L n) N) :=
  ∑ p ∈ R.probes c, R.stress p B

theorem tax_nn (R : Arc L n h g) (c : Site L) (B : Family (Film L n) N) :
    0 ≤ R.tax c B := sum_nonneg fun _ _ => (Real.exp_pos _).le

def toll (R : Arc L n h g) (c : Site L) (B : Family (Film L n) N) :=
  Real.log (1+R.tax c B)/480000

theorem toll_nn (R : Arc L n h g) (c : Site L) (B : Family (Film L n) N) :
    0 ≤ R.toll c B :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (R.tax_nn c B))) (by norm_num)

end Arc

theorem Frame.stress_bound {ι Ω : Type} [Fintype Ω] {I : Finset ι} {c : ι → Site L}
    {β C : ℝ} (F : Frame L n h g) (s : Scale L N g h) (p : Ω → ℝ)
    (B : Ω → Family (Film L n) N)
    (hb : 2^18*h^2 ≤ β) (hs : Separated I c (safetySize h)) (hi : I.Nonempty)
    (hp : ∀ a, 0 ≤ p a) (hC : 0 ≤ C)
    (hy : ∀ i, Dominated p (fun a => observe (B a) i) g β C)
    (j : ι → Slot L) (hq : ∀ k ∈ I, F.inner.Probe (c k) (j k).1 (j k).2) :
    ∑ a, (∏ k ∈ I, F.inner.stress (j k) (B a))*p a ≤
      C * Real.exp (-489*Real.log h*I.card) := by
  let R := F.inner
  have hr := F.inner_radius
  let f := fun k => exposure (R.fly (j k).1 (j k).2)
  let J := I.image (corner (fenceSize h) ∘ c)
  have hj : J.card = I.card := separated_cover hs (Nat.succ_pos _)
  have hf (k : ι) (i : MomentPair n) (z : Site L) : 0 ≤ f k i z :=
    exposure_nn (R.fly_nn _ _) _ _
  have hz (k) (hk : k ∈ I) (i z) (he : 0 < f k i z) : Zone (c k) (fenceSize h) z :=
    R.probe_exposure (hq k hk) hr i z he
  have hu := sizes_le R.hsize R.room
  have he (a : Ω) : (∏ k ∈ I, F.inner.stress (j k) (B a)) =
      Real.exp (F.inner.multiplier * (g*integralObs (fun _ => R.δ/2)
        (fun i z => ∑ k ∈ I, f k i z) (observe (B a)) - 150/1000*I.card)) := by
    rw [sum_integral _ I f]
    simp only [Arc.stress,← Real.exp_sum,← mul_sum (a := F.inner.multiplier),sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [mul_comm (I.card:ℝ)]
    exact congrArg (fun z => Real.exp (R.multiplier*(z-150/1000*I.card)))
      (sum_congr rfl fun _ _ => R.against_total _ _ _)
  simp only [he]
  rw [← hj]
  apply F.exp_integrated s hb (show J.Nonempty from hi.image _) p (fun i a => observe (B a) i) hp hC hy
    (fun i z => ∑ k ∈ I, f k i z)
  · exact fun _ _ => sum_nonneg (fun k _ => hf _ _ _)
  · exact fun i z => separated_sums hs _ (fun _ _ => hf _ _ _) z
      (fun k hk h' => (hz k hk i z h').congr_right (fenceSize_le R.hsize))
      (sharpReturn_pos R.step_pos.le i).le (fun k hk => R.fly_peak (hq k hk).2.2 i z)
  · exact fun i => separated_sparse hs hu.2.2 (fun k => f k i) (fun k _ => hf k i)
      (fun k hk => hz k hk i) (fun k hk => by
        unfold f
        rw [exposure_sum,R.fly_total (hq k hk).2.2.1])
  · exact fun i z => covered_sum (fun k => f k i) (fun k hk => hz k hk i) z
  · intro i
    rw [hj]
    exact (count_probe I R hq i).le

end

section

theorem pick_product {ι Ω : Type} [Fintype ι] [DecidableEq ι] (I : Finset ι)
    (x : Ω) (T : ι → Finset Ω) (f : ι → Ω → ℝ) :
    ∏ k ∈ I, ∑ y ∈ T k, f k y =
      ∑ j ∈ Fintype.piFinset (fun k => if k ∈ I then T k else {x}), ∏ k ∈ I, f k (j k) := by
  have he := prod_univ_sum (fun k => if k ∈ I then T k else {x})
    (fun k y => if k ∈ I then f k y else 1)
  have ht (k : ι) :
      (∑ y ∈ (if k ∈ I then T k else {x}), if k ∈ I then f k y else 1) =
        if k ∈ I then ∑ y ∈ T k, f k y else 1 := by split <;> simp_all
  simpa only [ht,prod_ite_mem,univ_inter] using he

end

section

variable {n : ℕ} {h g : ℝ}

theorem Frame.tax_bound {ι Ω : Type} [Fintype ι] [Fintype Ω] {I : Finset ι}
    {c : ι → Site L} {β C : ℝ} (F : Frame L n h g) (s : Scale L N g h) (p : Ω → ℝ)
    (B : Ω → Family (Film L n) N)
    (hb : 2^18*h^2 ≤ β) (hs : Separated I c (safetySize h)) (hi : I.Nonempty)
    (hp : ∀ a, 0 ≤ p a) (hC : 0 ≤ C)
    (hy : ∀ i, Dominated p (fun a => observe (B a) i) g β C) :
    ∑ a, (∏ k ∈ I, F.inner.tax (c k) (B a))*p a ≤
      C * Real.exp (-3800*I.card) := by
  let R := F.inner
  have he (a : Ω) : ∏ k ∈ I, R.tax (c k) (B a) =
      ∑ j ∈ R.survey c I, ∏ k ∈ I, R.stress (j k) (B a) :=
    pick_product I 0 (fun k => R.probes (c k)) (fun _ t => R.stress t (B a))
  have hu := sum_le_sum (s := R.survey c I) fun j hj =>
    F.stress_bound s p B hb hs hi hp hC hy j (R.survey_mem hj)
  change ∑ a, (∏ k ∈ I, R.tax (c k) (B a))*p a ≤ _
  simp_rw [he,sum_mul]
  rw [sum_comm]
  rw [sum_const,nsmul_eq_mul] at hu
  apply hu.trans
  apply le_trans (mul_le_mul_of_nonneg_right (R.survey_card c I) (by positivity))
  rw [mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right (log_scale F.size)
    (Nat.cast_nonneg (α := ℝ) I.card),Nat.cast_nonneg (α := ℝ) I.card]

theorem Frame.toll_bound (F : Frame L n h g) (s : Scale L N g h)
    {c x y : Site L} (he : F.inner.Probe c x y) (B : Family (Film L n) N) :
    ∑ i, F.inner.against x y (B i) ≤ 150/1000 + F.inner.toll c B := by
  rw [← sub_le_iff_le_add']
  rcases le_total (∑ i, F.inner.against x y (B i) - 150/1000) 0 with hh|hh
  · exact hh.trans (F.inner.toll_nn _ _)
  have hu := single_le_sum (f := fun t => F.inner.stress t B)
    (fun _ _ => (Real.exp_pos _).le)
    (show (x,y) ∈ F.inner.probes c from mem_filter.mpr ⟨mem_univ _,he⟩)
  rw [Arc.toll,le_div_iff₀' (by norm_num),Real.le_log_iff_exp_le
    (by have := F.inner.tax_nn c B; positivity)]
  exact (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (F.mult_ge s) hh)).trans
      (hu.trans (le_add_of_nonneg_left zero_le_one))

end

end BH

end

/-!
## Two-history comparison on the disintegrated interacting gas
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

def outlay (k : ι) (Z : Family (Report L n ι) N) :=
  F.inner.toll (D.addr k) (fun j => (Z j).1.1) +
  F.inner.toll (D.addr k) (fun j => (Z j).1.2)

theorem outlay_nn (k : ι) (Z : Family (Report L n ι) N) :
    0 ≤ D.outlay F k Z := add_nonneg (Arc.toll_nn _ _ _) (Arc.toll_nn _ _ _)

theorem air_outlay (s : Scale L N g h) (p : D.Seat)
    (y : Site L) (Z : Family (Report L n ι) N) :
    (D.air F p y).avg (fun a => ∑ j, (D.core F).cost a (Z j)) ≤
    300/1000 + D.outlay F p.1.1 Z := by
  let z := D.clamp p.1.1 F.pos y
  have hy : CoreIn h (z-D.addr p.1.1) :=
    (D.target p.1.1).inside _ (D.clamp_mem _ _ _)
  have hu : F.inner.Probe (D.addr p.1.1) p.1.2.1 z :=
    ⟨p.2.1.smaller (by norm_num),hy.smaller (by norm_num),F.inner_fit p.2.1 hy⟩
  have hv : F.inner.Probe (D.addr p.1.1) p.1.2.2 z :=
    ⟨p.2.2.smaller (by norm_num),hy.smaller (by norm_num),F.inner_fit p.2.2 hy⟩
  simp only [Law.sum,D.air_pair,sum_add_distrib,outlay]
  linarith only [F.toll_bound s hu (fun j => (Z j).1.1),
    F.toll_bound s hv (fun j => (Z j).1.2)]

theorem outside_le (s : Scale L N g h) {K : D.ListAt n N} {i : Fin N} {k : ι}
    (hi : D.marked K i k) (Y : Labels L N) {U : Finset (Fin N)}
    {A Z : Family (Report L n ι) N} (hz : ∀ j ∉ U, Z j = A j) :
    ((D.exhibit F K).sample Y i).avg ((D.chamber F K).outside U A i) ≤
    300/1000 + D.outlay F k Z := by
  obtain ⟨p,hp,rfl⟩ := D.marked_seat hi
  apply le_trans _ (D.air_outlay F s p (Y i) Z)
  change (D.flight F (K i) (Y i)).avg _ ≤ _
  rw [hp,flight]
  apply Law.mono
  intro a
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ Uᶜ)
    (fun _ _ _ => (D.core F).repels a _))
  unfold Gas.outside
  have ht := sum_le_sum (s := Uᶜ) (fun j _ => D.chamber_le F K i j a (A j))
  apply le_trans _ (ht.trans_eq (sum_congr rfl (fun j hj =>
    congrArg ((D.core F).cost a) (hz j (mem_compl.mp hj)).symm)))
  exact le_of_eq (sum_congr (by ext; simp) (fun _ _ => rfl))

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def degree (U : Finset (Fin N)) (k : Fin N → ι) (i : Fin N) :=
  U.filter (fun j => D.Touch (k i) (k j))

def cutoff (k : Fin N → ι) (i j : Fin N) :=
  if D.Touch (k i) (k j) then 54/10*g else 0

theorem cutoff_flip (k : Fin N → ι) (i j : Fin N) :
    D.cutoff (g := g) k i j = D.cutoff (g := g) k j i := by
  unfold cutoff
  split_ifs <;> first | rfl | exact (by solve_by_elim [D.touch_symm,False.elim])

theorem chamber_ceiling (s : Scale L N g h) {K : D.ListAt n N}
    {U : Finset (Fin N)} {k : Fin N → ι}
    (hk : ∀ i ∈ U, D.marked K i (k i)) (hu : ∀ i ∈ U, (D.degree U k i).card ≤ 1240)
    (Y : Labels L N) :
    (D.chamber F K).Ceiling U (D.cutoff (g := g) k) ((D.exhibit F K).sample Y) := by
  have ht (i) (hi : i ∈ U) : ∑ j ∈ U, D.cutoff (g := g) k i j ≤ 1/10000 := by
    simp only [cutoff,← sum_filter,sum_const,nsmul_eq_mul]
    have hl : ((D.degree U k i).card:ℝ) ≤ 1240 := by exact_mod_cast hu i hi
    unfold degree at hl
    linarith only [mul_le_mul_of_nonneg_right hl s.coupling.le,s.small]
  refine ⟨ht,fun i hi => ?_,fun i hi j hj b => ?_⟩
  · simpa only [D.cutoff_flip (g := g) k i] using ht i hi
  rw [cutoff]
  split
  · exact D.flow_cap F K (hk i hi) Y j b
  next hd =>
    simp only [Gas.flow,D.chamber_far F (hk i hi) (hk j hj) hd,Law.const,le_refl]

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

theorem chamber_charged (s : Scale L N g h) {K : D.ListAt n N}
    {U I J C : Finset (Fin N)} {k : Fin N → ι}
    (ht : Trio U I J C) (hk : ∀ i ∈ U, D.marked K i (k i))
    {B : Fin N → Prop} (hc : ∀ i ∈ C, B i)
    (hn : ∀ i ∈ I, ∀ j ∈ J, D.Touch (k i) (k j) → B i ∧ B j)
    (A : Family (Report L n ι) N) :
    ∃ m, (∀ Y, (D.chamber F K).Charged U I J C B m ((D.chamber F K).outside U A)
      ((D.exhibit F K).sample Y)) ∧ ∀ Z, (∀ j ∉ U, Z j = A j) →
      ∑ i ∈ U, m i ≤ ∑ i ∈ U, if B i then D.outlay F (k i) Z else 0 := by
  let H := univ.filter (fun Z : Family (Report L n ι) N => ∀ j ∉ U, Z j = A j)
  have he : H.Nonempty := ⟨A,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  choose Z hz hm using fun i => exists_min_image H (D.outlay F (N := N) (k i)) he
  refine ⟨fun i => if B i then D.outlay F (k i) (Z i) else 0,fun Y => ?_,?_⟩
  · refine ⟨ht,hc,?_,fun i _ => ite_nonneg (D.outlay_nn _ _ _) le_rfl,?_⟩
    · intro i hi j hj
      by_cases hh : D.Touch (k i) (k j)
      · exact .inl (hn i hi j hj hh)
      exact .inr (D.chamber_far F (hk i (ht.left hi)) (hk j (ht.swap.left hj)) hh)
    intro i hi hb
    rw [ite_eq_left hb]
    exact D.outside_le F s (hk i hi) Y (mem_filter.mp (hz i)).2
  intro W hW
  exact sum_le_sum fun i _ => by
    split
    · exact hm i W (mem_filter.mpr ⟨mem_univ _,hW⟩)
    exact le_rfl

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def claim (K : D.ListAt n N) (S : Finset (Fin N)) (r : Fin N → Site L → ℝ) (b i : Fin N) :=
  (D.exhibit F K).likelihood S r b i (D.chamber F K).weight

theorem claim_nn {K : D.ListAt n N} {S : Finset (Fin N)} {r : Fin N → Site L → ℝ}
    {b i : Fin N} (he : Permit (D.exhibit F K).law S b i r)
    (A : Family (Report L n ι) N) : 0 ≤ D.claim F K S r b i A :=
  Port.likelihood_nonneg _ he (D.chamber F K).weight_pos A

theorem claim_pay {K : D.ListAt n N} {S : Finset (Fin N)} {r : Fin N → Site L → ℝ}
    {b i : Fin N} (he : Permit (D.exhibit F K).law S b i r)
    (f : Fin N → Field L N) (hf : ∀ Y, f b Y = f i (Y ∘ Equiv.swap b i)) :
    D.ledger F K (fun A => D.claim F K S r b i A * f b (F.inspect A)) =
    D.ledger F K (fun A => Law.tally he.aim fun Y => ((D.exhibit F K).law b).avg fun x =>
      f i (patch (S.erase b) (Function.update Y i x) (F.inspect A))) := by
  have he' : (fun A => (D.chamber F K).weight A * (D.claim F K S r b i A * f b (F.inspect A))) =
      (fun A => (D.chamber F K).weight A * D.claim F K S r b i A * f b (F.inspect A)) :=
    funext fun _ => (mul_assoc _ _ _).symm
  unfold ledger
  rw [he']
  have hv := Port.renamed (D.exhibit F K) he (D.chamber F K).weight_pos f
    (fun Y => by convert hf Y using 2; congr!)
  unfold Law.tally
  convert hv using 2 <;> congr!

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

theorem ledger_mono (K : D.ListAt n N)
    {f v : Family (Report L n ι) N → ℝ}
    (ht : ∀ A, f A ≤ v A) : D.ledger F K f ≤ D.ledger F K v := by
  rw [ledger_eq,ledger_eq]
  exact sum_le_sum fun A _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ht A) ((D.chamber F K).weight_pos _).le)
      (prod_nonneg (fun i _ => (D.sourceLaw F (K i)).nn (A i)))

theorem claim_two (s : Scale L N g h) {K : D.ListAt n N}
    {U I J C : Finset (Fin N)} {k : Fin N → ι} {b i j : Fin N}
    {r v : Fin N → Site L → ℝ}
    (ht : Trio U I J C) (hk : ∀ i ∈ U, D.marked K i (k i))
    (hu : ∀ i ∈ U, (D.degree U k i).card ≤ 1240)
    {B : Fin N → Prop} (hc : ∀ i ∈ C, B i)
    (hn : ∀ i ∈ I, ∀ j ∈ J, D.Touch (k i) (k j) → B i ∧ B j)
    (ha : Permit (D.exhibit F K).law (I ∪ C) b i r)
    (ha' : Permit (D.exhibit F K).law (J ∪ C) b j v)
    (hb : b ∈ C) :
    D.ledger F K (fun A => D.claim F K (I ∪ C) r b i A * D.claim F K (J ∪ C) v b j A) ≤
    D.ledger F K (fun A => 1025/1000 * (298/100)^(C.erase b).card *
      Real.exp (429/100*(∑ l ∈ U, if B l then D.outlay F (k l) A else 0) +
        191/10*(D.chamber F K).bill I J (D.exhibit F K).prior)) := by
  have hh : instDecidableEqFin N = (fun a b => propDecidable (a = b)) := Subsingleton.elim _ _
  rw [hh] at ha ha' ⊢
  have hv := Port.coupled ha ha' hb (D.chamber_ceiling F s hk hu)
    (fun A => ∑ l ∈ U, if B l then D.outlay F (k l) A else 0)
    (fun A => ⟨B,D.chamber_charged F s ht hk hc hn A⟩)
  unfold ledger Law.tally claim
  simp only [Port.factor,mul_assoc] at hv
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hv

end Board

end

end BH

end

/-!
## Retaining the squared local particle deficit in the tangent estimate
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

theorem thin_shell {k : ℕ} (hk : 31 ≤ k) (hl : k < L+3) :
    ((shell L k).card:ℝ) ≤ 31/10 * (k:ℝ)^2 := by
  rw [shell, card_sdiff_of_subset (cube_mono L (Nat.le_succ k)), cube_card hl, cube_card hl.le,
    Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ k) _), Nat.cast_pow, Nat.cast_pow, Nat.cast_succ]
  have hh : 31 ≤ (k:ℝ) := by exact_mod_cast hk
  linarith only [hh,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) k)]

theorem thin_inverse (L n : ℕ) (hn : 1220 ≤ n) (hl : n ≤ L+3) :
    invTrace (neumann L n (by omega) hl) ≤ 4/5 * (n:ℝ)^3 := by
  change ∑ x ∈ (cube L n).erase 0, 1/spectrumBox n x ≤ _
  have hn' : 0 < n := by omega
  have he := sum_erase_add (cube L n) (fun x => 1/spectrumBox n x) (cube_zero L hn')
  rw [box_zero, div_zero, add_zero] at he
  rw [he,shell_sum]
  have h (k : ℕ) (hk : k < n) : ∑ x ∈ shell L k, 1 / spectrumBox n x ≤
      31/40 * (n:ℝ)^2 + if k < 31 then 39/40 * (n:ℝ)^2 else 0 := by
    rcases Nat.eq_zero_or_pos k with rfl|hp
    · rw [sum_eq_zero (fun x hx => by rw [shell_zero hx,box_zero,div_zero]),ite_eq_left (by decide : 0 < 31)]
      positivity
    apply (sum_le_card_nsmul _ _ _ fun x hx =>
      one_div_le_one_div_of_le (by positivity) (shell_gap hk hx)).trans
    rw [nsmul_eq_mul]
    split
    · apply (mul_le_mul_of_nonneg_right (shell_size hp (hk.trans_le hl)) (by positivity)).trans
      exact le_of_eq (by field_simp;ring)
    next ht =>
      apply (mul_le_mul_of_nonneg_right (thin_shell (le_of_not_gt ht) (hk.trans_le hl))
        (by positivity)).trans
      exact le_of_eq (by field_simp;ring)
  apply (sum_le_sum fun k hk => h k (mem_range.mp hk)).trans
  have ha : (range n).filter (fun k => k < 31) = range 31 := by
    ext k; simp;omega
  rw [sum_add_distrib,← sum_filter,ha,sum_const,sum_const,card_range,card_range,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [sq_nonneg (n:ℝ),mul_le_mul_of_nonneg_right
    (show (1220:ℝ) ≤ n by exact_mod_cast hn) (sq_nonneg (n:ℝ))]

end

section

variable {n : ℕ} {h g : ℝ}

def underSquare (m r : ℝ) := (max (m-r) 0)^2

def supported (m r : ℝ) := (2*m*r - m^2) + underSquare m r

theorem support_eq (m r : ℝ) : supported m r = 2*min m r*r - (min m r)^2 := by
  rcases le_total m r with h|h
  · rw [supported,underSquare,max_eq_right (sub_nonpos.mpr h),min_eq_left h]
    ring
  rw [supported,underSquare,max_eq_left (sub_nonneg.mpr h),min_eq_right h]
  ring

theorem support_pos {m r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) : 0 ≤ supported m r := by
  rw [support_eq]
  linarith only [sq_nonneg (min m r),mul_le_mul_of_nonneg_left (min_le_right m r)
    (le_min hm hr)]

def coreK (g : ℝ) (n : ℕ) (f : Field L N) :=
  g * boxPairs (cube L n) f + 9/8 * secondForm (boxLap L n) f

theorem coreK_nn (hg : 0 ≤ g) (n : ℕ) (f : Field L N) : 0 ≤ coreK g n f := by
  rw [coreK,second_boxLap]
  refine add_nonneg (mul_nonneg hg (sum_nonneg fun X _ =>
    mul_nonneg (pairs_local_nonneg _ X) (sq_nonneg _))) (mul_nonneg (by norm_num) ?_)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split <;> first | exact le_rfl | exact sq_nonneg _

theorem Scale.cell_gap (s : Scale L N g h) (hn : (n:ℝ) ≤ h/4) :
    16*g*((n:ℝ)^3*rho L N) ≤ n := by
  have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2)
    (mul_pos s.coupling s.ρ).le
  have hb : 16*g*rho L N*n^2 ≤ 1 := by linarith only [s.identity,ha]
  linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) n)]

theorem Scale.cell_slice (s : Scale L N g h) (hn : 1220 ≤ n) (hl : n ≤ L+3)
    (hu : (n:ℝ) ≤ h/4) {r : ℝ} (hr : 0 ≤ r) {f : Field L N} (hf : FixedNumber n r f) :
    g * ((1 - 4/5*g) * supported ((n:ℝ)^3*rho L N) r - r) * mass f ≤
      (n:ℝ)^3 * coreK g n f := by
  have h₀ : 0 < n := by omega
  let b := neumann L n h₀ hl
  let m := (n:ℝ)^3*rho L N
  have hm : 0 < m := mul_pos (by positivity) s.ρ
  have hg := s.coupling
  rcases hr.eq_or_lt with rfl|hr
  · rw [support_eq,min_eq_right hm.le]
    simpa using mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3) (coreK_nn hg.le n f)
  have hgap (x) (hx : x ∈ (cube L n).erase b.z) :
      4*g*(2*min m r) ≤ (1/8:ℝ)*((cube L n).card * b.e x) := by
    rw [cube_card hl,Nat.cast_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (gap_box (n := n) (show x ∈ (cube L n).erase 0 from hx)) (by positivity)) (by norm_num))
    rw [show (n:ℝ)^3 * (4/n^2) = 4*n by field_simp]
    linarith only [show 16*g*m ≤ n from s.cell_gap hu,
      mul_le_mul_of_nonneg_left (min_le_left m r) hg.le]
  have hi : g / (cube L n).card * invTrace b ≤ 4/5 * g := by
    rw [cube_card hl,Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_left (thin_inverse L n hn hl)
      (div_nonneg hg.le (by positivity))).trans
    exact le_of_eq (by field_simp)
  have ha := tangent_scaled b (by positivity : 0 < 2*min m r) hg hgap
    (hi.trans (by linarith only [s.small])) f
  rw [hf.first,show 2*min m r / 2 = min m r by ring,cube_card hl,Nat.cast_pow] at ha
  rw [cube_card hl,Nat.cast_pow] at hi
  have ht : 0 ≤ mass f := sum_nonneg fun _ _ => sq_nonneg _
  have hx := mul_le_mul_of_nonneg_right hi
    (mul_nonneg (mul_nonneg hg.le (support_pos hm.le hr.le)) ht)
  unfold coreK
  rw [support_eq] at hx ⊢
  change g * ((1-4/5*g)*(2*min m r*r-min m r^2)-r)*mass f ≤ _
  linarith only [ha,hx]

end

section

variable {n : ℕ} {h g : ℝ}

def undershoot (m : ℝ) (n : ℕ) (f : Field L N) :=
  ∑ X, underSquare m (localN (cube L n) X) * f X^2

theorem Scale.cell_cost (s : Scale L N g h) (hn : 1220 ≤ n) (hl : n ≤ L+3)
    (hu : (n:ℝ) ≤ h/4) (f : Field L N) :
    let m := (n:ℝ)^3 * rho L N
    g * ((1 - 4/5*g) * (2*m*boxMass (cube L n) f - m^2*mass f + undershoot m n f) -
      boxMass (cube L n) f) ≤ (n:ℝ)^3 * coreK g n f := by
  let m := (n:ℝ)^3 * rho L N
  let v := fun X : Labels L N => g*((1-4/5*g)*supported m (localN (cube L n) X) -
    localN (cube L n) X)
  have he (r) (hr : r ∈ counts L N n) :
      ∑ X, v X * byCount n r f X^2 ≤ (n:ℝ)^3 * coreK g n (byCount n r f) := by
    have hr' : 0 ≤ r := by
      obtain ⟨X,_,rfl⟩ := mem_image.mp hr
      exact localN_nonneg _ _
    apply le_trans _ (s.cell_slice hn hl hu hr' (byCount_fixed n r f))
    rw [mass,mul_sum]
    apply sum_le_sum
    intro X _
    by_cases h : byCount n r f X = 0
    · simp [h]
    rw [show v X = g*((1-4/5*g)*supported m r-r) by unfold v;rw [byCount_fixed _ _ _ _ h]]
  have h₀ := sum_le_sum he
  rw [byCount_diag,← mul_sum] at h₀
  simp only [coreK,sum_add_distrib,← mul_sum,byCount_form hl,boxPairs,byCount_diag] at h₀
  apply le_trans _ h₀
  unfold boxMass mass undershoot
  simp only [v,supported,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_le_sum fun _ _ => le_of_eq (by unfold m;ring)

def meanLoss (n : ℕ) (m : ℝ) (f : Field L N) :=
  ∑ y, undershoot m n (moved f y)

theorem Scale.cell_global (s : Scale L N g h) (hn : 1220 ≤ n) (hl : n ≤ L+3)
    (hu : (n:ℝ) ≤ h/4) (f : Field L N) :
    let d := (n:ℝ)^3
    let m := d*rho L N
    g*((1-4/5*g) * (d^2 * rho L N * N * mass f + meanLoss n m f) - d*N * mass f) ≤
      d^2 * (2*g * (∑ X, pairs (pack X) * f X ^ 2) + 9/8 * ∑ j, grad f j) := by
  have hh := sum_le_sum (s := univ) fun y _ => s.cell_cost hn hl hu (moved f y)
  simp only [moved_mass,sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, moved_boxMass, moved_boxPairs, coreK, cube_card hl, Nat.cast_pow] at hh
  let d := (n:ℝ)^3
  have hce : 2*(d*rho L N) * (d*(N:ℝ)*mass f) -
      (Fintype.card (Site L) : ℝ) * ((d*rho L N)^2 * mass f) =
        d^2 * rho L N * N * mass f := by
    change _ - volume L * _ = _
    linear_combination -d^2 * rho L N * mass f * rho_volume L N
  rw [mul_left_comm ((d*rho L N)^2),hce] at hh
  apply hh.trans
  have hk := boxKinetic_cube N n f
  rw [cube_card hl,Nat.cast_pow] at hk
  linarith only [mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (n:ℝ)^3)]

end

end BH

end

/-!
## Thermal averaging of translated deficit squares
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

def rawAvg (g T : ℝ) (f : Field L N) :=
  avg g T (stamped (diagonal f))

theorem rawAvg_modes (g T : ℝ) (f : Field L N) :
    rawAvg g T f = ∑ i, prob (energies L N g) T i *
      (∑ X, f X * (B L N *ᵥ mode g i) X ^ 2) := by
  rw [rawAvg,avg_eq]
  apply sum_congr rfl
  intro i _
  congr 1
  rw [stamped,← mulVec_mulVec,← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  unfold dotProduct
  exact sum_congr rfl fun X _ => by rw [mulVec_diagonal]; ring

theorem rawAvg_eq (g T : ℝ) (f : Field L N) :
    rawAvg g T f = ∑ X, f X * closure (state L N g T) X X := by
  rw [rawAvg,avg,← closure_trace]
  simp only [Matrix.trace,diag_apply,mul_diagonal,mul_comm]

theorem joint_total {β : ℝ} (g x : ℝ) (hβ : 0 < β) (Y : Labels L N) :
    ∑ m, joint g β x m Y =
      sectorZ L N g β * closure (state L N g β⁻¹) Y Y := by
  simp only [joint,boltz_fuse,sub_add_cancel]
  rw [← ext_state L N g hβ,Gibbs,closure,closure,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_apply,smul_eq_mul]
  exact (mul_inv_cancel_left₀ (sector_pos L N g β).ne' _).symm

theorem joint_raw {β : ℝ} (g x : ℝ) (hβ : 0 < β) (f : Field L N) :
    ∑ m, ∑ Y, f Y * joint g β x m Y = sectorZ L N g β * rawAvg g β⁻¹ f := by
  rw [sum_comm,rawAvg_eq]
  simp only [← mul_sum,joint_total g x hβ]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem translate_transpose (a : Site L) :
    (translate N a)ᵀ = translate N (-a) := by
  rw [translate,translate,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  congr 2
  ext X Y
  simp only [transpose_apply,of_apply]
  rw [show (fun _ : Fin N => -a) = -(fun _ => a) from rfl,
    ← sub_eq_add_neg]
  simp only [sub_eq_iff_eq_add,eq_comm (a := X)]

end

section

theorem rawAvg_moved (g T : ℝ) (f : Field L N) (a : Site L) :
    rawAvg g T (fun X => f (X - fun _ => a)) = rawAvg g T f := by
  let M := stamped (diagonal f)
  let R := translate N a
  have he : stamped (diagonal (fun X => f (X - fun _ => a))) = Rᵀ * M * R := by
    apply Matrix.mulVec_injective
    funext v i
    rw [← one_mul ((_ *ᵥ v) i),← one_mul (((Rᵀ * M * R) *ᵥ v) i),
      ← single_dotProduct,← single_dotProduct]
    simp only [stamped,M,← mulVec_mulVec]
    rw [dotProduct_mulVec _ (B L N)ᵀ,vecMul_transpose,
      dotProduct_mulVec _ Rᵀ,vecMul_transpose,dotProduct_mulVec _ (B L N)ᵀ,vecMul_transpose]
    simp only [dotProduct,mulVec_diagonal,R,B_translate]
    conv_rhs => rw [← sum_back _ (fun _ => a)]
    exact sum_congr rfl fun _ _ => by rw [sub_add_cancel]
  have hs : R * Rᵀ = 1 := by rw [show R=translate N a from rfl,translate_transpose,translate_inverse]
  rw [rawAvg,avg,he,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
    show R * state L N g T = state L N g T * R from (state_centralizer (translate_H N g a) T).symm,
    Matrix.mul_assoc, Matrix.mul_assoc (state L N g T), ← Matrix.mul_assoc R,hs,Matrix.one_mul]
  rfl

end

section

variable {n : ℕ} {h g : ℝ}

def localDebt (L N : ℕ) (n : ℕ) (g T : ℝ) :=
  rawAvg g T (fun X : Labels L N => underSquare ((n:ℝ)^3*rho L N) (localN (cube L n) X))

theorem debt_modes (L N : ℕ) (n : ℕ) (g T : ℝ) :
    ∑ i, prob (energies L N g) T i *
        meanLoss n ((n:ℝ)^3*rho L N) (B L N *ᵥ mode g i) =
      volume L * localDebt L N n g T := by
  simp_rw [meanLoss,undershoot,moved_sum,mul_sum (s := (univ : Finset (Site L)))]
  rw [sum_comm]
  have he (x : Site L) := rawAvg_moved g T
    (fun X : Labels L N => underSquare ((n:ℝ)^3*rho L N) (localN (cube L n) X)) x
  simp only [localDebt,rawAvg_modes] at he ⊢
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul]
  rfl

theorem Scale.cell_thermal (s : Scale L N g h) (hn : 1220 ≤ n) (hl : n ≤ L+3)
    (hu : (n:ℝ) ≤ h/4) (T : ℝ) :
    let d := (n:ℝ)^3
    g*((1-4/5*g) * (d^2 * rho L N * N + volume L*localDebt L N n g T) - d*N) ≤
      d^2 * (2*(avg g T (H L N g) + 6*N) - 7/8 * kinetic L N g T) := by
  let d := (n:ℝ)^3
  have he (i : Fock L N) :
      g*((1-4/5*g) * (d^2*rho L N*N +
        meanLoss n (d*rho L N) (B L N *ᵥ mode g i)) - d*N) ≤
        d^2 * (2*(mode g i ⬝ᵥ H L N g *ᵥ mode g i + 6*N) -
          7/8*(∑ j, grad (B L N *ᵥ mode g i) j)) := by
    have h₀ := s.cell_global hn hl hu (B L N *ᵥ mode g i)
    have hm : mass (B L N *ᵥ mode g i) = 1 := by
      simp only [mass,sq]
      exact (B_pair _ _).trans (mode_unit _ _)
    dsimp only at h₀
    rw [hm,mul_one,mul_one] at h₀
    apply h₀.trans
    have hh := energy_labels g (mode g i)
    rw [mode_unit,mul_one] at hh
    exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (sq_nonneg _)
  have hh := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (he i) (prob_nonneg (energies L N g) T i)
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,prob_sum,one_mul] at hh
  rw [avg_eq,kinetic_modes]
  dsimp only
  rw [← debt_modes]
  unfold d at hh
  simp only [mul_left_comm (prob _ _ _) g,mul_left_comm (prob _ _ _) (((n:ℝ)^3)^2),
    mul_left_comm (prob _ _ _) (1-4/5*g),mul_left_comm (prob _ _ _) 2,
    mul_left_comm (prob _ _ _) (7/8:ℝ),← mul_sum] at hh
  linarith only [hh]

end

end BH

end

/-!
## Sharing the energy budget between small particle numbers and the two free arcs
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

def cellMean (L N n : ℕ) := (n:ℝ)^3 * rho L N

def cellFraction (L N n : ℕ) (g T : ℝ) :=
  localDebt L N n g T / (cellMean L N n)^2

theorem Scale.cell_positive (s : Scale L N g h) (hn : 0 < n) : 0 < cellMean L N n :=
  mul_pos (by positivity) s.ρ

theorem Scale.cell_large (s : Scale L N g h) (hn : 249/1000*h ≤ n) :
    74 ≤ g * cellMean L N n := by
  have hp := s.pos
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 3)
    (mul_pos s.coupling s.ρ).le
  rw [cellMean]
  linarith only [he,s.higher,s.size]

theorem fraction_nn (L N n : ℕ) (g T : ℝ) : 0 ≤ cellFraction L N n g T := by
  rw [cellFraction,localDebt,rawAvg_modes]
  exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (prob_nonneg _ _ _)
    (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)

theorem Scale.debt_lower (s : Scale L N g h) (hn : 249/1000*h ≤ n) (hl : n ≤ L+3)
    (hu : (n:ℝ) ≤ h/4) (T : ℝ) :
    (1-4/5*g) * cellFraction L N n g T * N + (1-814/1000*g)*N + 7/8 * h^2 * kinetic L N g T ≤
      2 * h^2 * (avg g T (H L N g) + 6*N) := by
  have hn' : 1220 ≤ n := by exact_mod_cast (show (1220:ℝ) ≤ n by linarith [s.size])
  have hp : 0 < n := by omega
  have h₀ := s.cell_thermal hn' hl hu T
  dsimp only at h₀
  let d := (n:ℝ)^3
  have hd : 0 < d := by unfold d;positivity
  have hm := s.cell_positive hp
  have hr : g*h^2*volume L * localDebt L N n g T =
      d^2 * cellFraction L N n g T * N := by
    rw [cellFraction,cellMean,← rho_volume L N]
    unfold d
    have hh := s.ρ
    field_simp
    linear_combination volume L * localDebt L N n g T * s.identity
  have he : g*h^2*d^2*rho L N = d^2 := by linear_combination d^2*s.identity
  have hy : g*h^2*d*N ≤ 14/1000*g*d^2*N := by
    have hx : 74 ≤ g*d*rho L N := by
      rw [mul_assoc]
      exact s.cell_large hn
    have ha := mul_le_mul_of_nonneg_left hx
      (show 0 ≤ g*h^2*d*N by have := s.coupling;positivity)
    linarith only [ha,congrArg (fun x => g*N*x) he,show 0 ≤ g*d^2*N by
      have := s.coupling; positivity]
  apply le_of_mul_le_mul_left _ (pow_pos hd 2)
  have h₁ := mul_le_mul_of_nonneg_left h₀ (sq_nonneg h)
  unfold d at *
  linarith only [h₁,hy,congrArg (fun z => (1-4/5*g)*z) hr,
    congrArg (fun z => (1-4/5*g)*z*N) he]

end

section

variable {n : ℕ} {h g : ℝ}

theorem Scale.subthermal (s : Scale L N g h) {β : ℝ} (hb : 2^17*h^2 ≤ β) :
    h^2 * (avg g β⁻¹ (H L N g) + 6*N) ≤ (1/2 + 1/1000*g)*N := by
  have hh := pow_pos s.pos 2
  have hp : 0 < β := by linarith
  have hk := (s.kinetic_thermal (by linarith : h^2 ≤ β)).1
  have he := entropy_box L N g β⁻¹ (a := h^2) s.pos le_rfl
  rw [s.volume_eq,entropy_thermal _ _ _ hp] at he
  have hi : 7/2 * (g*h^2*N)/h^3 ≤ g*N := by
    rw [div_le_iff₀ (pow_pos s.pos 3)]
    have h₀ := s.coupling
    linarith only [mul_nonneg (sub_nonneg.mpr s.size)
      (by positivity : 0 ≤ g*h^2*N),show 0 ≤ g*h^2*N by positivity]
  have hj : β*(avg g β⁻¹ (H L N g)+6*N) ≤ β*(g*rho L N*N/2)+9*g*N := by
    have h := logZ_trial L N g hp
    rw [trial_rho] at h
    have ht := s.coupling
    have hv := volume_pos L
    linarith only [he,hi,h,mul_le_mul_of_nonneg_left hk hh.le,s.rescaled,
      show 0 ≤ β*(g*N/(2*volume L)) by positivity]
  apply le_of_mul_le_mul_left _ hp
  have hg := s.coupling
  linarith only [mul_le_mul_of_nonneg_left hj hh.le,
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ g*N),show 0 ≤ h^2*g*N by positivity,
    congrArg (fun z => z*β*N) s.identity]

theorem Scale.debt_bound (s : Scale L N g h) (hn : 249/1000*h ≤ n) (hl : n ≤ L+3)
    (hu : (n:ℝ) ≤ h/4) {β : ℝ} (hb : 2^17*h^2 ≤ β) :
    999/1000 * cellFraction L N n g β⁻¹ * N + 7/8*h^2*kinetic L N g β⁻¹ ≤
      816/1000*g*N := by
  have hd := mul_le_mul_of_nonneg_right (show (999:ℝ)/1000 ≤ 1-4/5*g by linarith [s.small])
    (mul_nonneg (fraction_nn L N n g β⁻¹) (Nat.cast_nonneg N))
  linarith only [hd,s.debt_lower hn hl hu β⁻¹,s.subthermal hb]

theorem Scale.fraction_bound (s : Scale L N g h) (hn : 249/1000*h ≤ n) (hl : n ≤ L+3)
    (hu : (n:ℝ) ≤ h/4) {β : ℝ} (hb : 2^17*h^2 ≤ β) :
    cellFraction L N n g β⁻¹ ≤ 123/10^10 := by
  have ht : 0 ≤ kinetic L N g β⁻¹ := sum_nonneg fun _ _ => sub_nonneg.mpr (dia_le _ _ _ _ _)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by exact_mod_cast s.number)
  linarith only [s.debt_bound hn hl hu hb,mul_nonneg (sq_nonneg h) ht,
    mul_le_mul_of_nonneg_right s.small (Nat.cast_nonneg (α := ℝ) N),
    Nat.cast_nonneg (α := ℝ) N]

end

section

variable {n : ℕ} {h g : ℝ}

theorem log_total_gain (L N : ℕ) (g β : ℝ) {r : ℝ} (hr : 0 < r) :
    Real.log (sectorZ L N g r) - Real.log (sectorZ L N g β) ≤
      (β-r) * (avg g r⁻¹ (H L N g) + 6*N) := by
  have hi : (1 : Op L N)ᵀ * 1 = 1 := by simp
  have he := entropy_variational hi (prob_nonneg (energies L N g) r⁻¹)
    (prob_sum _ _) (energies L N g) β
  have hx : logPartition (energies L N g) β = Real.log (Z L N g β) := by
    rw [Z_sum,logPartition]
  rw [entropy_thermal L N g hr,hx] at he
  simp [Matrix.one_apply] at he
  rw [sectorZ,sectorZ,ext_total,ext_total,Real.log_mul (Real.exp_pos _).ne'
    (Z_strict _ _ _ _).ne',Real.log_mul (Real.exp_pos _).ne' (Z_strict _ _ _ _).ne',
    Real.log_exp,Real.log_exp]
  rw [avg_energy] at he ⊢
  linarith only [he]

def scaleGap (h : ℝ) := innerTick h + innerTick h

def marginalInfo (L N : ℕ) (g β t : ℝ) :=
  Real.log (sectorZ L N g (β-t)) - Real.log (sectorZ L N g β) -
    t*g*testAvg g β 0 (@pairs L N)

theorem Scale.margin (s : Scale L N g h) (hn : 249/1000*h ≤ n) (hl : n ≤ L+3)
    (hu : (n:ℝ) ≤ h/4) {β : ℝ} (hb : 2^18*h^2 ≤ β) :
    marginalInfo L N g β (scaleGap h) + 1/4*cellFraction L N n g β⁻¹ * N ≤
      35/10^10 * N := by
  have hh := pow_pos s.pos 2
  have he : scaleGap h = h^2/4 := by unfold scaleGap innerTick;ring
  have hp : 0 < β := by linarith
  have ht : 2^17*h^2 ≤ β-scaleGap h := by linarith
  have h₁ := log_total_gain L N g β (show 0 < β-scaleGap h by linarith)
  rw [sub_sub_cancel] at h₁
  have h₂ := s.subthermal ht
  have h₃ := s.debt_bound hn hl hu (by linarith : 2^17*h^2 ≤ β)
  have h₄ := s.debt_lower hn hl hu β⁻¹
  have hd := mul_le_mul_of_nonneg_right (show (999:ℝ)/1000 ≤ 1-4/5*g by linarith [s.small])
    (mul_nonneg (fraction_nn L N n g β⁻¹) (Nat.cast_nonneg N))
  have hk := congrArg (fun a => h^2*a) (kinetic_split L N g hp)
  unfold marginalInfo
  rw [he] at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃,h₄,hd,hk,mul_nonneg (fraction_nn L N n g β⁻¹) (Nat.cast_nonneg N),
    Nat.cast_nonneg (α := ℝ) N,mul_le_mul_of_nonneg_right s.small (Nat.cast_nonneg (α := ℝ) N)]

end

end BH

end

/-!
## Uniform relative entropy budget for the discrete marked laws
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

theorem read_floor (L N : ℕ) {β r : ℝ} (hg : 0 ≤ g) (hr : 0 < r) (hb : r ≤ β)
    {c : ℝ} (hc : c < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ i : MomentPair n, ∀ F : Fock L N → ℝ, (∀ m, 0 ≤ F m) →
      c * (sectorZ L N g β * testAvg g β 0 F) ≤
      (runFilm L hg hr.le n).closed (bare L N g (β-r)) (fun a => F (pack (seen L i a))) := by
  filter_upwards [cut_sandwich L N hg hr hb (sub_pos.mpr hc)] with n hn
  intro i F hF
  rw [read_mass,← trace_avg,← (stamp_diag F).stamp,← closure_trace]
  simp only [Matrix.trace,diag_apply,mul_diagonal,Finset.mul_sum]
  apply sum_le_sum
  intro X _
  rw [← mul_assoc]
  have ht := (hn X X _ (instant_le i)).1
  rw [sub_sub_cancel] at ht
  exact mul_le_mul_of_nonneg_right ht (hF _)

theorem read_fee (L : ℕ) {t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (A : Family (Film L n) N) :
    pairSum (slice L hg ht n).cost A =
    ∑ i : MomentPair n, g*t/2 * pairs (pack (seen L i A)) := by
  have he (j k : Fin N) : (if j=k then 0 else (slice L hg ht n).cost (A j) (A k)) =
      ∑ i : MomentPair n, g*t/2 * (if j=k then 0 else
        sameSite (readAt L i (A j)) (readAt L i (A k))) := by
    by_cases h : j=k <;> simp [h,fee_sum]
  simp only [pairSum,he]
  simp_rw [sum_comm (s := (univ : Finset (Fin N))) (t := (univ : Finset (MomentPair n)))]
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [← mul_sum]
  have hx := partners_sum (seen L i A)
  simp only [partners,seen,Function.comp_apply] at hx
  rw [hx,seen]
  ring

end

section

variable {n : ℕ} {h g : ℝ}

theorem fee_floor (L N : ℕ) {β r : ℝ} (hg : 0 ≤ g) (hr : 0 < r) (hb : r ≤ β)
    {c : ℝ} (hc : c < 1) :
    ∀ᶠ n : ℕ in atTop, c * (r*g*(sectorZ L N g β * testAvg g β 0 (@pairs L N))) ≤
      (runFilm L hg hr.le n).closed (bare L N g (β-r))
        (pairSum (runFilm L hg hr.le n).cost) := by
  filter_upwards [read_floor L N hg hr hb hc,eventually_gt_atTop 0] with n hn hn'
  have he : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have hs := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hn i pairs pairs_nonneg) (show 0 ≤ g*(r/n)/2 by positivity)
  apply le_trans _ (hs.trans_eq ?_)
  · rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact le_of_eq (by push_cast;field_simp)
  simp only [Segment.closed,runFilm,read_fee,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem MatLimit.above {X Y : Type} [Fintype X] [Fintype Y]
    {m : ℕ → Matrix X Y ℝ} {M : Matrix X Y ℝ} (he : MatLimit m M)
    (hp : ∀ i j, 0 < M i j) {c : ℝ} (hc : c < 1) :
    ∀ᶠ n in atTop, ∀ i j, c*M i j ≤ m n i j := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  exact (he i j).eventually (eventually_ge_nhds
    (mul_lt_of_lt_one_left (hp i j) hc))

theorem Segment.compare_floor {Ω : Type} [Fintype Ω] (S : Segment L Ω)
    {M : Op L N} {D : Raw L N} {c : ℝ} (hD : ∀ i j, c * closure M i j ≤ D i j)
    {f : Family Ω N → ℝ} (hf : ∀ A, 0 ≤ f A) :
    c * S.closed M f ≤ (D * S.measure N f).trace := by
  rw [closed_trace,← closure_trace]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right (hD i j)
  rw [measure_apply]
  exact sum_nonneg fun A _ => mul_nonneg (hf A) (S.fixed_nn _ _ _)

end

section

variable {n : ℕ} {h g : ℝ}

variable {Ω : Type} [Fintype Ω] (S : Segment L Ω)

theorem Segment.fork_fee {M : Op L N} (hm : Mᵀ = M) :
    S.fork.closed M (pairSum S.fork.cost) =
    2 * (S.reverse.matrix N * closure M * S.measure N (pairSum S.cost)).trace := by
  have he (A : Family (Ω × Ω) N) : pairSum S.fork.cost A =
      pairSum S.cost (Prod.fst ∘ A) + pairSum S.cost (Prod.snd ∘ A) :=
    pairSum_add (Ω := Ω × Ω) (fun a b => S.cost a.1 b.1) (fun a b => S.cost a.2 b.2) A
  rw [← Segment.fork_first, two_mul]
  conv_rhs => rhs;rw [← Segment.fork_side S hm]
  simp only [Segment.closed,he,add_mul,sum_add_distrib]

theorem run_fee (L N : ℕ) {β r : ℝ} (hg : 0 ≤ g) (hr : 0 < r) (hb : r+r < β)
    {c : ℝ} (hn : 0 ≤ c) (hc : c < 1) :
    ∀ᶠ n : ℕ in atTop, c^2 * ((r+r)*g*(sectorZ L N g β * testAvg g β 0 (@pairs L N))) ≤
      (runFilm L hg hr.le n).fork.closed (bare L N g (β-(r+r)))
        (pairSum (runFilm L hg hr.le n).fork.cost) := by
  have ht := ((film_limit L hg hr).reverse N).mul
    (MatLimit.const (closure (bare L N g (β-(r+r)))))
  rw [paths_closure,show r+(β-(r+r))=β-r by ring] at ht
  filter_upwards [ht.above (closure_pos _ (by linarith)) hc,fee_floor L N hg hr
    (by linarith : r ≤ β) hc] with n hx hy
  rw [Segment.fork_fee _ (bare_symm _ _ _ _)]
  have hz := (runFilm L hg hr.le n).compare_floor hx
    (pairSum_nn (runFilm L hg hr.le n).repels)
  linarith only [hz,mul_le_mul_of_nonneg_left hy hn]

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

theorem near_square (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ a-b ≤ c^2*a := by
  have hf : Continuous (fun c : ℝ => c^2*a) := by fun_prop
  have he : ∀ᶠ c in 𝓝[<] (1:ℝ), 0 ≤ c ∧ c < 1 ∧ a-b ≤ c^2*a := by
    filter_upwards [(eventually_ge_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin,
      hf.continuousAt.eventually (eventually_ge_nhds
        (show a-b < (1:ℝ)^2*a by linarith)) |>.filter_mono nhdsWithin_le_nhds]
      with c h₀ h₁ h₂
    exact ⟨h₀,h₁,h₂⟩
  exact he.exists

def Board.logOdds (D : Board L h ι) (F : Frame L n h g) (β x : ℝ) (m : Fock L N)
    (A : Family (Report L n ι) N) :=
  D.observe F (pathLog g β x (innerTick h) m) A - pairSum (D.core F).cost A

def Board.charge (D : Board L h ι) (F : Frame L n h g) (N : ℕ) (β x : ℝ) :=
  ∑ m : Fock L N, ∑ A, D.logOdds F β x m A * D.assemble F β x m A

theorem Board.charge_eq (D : Board L h ι) (F : Frame L n h g) (N : ℕ) (β x : ℝ) :
    D.charge F N β x =
    (∑ m : Fock L N, tripleSum (F.inner.seg.matrix N) (boltz g (x-innerTick h) m)
        (boltz g (β-x-innerTick h) m) (pathLog g β x (innerTick h) m)) -
    F.inner.seg.fork.closed (bare L N g (β-(innerTick h+innerTick h)))
      (pairSum F.inner.seg.fork.cost) := by
  simp only [Board.charge,Board.logOdds,sub_mul,sum_sub_distrib,D.assemble_sum]
  congr 1
  rw [sum_comm]
  simp only [← mul_sum,D.archive_eq]
  exact F.inner.seg.fork.dye_closed (D.paint F) _ (pairSum F.inner.seg.fork.cost)

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

theorem Board.charge_bound (D : Board L h ι) (s : Scale L N g h) {β x : ℝ}
    (hx : 2*h^2 ≤ x) (hb : 2*h^2 ≤ β-x) :
    ∀ᶠ n in atTop, ∀ F : Frame L n h g, D.charge F N β x ≤
      1/4000000 * N * sectorZ L N g β := by
  have hr : 0 < innerTick h := by linarith only [(tick_sizes s.size).1]
  have hb' : innerTick h + innerTick h < β := by
    unfold innerTick;linarith only [hx,hb,pow_pos s.pos 2]
  let v := (N:ℝ)*sectorZ L N g β
  have hv : 0 < v := mul_pos (Nat.cast_pos.mpr s.number) (sector_pos _ _ _ _)
  let e := v/10^9
  have he : 0 < e := by unfold e;positivity
  let r := innerTick h
  let a := (r+r)*g*(sectorZ L N g β * testAvg g β 0 (@pairs L N))
  obtain ⟨c,hn,hc,hk⟩ := near_square a he
  let K := runFilm L s.coupling.le hr.le
  let logpart (n : ℕ) := ∑ m : Fock L N, tripleSum ((K n).matrix N) (boltz g (x-r) m)
    (boltz g (β-x-r) m) (pathLog g β x r m)
  have ht : Tendsto logpart atTop (𝓝 (infoBill L N g β x r + a)) := by
    rw [infoBill,show ∀ z : ℝ, z - (r+r)*g*(sectorZ L N g β * testAvg g β 0 (@pairs L N)) + a =
      z from fun z => sub_add_cancel z a,← triple_logs]
    exact tendsto_finsetSum _ fun m _ => (film_limit L s.coupling.le hr N).triples _ _ _
  filter_upwards [run_fee L N s.coupling.le hr hb' hn hc,
    ht.eventually (eventually_le_nhds (lt_add_of_pos_right _ he))] with n hq hy F
  rw [D.charge_eq]
  change logpart n - (K n).fork.closed (bare L N g (β-(r+r))) (pairSum (K n).fork.cost) ≤ _
  change c^2*a ≤ (K n).fork.closed (bare L N g (β-(r+r))) (pairSum (K n).fork.cost) at hq
  have hu : infoBill L N g β x r ≤ 16*g*v := by
    rw [show 16*g*v = 16*g*N*sectorZ L N g β by unfold v;ring]
    exact s.information hx hb
  change _ ≤ 1/4000000 * N * sectorZ L N g β
  rw [mul_assoc (1/4000000:ℝ)]
  change _ ≤ 1/4000000 * v
  unfold e at hy
  linarith only [show a-v/10^9 ≤ c^2*a from hk,hq,hy,hu,
    mul_le_mul_of_nonneg_right s.small hv.le,hv]

end

end BH

end

/-!
## Sharp entropy comparison after marginalizing the exterior observation
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

theorem likelihood_pay {a b k : ℝ} (ha : 0 ≤ a) (h : a ≤ Real.exp k * b) (u : ℝ) :
    u*a + a ≤ k*a + Real.exp u*b := by
  have he := mul_le_mul_of_nonneg_left h (Real.exp_pos (u-k)).le
  rw [← mul_assoc,← Real.exp_add,sub_add_cancel] at he
  linarith only [he,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u-k)) ha]

def rawCut (L N : ℕ) (g r : ℝ) (X : Labels L N) := closure (bare L N g r) X X

theorem rawCut_pos (g : ℝ) {r : ℝ} (hr : 0 < r) (X : Labels L N) :
    0 < rawCut L N g r X := closure_pos g hr _ _

theorem rawCut_sum (L N : ℕ) (g r : ℝ) : ∑ Y, rawCut L N g r Y = sectorZ L N g r := by
  have h := joint_sum L N g r 0
  rw [sum_comm] at h
  simp only [joint,boltz_fuse,sub_add_cancel] at h
  exact h

def linkage (L N : ℕ) (g β r : ℝ) (Y : Labels L N) :=
  sectorZ L N g β / sectorZ L N g r * rawCut L N g r Y

theorem linkage_total (L N : ℕ) (g β r : ℝ) :
    ∑ Y, linkage L N g β r Y = sectorZ L N g β := by
  simp only [linkage,← mul_sum,rawCut_sum,div_mul_cancel₀ _ (sector_pos _ _ _ _).ne']

theorem closure_schwarz (g r : ℝ) (X Y : Labels L N) :
    (closure (bare L N g r) X Y)^2 ≤ rawCut L N g r X * rawCut L N g r Y := by
  have ht := sum_mul_sq_le_sq_mul_sq univ (fun i => boltz g (r/2) i X)
    (fun i => boltz g (r/2) i Y)
  simp only [sq,boltz_fuse,add_halves] at ht
  rw [← closure_symm (bare_symm _ _ _ _),transpose_apply,sq]
  exact ht

end

section

def ledger (g β r : ℝ) : Records L N := fun U Y W =>
  (Real.log (rawCut L N g r U) + Real.log (rawCut L N g r W))/2 -
    Real.log (rawCut L N g r Y) + (Real.log (sectorZ L N g r) - Real.log (sectorZ L N g β))

theorem closure_ledger (g β : ℝ) {r : ℝ} (hr : 0 < r) (U Y W : Labels L N) :
    closure (bare L N g r) W U ≤ Real.exp (ledger g β r U Y W) * linkage L N g β r Y := by
  have hz := sector_pos L N g β
  have hz' := sector_pos L N g r
  have hi := rawCut_pos g hr Y
  have hw := rawCut_pos g hr W
  have hu := rawCut_pos g hr U
  have hp := closure_pos g hr W U
  have he := Real.log_le_log (pow_pos hp 2) (closure_schwarz g r W U)
  rw [Real.log_pow,Nat.cast_ofNat,Real.log_mul hw.ne' hu.ne'] at he
  rw [linkage,← Real.log_le_log_iff hp (mul_pos (Real.exp_pos _) (mul_pos (div_pos hz hz') hi)),
    Real.log_mul (Real.exp_pos _).ne' (mul_pos (div_pos hz hz') hi).ne',Real.log_exp,ledger,
    Real.log_mul (div_pos hz hz').ne' hi.ne',Real.log_div hz.ne' hz'.ne']
  linarith only [he]

def mergeSum (C : Raw L N) (g β t : ℝ) (f : Records L N) :=
  ∑ m : Fock L N, tripleSum C (boltz g (β/2-t) m) (boltz g (β-β/2-t) m) f

theorem merged_center (g β x : ℝ) (f : Field L N) :
    (∑ m, ∑ Y, f Y * joint g β x m Y) = ∑ Y, f Y * rawCut L N g β Y := by
  rw [sum_comm]
  simp only [joint,← mul_sum,boltz_fuse,sub_add_cancel,rawCut]

theorem merge_ledger (L N : ℕ) (g β t r : ℝ) :
    mergeSum (paths L N g t) g β t (ledger g β r) =
      (Real.log (sectorZ L N g r) - Real.log (sectorZ L N g β)) * sectorZ L N g β := by
  let f := fun Y => Real.log (rawCut L N g r Y)
  let c := Real.log (sectorZ L N g r) - Real.log (sectorZ L N g β)
  let F := mergeSum (paths L N g t) g β t
  have hr : F (ledger g β r) =
      (F (fun U _ _ => f U) + F (fun _ _ W => f W))/2 - F (fun _ Y _ => f Y) +
      F (fun _ _ _ => c) := by
    simp only [F,mergeSum,tripleSum,ledger,f,c,add_mul,div_mul_eq_mul_div,sub_mul,
      sum_add_distrib,sum_sub_distrib,← sum_div]
  apply hr.trans
  simp only [F,mergeSum,triple_first,triple_last,triple_center,merged_center]
  simp only [← mul_sum,rawCut_sum,c]
  ring

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def original (A : Family (Report L n ι) N) := ∏ i, (D.core F).w (A i)

theorem original_nn (A : Family (Report L n ι) N) : 0 ≤ D.original F A :=
  prod_nonneg fun _ _ => (D.core F).nonneg _

theorem assemble_factor {β x : ℝ} (hx : 2*h^2 ≤ x) (hb : 2*h^2 ≤ β-x)
    (m : Fock L N) (A : Family (Report L n ι) N) :
    D.assemble F β x m A =
      Real.exp (D.logOdds F β x m A) * (D.original F A * joint g β x m (F.inspect A)) := by
  have hp := pow_pos F.pos 2
  have hr : 0 < x-innerTick h := by unfold innerTick;linarith
  have ht : 0 < β-x-innerTick h := by unfold innerTick;linarith
  have hi : 0 < x := by linarith
  have hj : 0 < β-x := by linarith
  rw [assemble,Segment.weighed,Segment.value,logOdds,observe,pathLog,original,joint,
    Real.exp_sub,Real.exp_sub,Real.exp_sub,Real.exp_add,
    Real.exp_log (boltz_pos g hr _ _),Real.exp_log (boltz_pos g ht _ _),
    Real.exp_log (boltz_pos g hi _ _),Real.exp_log (boltz_pos g hj _ _),Real.exp_neg]
  have hd := boltz_pos g hi m (F.inspect A)
  have he := boltz_pos g hj m (F.inspect A)
  field_simp

def viewLog (β : ℝ) (A : Family (Report L n ι) N) :=
  D.observe F (BH.ledger g β (β-scaleGap h)) A - pairSum (D.core F).cost A

theorem archive_factor {β : ℝ} (hb : scaleGap h < β) (A : Family (Report L n ι) N) :
    D.archive F β A ≤ Real.exp (D.viewLog F β A) *
      (D.original F A * linkage L N g β (β-scaleGap h) (F.inspect A)) := by
  let t := (D.core F).start A
  let w := (D.core F).finish A
  have hu : 0 ≤ (D.core F).value A := (D.core F).value_nn A
  apply (mul_le_mul_of_nonneg_left
    (closure_ledger g β (sub_pos.mpr hb) t (F.inspect A) w) hu).trans_eq
  rw [viewLog,sub_eq_add_neg _ (pairSum _ _),Real.exp_add,Segment.value,observe,original]
  unfold t w
  ring

theorem archive_test (β : ℝ) (f : Records L N) :
    (∑ A, D.observe F f A * D.archive F β A) =
    mergeSum (F.inner.seg.matrix N) g β (innerTick h) f := by
  simp_rw [← D.archive_eq F β (β/2),mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => D.assemble_sum F β (β/2) m f

theorem archive_cost (β : ℝ) :
    (∑ A : Family (Report L n ι) N, pairSum (D.core F).cost A * D.archive F β A) =
    F.inner.seg.fork.closed (bare L N g (β-(innerTick h+innerTick h)))
      (pairSum F.inner.seg.fork.cost) :=
  F.inner.seg.fork.dye_closed (D.paint F) _ (pairSum F.inner.seg.fork.cost)

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

theorem Board.archive_bound (D : Board L h ι) (s : Scale L N g h) {β : ℝ}
    (hb : 2^18*h^2 ≤ β) {k : ℕ} (hn : 249/1000*h ≤ k) (hl : k ≤ L+3) (hu : (k:ℝ) ≤ h/4) :
    ∀ᶠ n in atTop, ∀ F : Frame L n h g,
      (∑ A : Family (Report L n ι) N, D.viewLog F β A * D.archive F β A) ≤
        (36/10^10 - 1/4 * cellFraction L N k g β⁻¹) * N * sectorZ L N g β := by
  let r := innerTick h
  have hr : 0 < r := by unfold r;linarith only [(tick_sizes s.size).1]
  have hb' : r+r < β := by unfold r innerTick;linarith only [hb,pow_pos s.pos 2]
  let z := sectorZ L N g β
  have hz := sector_pos L N g β
  let e := (N:ℝ)*z/10^11
  have he : 0 < e := by unfold e z;have := s.number;positivity
  let a := (r+r)*g*(z * testAvg g β 0 (@pairs L N))
  obtain ⟨c,hc,hc',hk⟩ := near_square a he
  let K := runFilm L s.coupling.le hr.le
  let logpart (n : ℕ) := mergeSum ((K n).matrix N) g β r (BH.ledger g β (β-(r+r)))
  have ht : Tendsto logpart atTop (𝓝 ((Real.log (sectorZ L N g (β-(r+r))) - Real.log z)*z)) := by
    rw [show z = sectorZ L N g β from rfl,← merge_ledger L N g β r (β-(r+r))]
    exact tendsto_finsetSum _ fun m _ => (film_limit L s.coupling.le hr N).triples _ _ _
  filter_upwards [run_fee L N s.coupling.le hr hb' hc hc',
    ht.eventually (eventually_le_nhds (lt_add_of_pos_right _ he))] with n hq hy F
  simp only [Board.viewLog,sub_mul,sum_sub_distrib,D.archive_test,D.archive_cost]
  change logpart n - (K n).fork.closed (bare L N g (β-(r+r))) (pairSum (K n).fork.cost) ≤ _
  change c^2*a ≤ (K n).fork.closed (bare L N g (β-(r+r))) (pairSum (K n).fork.cost) at hq
  have hw := mul_le_mul_of_nonneg_right (s.margin hn hl hu hb) hz.le
  unfold marginalInfo scaleGap at hw
  have hj := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hz.le
  unfold a e at *
  unfold z r at *
  linarith only [hw,hy,hq,hk,hj]

end

end BH

end

/-!
## The reference mark rate is independent of the site in a cell
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

def seedMass (L : ℕ) (h a : ℝ) :=
  a * ∑ u : Site L, ∑ v : Site L, pinLaw h u v

theorem seed_lower {a : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (ha : 0 ≤ a) :
    a*(204/100) ≤ seedMass L h a :=
  mul_le_mul_of_nonneg_left (pinLaw_total hh hl) ha

theorem Plot.seed_total (T : Plot L h) :
    ∑ u, ∑ v, T.seed u v = seedMass L h T.rate := by
  simp only [seed,seedMass,← mul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.subRight T.center) (fun u => ∑ v : Site L, pinLaw h u v)]
  exact sum_congr rfl fun u _ => Equiv.sum_comp (Equiv.subRight T.center)
    (fun v => pinLaw h (u-T.center) v)

namespace Frame

variable (F : Frame L n h g)

def pairFrom (y : Site L) (a : Film L n × Film L n) :=
  if F.inner.seg.dst a.1 = y then F.inner.seg.fork.w a else 0

theorem from_nn (y : Site L) (a : Film L n × Film L n) :
    0 ≤ F.pairFrom y a := by
  rw [pairFrom]
  split
  · exact F.inner.seg.fork.nonneg _
  exact le_rfl

theorem single_from (y : Site L) :
    ∑ a, (if F.inner.seg.dst a = y then F.inner.seg.w a else 0) = 1 := by
  have hx := walk_row F.inner.t y
  simp_rw [walk_symm F.inner.t y] at hx
  rw [← F.inner.single] at hx
  simp only [Segment.single,of_apply,Segment.trialPath,one_mul] at hx
  rw [sum_comm] at hx
  convert hx using 1
  apply sum_congr rfl
  intro a _
  simp [ite_and,eq_comm (a := y)]

theorem from_sum (y : Site L) : ∑ a, F.pairFrom y a = 1 := by
  have he (a b : Film L n) : F.pairFrom y (a,b) =
      (if F.inner.seg.dst a = y then F.inner.seg.w a else 0) *
      (if F.inner.seg.dst b = y then F.inner.seg.w b else 0) := by
    rw [pairFrom,Segment.fork_weight]
    dsimp only
    by_cases ha : F.inner.seg.dst a = y <;> simp [ha,eq_comm (a := y)]
  simp only [Fintype.sum_prod_type,he,← mul_sum,F.single_from,mul_one]

end Frame

end

section

variable {n : ℕ} {h g : ℝ}

namespace Plot

variable (T : Plot L h) (F : Frame L n h g)

theorem tint_spot {y : Site L} (hy : y ∈ T.area) (a b : Film L n) :
    F.pairFrom y (a,b) * T.tint F a b =
    ∑ u, ∑ v, T.seed u v * F.inner.fly u y a * F.inner.fly v y b := by
  let u := F.inner.seg.src a
  let v := F.inner.seg.src b
  have he : ∀ x z : Site L, x ≠ z → ∀ r : Film L n, F.inner.seg.src r = z →
      F.inner.fly x y r = 0 := by
    intro x z hx r hr
    by_contra hn
    exact hx ((F.inner.fly_stays (lt_of_le_of_ne (F.inner.fly_nn _ _ _) (Ne.symm hn))).1.symm.trans hr)
  rw [sum_eq_single u, sum_eq_single v]
  · rw [Frame.pairFrom,ite_mul,zero_mul,T.tint_identity]
    dsimp only
    by_cases ha : F.inner.seg.dst a = y
    · rw [ite_eq_left ha,sum_eq_single_of_mem y hy]
      intro w _ hw
      have hf : F.inner.fly u w a = 0 := by
        rw [Arc.fly,Arc.openPath,Segment.trialPath,ite_eq_right (fun h => hw (h.2.trans ha)),zero_div]
      change T.seed u v * F.inner.fly u w a * _ = _
      rw [hf,mul_zero,zero_mul]
    rw [ite_eq_right ha,Arc.fly,Arc.openPath,Segment.trialPath,
      ite_eq_right (fun h => ha h.2.symm),zero_div,mul_zero,zero_mul]
  · intro w _ hw
    rw [he _ _ hw b rfl,mul_zero]
  · simp
  · intro w _ hw
    simp only [he _ _ hw a rfl,mul_zero,zero_mul,sum_const_zero]
  simp

theorem tint_mass {y : Site L} (hy : y ∈ T.area) :
    ∑ a : Film L n × Film L n, F.pairFrom y a * T.tint F a.1 a.2 = seedMass L h T.rate := by
  rw [← T.seed_total]
  simp only [Fintype.sum_prod_type,T.tint_spot F hy]
  simp_rw [sum_comm (s := (univ : Finset (Film L n))) (t := (univ : Finset (Site L)))]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rcases (T.seed_nn u v).eq_or_lt with hv|hv
  · simp [← hv]
  have h₀ := T.seed_eligible hv
  have h₁ := F.inner.fly_total (F.inner_fit h₀.1 (T.inside y hy)).1
  have h₂ := F.inner.fly_total (F.inner_fit h₀.2 (T.inside y hy)).1
  simp only [← mul_sum,h₁,h₂,mul_one]

end Plot

end

section

variable {n : ℕ} {h g : ℝ}

theorem coarse_bell (L : ℕ) {b : ℝ} (hh : 5000 ≤ h) (hb : 12/5 ≤ b) (h' : b ≤ 3)
    (a : Vec3) :
    ∑ z : Site L, bell b (point h z - a) ≤ (1146/1000*h)^3 := by
  apply bell_sum
  intro x
  apply (line_ceiling L hh (by linarith) (by linarith)
    (by norm_num : (0:ℝ) ≤ 1145/1000) (by linarith only [hb,Real.pi_lt_d4]) x).trans
  linarith only [hh]

theorem seed_upper (L : ℕ) {a : ℝ} (hh : 5000 ≤ h) (ha : 0 ≤ a) :
    seedMass L h a ≤ a*(227/100) := by
  apply mul_le_mul_of_nonneg_left _ ha
  have hp : 0 < h := by linarith
  simp only [pinLaw,← sum_div]
  rw [div_le_iff₀ (by positivity),sum_comm]
  have h₀ := coarse_bell L hh (by norm_num : (12:ℝ)/5 ≤ 12/5) (by norm_num) 0
  rw [show (∑ z : Site L, bell (12/5) (point h z - 0)) =
      ∑ z : Site L, bell (12/5) (point h z) by simp] at h₀
  apply le_trans _ ((mul_le_mul_of_nonneg_left h₀
    (pow_nonneg (by positivity : 0 ≤ 1146/1000*h) 3)).trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro v _
    have ht := coarse_bell L hh (by norm_num : (12:ℝ)/5 ≤ 5/2) (by norm_num)
      (-((1/5:ℝ) • point h v))
    apply le_trans _ (mul_le_mul_of_nonneg_right ht (bell_pos _ _).le)
    rw [sum_mul]
    apply sum_le_sum
    intro u _
    rw [sub_neg_eq_add]
    split
    · exact le_rfl
    exact (jointScore_pos _ _).le
  linarith only [show 0 ≤ h^6 by positivity]

theorem Plot.seed_range (T : Plot L h) (F : Frame L n h g) :
    T.rate*(204/100) ≤ seedMass L h T.rate ∧ seedMass L h T.rate ≤ T.rate*(227/100) :=
  ⟨seed_lower F.size F.room T.rate_nn,seed_upper L F.size T.rate_nn⟩

end

end BH

end

/-!
## Transfer of simultaneous tests under the conditional independent path law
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

def launch (y : Site L) (a : Report L n ι) :=
  F.pairFrom y a.1 * (D.paint F).law a.1 a.2

theorem launch_nn (y : Site L) (a : Report L n ι) : 0 ≤ D.launch F y a :=
  mul_nonneg (F.from_nn _ _) (D.paint F |>.law_nn _ _)

theorem launch_sum (y : Site L) : ∑ a, D.launch F y a = 1 := by
  simp only [launch,Fintype.sum_prod_type,← mul_sum,Dye.law_one,mul_one,F.from_sum]

theorem launch_at (y : Site L) (a : Report L n ι) :
    D.launch F y a = if F.spot a = y then (D.core F).w a else 0 := by
  rw [launch,Frame.pairFrom,ite_mul,zero_mul]
  rfl

theorem launch_out {y : Site L} {a : Report L n ι} (ha : 0 < D.launch F y a) :
    F.spot a = y := by
  by_contra he
  rw [launch_at,ite_eq_right he] at ha
  exact lt_irrefl _ ha

def reference (Y : Labels L N) (A : Family (Report L n ι) N) :=
  ∏ i, D.launch F (Y i) (A i)

theorem reference_eq (Y : Labels L N) (A : Family (Report L n ι) N) :
    D.reference F Y A = if F.inspect A = Y then D.original F A else 0 := by
  simp only [reference,launch_at,prod_ite_zero,mem_univ,forall_const,Frame.inspect,
    funext_iff,Function.comp_apply,original]

theorem reference_nn (Y : Labels L N) (A : Family (Report L n ι) N) :
    0 ≤ D.reference F Y A := prod_nonneg fun _ _ => D.launch_nn _ _ _

theorem reference_eq_sum (P : Field L N)
    (w : Labels L N → Family (Report L n ι) N → ℝ) :
    (∑ Y, P Y * ∑ A, w Y A * D.reference F Y A) =
    (∑ A, w (F.inspect A) A * (D.original F A * P (F.inspect A))) := by
  simp only [Finset.mul_sum,D.reference_eq,mul_ite,mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  exact sum_congr rfl fun A _ => by ring

theorem active_prob (k : ι) {y : Site L} (hy : y ∈ (D.target k).area) :
    ∑ a, (if a.2 = some k then (1:ℝ) else 0) * D.launch F y a =
      seedMass L h (D.target k).rate := by
  simp only [launch,Fintype.sum_prod_type,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,
    ite_true]
  have he := (D.target k).tint_mass F hy
  rw [Fintype.sum_prod_type] at he
  exact he

end Board

end

section

variable {Ω K : Type} [Fintype Ω]

def excesses (I : Finset K) (d : ℝ) (u : K → ℝ) :=
  ∑ k ∈ I, max (u k-d) 0

theorem excesses_exp (I : Finset K) (d : ℝ) (u : K → ℝ) :
    Real.exp (excesses I d u) ≤ ∑ J ∈ I.powerset, ∏ k ∈ J, (Real.exp (u k-d)) := by
  rw [excesses,Real.exp_sum,← prod_one_add]
  apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro k _
  rcases le_total (u k-d) 0 with hl|hl
  · rw [max_eq_right hl,Real.exp_zero]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [max_eq_left hl]
  exact le_add_of_nonneg_left zero_le_one

theorem sum_exp_sign (I : Finset K) (d : ℝ) (u : K → Ω → ℝ) (p : Ω → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hf : ∀ J ⊆ I, ∑ a, (∏ k ∈ J, Real.exp (u k a))*p a ≤ 1) :
    ∑ a, Real.exp (excesses I d (fun k => u k a) - I.card * Real.exp (-d))*p a ≤ 1 := by
  let C := (I.card:ℝ)*Real.exp (-d)
  have hx : (∑ a, Real.exp (excesses I d (fun k => u k a)) * p a) ≤ Real.exp C := by
    apply (sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (excesses_exp I d (fun k => u k a)) (hp a)).trans
    simp only [sum_mul]
    rw [sum_comm]
    have hu : ∑ J ∈ I.powerset, ∏ _k ∈ J, Real.exp (-d) ≤ Real.exp C := by
      rw [← prod_one_add,show C = ∑ _k ∈ I, Real.exp (-d) by
        rw [sum_const,nsmul_eq_mul],Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => by
        rw [add_comm];exact Real.add_one_le_exp _)
    apply le_trans _ hu
    apply sum_le_sum
    intro J hJ
    simp only [sub_eq_add_neg,Real.exp_add,prod_mul_distrib,mul_right_comm _ (∏ _k ∈ J, _ : ℝ),
      ← sum_mul]
    exact mul_le_of_le_one_left (prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (hf J (mem_powerset.mp hJ))
  simp only [Real.exp_sub,div_mul_eq_mul_div,← sum_div]
  exact (div_le_one (Real.exp_pos C)).mpr hx

end

section

variable {Ω K : Type} [Fintype Ω]

def independentScore (u : K → Fin N → Ω → ℝ) (k : K) (A : Family Ω N) := ∑ i, u k i (A i)

theorem independent_slab (I : Finset K) (d : ℝ) (p : Fin N → Ω → ℝ)
    (u : K → Fin N → Ω → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hu : ∀ i, ∀ J ⊆ I, ∑ a, Real.exp (∑ k ∈ J, u k i a)*p i a ≤ 1) :
    ∑ A : Family Ω N, Real.exp (excesses I d (fun k => independentScore u k A) -
      I.card * Real.exp (-d)) * ∏ i, p i (A i) ≤ 1 := by
  apply sum_exp_sign I d (independentScore u) _ (fun _ => prod_nonneg fun i _ => hp i _)
  intro J hJ
  have he (A : Family Ω N) : ∏ k ∈ J, Real.exp (independentScore u k A) =
      ∏ i, Real.exp (∑ k ∈ J, u k i (A i)) := by
    simp only [independentScore,← Real.exp_sum]
    rw [sum_comm]
  simp only [he,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => Real.exp (∑ k ∈ J, u k i a) * p i a)]
  exact prod_le_one₀ (fun i _ => sum_nonneg fun a _ => mul_nonneg (Real.exp_pos _).le (hp i a))
    (fun i _ => hu i J hJ)

theorem independent_cells (I : Finset K) (d : ℝ) (p : Fin N → Ω → ℝ)
    (u : K → Fin N → Ω → ℝ) (hp : ∀ i a, 0 ≤ p i a) (ht : ∀ i, ∑ a, p i a = 1)
    (r : Fin N → K) (hs : ∀ k i, k ≠ r i → ∀ a, u k i a = 0)
    (hu : ∀ i, ∑ a, Real.exp (u (r i) i a)*p i a ≤ 1) :
    ∑ A : Family Ω N, Real.exp (excesses I d (fun k => independentScore u k A) -
      I.card * Real.exp (-d)) * ∏ i, p i (A i) ≤ 1 := by
  refine independent_slab I d p u hp fun i J _ => ?_
  by_cases h : r i ∈ J
  · have he (a) : (∑ k ∈ J, u k i a) = u (r i) i a :=
      sum_eq_single_of_mem _ h (fun k _ hk => hs k i hk a)
    simp only [he,hu]
  have he (a) : (∑ k ∈ J, u k i a) = 0 :=
    sum_eq_zero (fun k hk => hs k i (ne_of_mem_of_not_mem hk h) a)
  simp only [he,Real.exp_zero,one_mul,ht,le_refl]

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def Solvent (β q : ℝ) (N : ℕ) : Prop :=
  (∑ A : Family (Report L n ι) N, D.viewLog F β A * D.archive F β A) ≤
        q * sectorZ L N g β ∧
  (1-1/10^8)*sectorZ L N g β ≤ ∑ A : Family (Report L n ι) N, D.archive F β A ∧
  (∑ A : Family (Report L n ι) N, D.archive F β A) ≤ (1+1/10^8)*sectorZ L N g β

theorem solvent_pay {β q : ℝ} (hb : scaleGap h < β) (hp : D.Solvent F β q N)
    (f : Family (Report L n ι) N → ℝ)
    (hf : ∀ Y, ∑ A, Real.exp (f A)*D.reference F Y A ≤ 1) :
    ∑ A, f A * D.archive F β A ≤ (q+1/10^8)*sectorZ L N g β := by
  let P := linkage L N g β (β-scaleGap h)
  have h₀ (Y) : 0 ≤ P Y := mul_nonneg (div_nonneg (sector_pos _ _ _ _).le
    (sector_pos _ _ _ _).le) (rawCut_pos g (sub_pos.mpr hb) _).le
  have hs := sum_le_sum (s := univ) fun Y _ => mul_le_mul_of_nonneg_left (hf Y) (h₀ Y)
  simp only [mul_one,P,D.reference_eq_sum F _ (fun _ A => Real.exp (f A)),linkage_total] at hs
  have hu (A : Family (Report L n ι) N) : 0 ≤ D.archive F β A :=
    mul_nonneg (Segment.value_nn _ _) (closure_pos g (sub_pos.mpr hb) _ _).le
  have hh := sum_le_sum (s := univ) fun A _ => likelihood_pay (hu A) (D.archive_factor F hb A) (f A)
  rw [sum_add_distrib,sum_add_distrib] at hh
  linarith only [hs,hh,hp.1,hp.2.1]

theorem solvent_limit (s : Scale L N g h) {β : ℝ} (hb : 2^18*h^2 ≤ β)
    {k : ℕ} (hn : 249/1000*h ≤ k) (hl : k ≤ L+3) (hu : (k:ℝ) ≤ h/4) :
    ∀ᶠ n in atTop, ∀ F : Frame L n h g,
      D.Solvent F β ((36/10^10 - 1/4 * cellFraction L N k g β⁻¹)*N) N := by
  have hx : 2*h^2 ≤ β/2 := by linarith only [hb,pow_pos s.pos 2]
  filter_upwards [D.archive_bound s hb hn hl hu, D.snapshot_limit N s.coupling.le s.size hx
    (by linarith : 2*h^2 ≤ β-β/2) (by norm_num : (0:ℝ) < 1/10^8)] with n h₁ h₂ F
  have he : (∑ m : Fock L N, ∑ Y, D.snapshot F β (β/2) m Y) =
      ∑ A : Family (Report L n ι) N, D.archive F β A := by
    simp only [snapshot]
    simp_rw [sum_comm (s := (univ : Finset (Labels L N))) (t :=
      (univ : Finset (Family (Report L n ι) N)))]
    simp only [sum_ite_eq,mem_univ,ite_true]
    rw [sum_comm]
    simp only [D.archive_eq]
  have h₃ := sum_le_sum (s := univ) fun m _ => sum_le_sum (s := univ) fun Y _ => (h₂ F m Y).1
  have h₄ := sum_le_sum (s := univ) fun m _ => sum_le_sum (s := univ) fun Y _ => (h₂ F m Y).2
  simp only [he,← mul_sum,joint_sum] at h₃ h₄
  exact ⟨h₁ F,h₃,h₄⟩

end Board

end

end BH

end

/-!
## A shared budget for simultaneous shortages in a partition
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

structure District (L : ℕ) (h : ℝ) (K : Type) [Fintype K] where
  r : ℕ
  lower : 249/1000*h ≤ r
  upper : (r:ℝ) ≤ h/4
  fits : r ≤ L+3
  which : Site L → K
  start : K → Site L
  contains : ∀ k y, y - start k ∈ cube L r → which y = k
  small : ∀ k, (univ.filter (fun y => which y = k)).card ≤ (r+1)^3

namespace District

variable (P : District L h K)

def region (k : K) := univ.filter (fun y => P.which y = k)

theorem mem_region {k : K} {y : Site L} : y ∈ P.region k ↔ P.which y = k := by
  simp [region]

theorem region_sum : ∑ k, ((P.region k).card:ℝ) = volume L := by
  have he (k) : ((P.region k).card:ℝ) = ∑ y, if P.which y = k then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
  simp_rw [he]
  rw [sum_comm]
  simp [volume]

theorem lower_size (k : K) : P.r^3 ≤ (P.region k).card := by
  rw [← cube_card P.fits,← card_image_of_injective _ (Equiv.addRight (P.start k)).injective]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [P.mem_region]
  exact P.contains _ _ (by simpa)

def nominal (N : ℕ) := cellMean L N P.r

theorem nominal_floor (s : Scale L N g h) : 54*10^8 ≤ P.nominal N := by
  have hn := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (by norm_num) s.pos.le) P.lower 3) s.ρ.le
  have h₀ := s.bulk_floor
  unfold healingCount at h₀
  unfold nominal cellMean
  linarith only [hn,h₀]

theorem nominal_nn (s : Scale L N g h) : 0 < P.nominal N :=
  lt_of_lt_of_le (by norm_num) (P.nominal_floor s)

def demand (N : ℕ) (k : K) := (P.region k).card * rho L N

theorem demand_range (s : Scale L N g h) (k : K) :
    P.nominal N ≤ P.demand N k ∧ P.demand N k ≤ 10025/10000*P.nominal N := by
  have hn : 1240 ≤ (P.r:ℝ) := by linarith only [P.lower,s.size]
  constructor
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast P.lower_size k) s.ρ.le
  rw [demand,nominal,cellMean,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ s.ρ.le
  have ht : ((P.region k).card:ℝ) ≤ ((P.r:ℝ)+1)^3 := by exact_mod_cast P.small k
  apply ht.trans
  apply (pow_le_pow_left₀ (by positivity) (by linarith only [hn] :
    (P.r:ℝ)+1 ≤ (1241/1240)*P.r) 3).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem demand_sum (N : ℕ) : ∑ k, P.demand N k = N := by
  simp only [demand,← sum_mul,P.region_sum,mul_comm (volume L),rho_volume]

theorem budget_size (s : Scale L N g h) :
    (Fintype.card K:ℝ)*P.nominal N ≤ N := by
  have h := sum_le_sum (s := univ) fun k _ => (P.demand_range s k).1
  rwa [sum_const,card_univ,nsmul_eq_mul,P.demand_sum] at h

end District

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable (P : District L h K)

def living (k : K) (Y : Labels L N) :=
  ∑ i, if P.which (Y i) = k then (1:ℝ) else 0

def miss (N : ℕ) (k : K) (Y : Labels L N) :=
  underSquare (P.nominal N) (P.living k Y) / P.nominal N

theorem miss_nn (k : K) (Y : Labels L N) : 0 ≤ P.miss N k Y :=
  div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by unfold rho volume;positivity))

theorem miss_le (s : Scale L N g h) (k : K) (Y : Labels L N) :
    P.miss N k Y ≤ underSquare (P.nominal N)
      (localN (cube L P.r) (Y - fun _ => P.start k)) / P.nominal N := by
  apply div_le_div_of_nonneg_right _ (P.nominal_nn s).le
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub_left (by
      rw [localN_sum,living]
      apply sum_le_sum
      intro i _
      by_cases hx : Y i - P.start k ∈ cube L P.r
      · simp [hx,P.contains _ _ hx]
      simp [hx]
      split <;> norm_num) _) le_rfl) 2

theorem mean_miss (s : Scale L N g h) {β : ℝ} (hb : 0 < β) (k : K) :
    rawAvg g β⁻¹ (P.miss N k) ≤ cellFraction L N P.r g β⁻¹ * P.nominal N := by
  let f := fun Y : Labels L N => underSquare (P.nominal N) (localN (cube L P.r) Y)
  have h₀ := P.nominal_nn s
  have he : cellFraction L N P.r g β⁻¹ * P.nominal N = rawAvg g β⁻¹
      (fun X => f (X - fun _ => P.start k)) / P.nominal N := by
    rw [rawAvg_moved]
    change localDebt L N P.r g β⁻¹ / (P.nominal N)^2 * P.nominal N = localDebt L N P.r g β⁻¹ / _
    field_simp
  rw [he,rawAvg_eq,rawAvg_eq,sum_div]
  apply sum_le_sum
  intro Y _
  have hp : 0 ≤ closure (state L N g β⁻¹) Y Y := by
    apply nonneg_of_mul_nonneg_right _ (sector_pos L N g β)
    rw [← joint_total g (β/2) hb]
    exact sum_nonneg fun m _ =>
      (mul_pos (boltz_pos g (by linarith) _ _) (boltz_pos g (by linarith) _ _)).le
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (P.miss_le s k Y) hp

end District

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable (P : District L h K) (D : Board L h ι) (F : Frame L n h g)

structure InRange (N : ℕ) (β : ℝ) : Prop where
  scale : Scale L N g h
  cold : 2^18*h^2 ≤ β
  solvent : D.Solvent F β ((36/10^10-1/4*cellFraction L N P.r g β⁻¹)*N) N
  reads : ∀ Y : Labels L N,
    (∑ A : Family (Report L n ι) N, if F.inspect A = Y then D.archive F β A else 0) ≤
      (1+1/10^8)*rawCut L N g β Y

theorem in_range_limit (s : Scale L N g h) {β : ℝ} (hb : 2^18*h^2 ≤ β) :
    ∀ᶠ n in atTop, ∀ F : Frame L n h g, P.InRange D F N β := by
  have hx : 2*h^2 ≤ β/2 := by linarith only [hb,pow_pos s.pos 2]
  filter_upwards [D.solvent_limit s hb P.lower P.fits P.upper,
    D.snapshot_limit N s.coupling.le s.size hx (by linarith : 2*h^2 ≤ β-β/2)
      (by norm_num : (0:ℝ) < 1/10^8)] with n h₁ h₂ F
  refine ⟨s,hb,h₁ F,fun Y => ?_⟩
  have he := sum_le_sum (s := univ) fun m _ => (h₂ F m Y).2
  unfold Board.snapshot at he
  rw [← mul_sum, sum_comm (s := (univ : Finset (Fock L N)))
    (t := (univ : Finset (Family (Report L n ι) N)))] at he
  simp only [sum_ite_irrel,sum_const_zero,D.archive_eq,joint,boltz_fuse,sub_add_cancel] at he
  exact he

variable {P D F} {β : ℝ}

namespace InRange

theorem pos (a : P.InRange D F N β) : 0 < β :=
  lt_of_lt_of_le (by have := a.scale.pos;positivity) a.cold

theorem gap (a : P.InRange D F N β) : scaleGap h < β := by
  unfold scaleGap innerTick
  linarith only [pow_pos a.scale.pos 2,a.cold]

theorem nn (a : P.InRange D F N β) (A : Family (Report L n ι) N) :
    0 ≤ D.archive F β A :=
  mul_nonneg (Segment.value_nn _ _) (closure_pos g (sub_pos.mpr a.gap) _ _).le

theorem at_cut (a : P.InRange D F N β) (f : Field L N) (hf : ∀ Y, 0 ≤ f Y) :
    ∑ A, f (F.inspect A) * D.archive F β A ≤
      (1+1/10^8)*sectorZ L N g β * rawAvg g β⁻¹ f := by
  have he := sum_le_sum (s := univ) fun Y _ => mul_le_mul_of_nonneg_left (a.reads Y) (hf Y)
  simp only [mul_sum,mul_ite,mul_zero] at he
  rw [sum_comm] at he
  simp only [sum_ite_eq,mem_univ,ite_true] at he
  apply he.trans_eq
  rw [mul_assoc,← joint_raw g β a.pos,merged_center,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end InRange
end District

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable {P : District L h K} {D : Board L h ι} {F : Frame L n h g} {β : ℝ}

theorem count_small (P : District L h K) (s : Scale L N g h) :
    54*10^8 * (Fintype.card K:ℝ) ≤ N :=
  (mul_le_mul_of_nonneg_right (P.nominal_floor s) (Nat.cast_nonneg _)).trans
    (by rw [mul_comm]; exact P.budget_size s)

theorem count_level (P : District L h K) (s : Scale L N g h) : 54*10^8 ≤ (N:ℝ) := by
  have hx : (1:ℝ) ≤ Fintype.card K := by
    have : Nonempty K := ⟨P.which 0⟩
    exact_mod_cast Fintype.card_pos
  linarith only [hx,P.count_small s]

theorem InRange.debit (a : P.InRange D F N β) :
    ∑ A, (∑ k, P.miss N k (F.inspect A)) * D.archive F β A ≤
      (1+1/10^8)*sectorZ L N g β * (cellFraction L N P.r g β⁻¹*N) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  have hs := sum_le_sum (s := univ) fun k _ => (a.at_cut (P.miss N k) (P.miss_nn k)).trans
    (mul_le_mul_of_nonneg_left (P.mean_miss a.scale a.pos k)
      (mul_nonneg (by norm_num) (sector_pos _ _ _ _).le))
  apply hs.trans
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_left_comm (Fintype.card K:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.budget_size a.scale)
    (fraction_nn _ _ _ _ _)) (mul_nonneg (by norm_num) (sector_pos _ _ _ _).le)

def spill {Ω : Type} (u : K → Ω → ℝ) (A : Ω) := excesses univ 8 (fun k => u k A)

theorem small_exp (P : District L h K) (s : Scale L N g h) :
    100 * ((Fintype.card K:ℝ)*Real.exp (-8)) ≤ 1/10^11*N := by
  have he : Real.exp (-8) ≤ 1/2000 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_trans (by norm_num [lowExp]) (lowExp_le 8 (by norm_num : (0:ℝ) ≤ 0) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (Fintype.card K)),
    P.count_small s,Nat.cast_nonneg (α := ℝ) N]

theorem InRange.pool_budget (a : P.InRange D F N β) (u : K → Family (Report L n ι) N → ℝ)
    (hu : ∀ Y, ∑ A, Real.exp (spill u A - Fintype.card K*Real.exp (-8))*D.reference F Y A ≤ 1) :
    (∑ A, (spill u A + 249/1000 * (∑ k, P.miss N k (F.inspect A))) * D.archive F β A) ≤
      37/10^10*N*sectorZ L N g β := by
  let e := (Fintype.card K:ℝ)*Real.exp (-8)
  have hp := D.solvent_pay F a.gap a.solvent _ hu
  rw [show (∑ A, (spill u A - Fintype.card K*Real.exp (-8))*D.archive F β A) =
    (∑ A, spill u A * D.archive F β A) -
      e*(∑ A : Family (Report L n ι) N, D.archive F β A)
    by simp only [sub_mul,sum_sub_distrib,← mul_sum,e]] at hp
  have he : 0 ≤ e := by unfold e;positivity
  have hl : 100 * e ≤ 1/10^11*N := P.small_exp a.scale
  have hz := (sector_pos L N g β).le
  simp only [add_mul,sum_add_distrib,mul_assoc (249/1000:ℝ)]
  rw [← mul_sum (a := (249/1000:ℝ))]
  linarith only [hp,a.debit,mul_le_mul_of_nonneg_right hl hz,
    mul_le_mul_of_nonneg_left a.solvent.2.2 he,
    mul_le_mul_of_nonneg_right (P.count_level a.scale) hz,
    mul_nonneg (mul_nonneg (fraction_nn L N P.r g β⁻¹) (Nat.cast_nonneg N)) hz,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hz]

end District

end

end BH

end

/-!
## Simultaneous exponential tests for cell marks
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

theorem exp_segment {y m a b : ℝ} (hy : 0 ≤ y) (hm : 0 < m) (hu : y ≤ m)
    (ha : Real.exp (-b*m) ≤ 1-a*m) :
    Real.exp (-b*y) ≤ 1-a*y := by
  have he := convexOn_exp.2 (Set.mem_univ (-b*m)) (Set.mem_univ (0:ℝ))
    (div_nonneg hy hm.le) (sub_nonneg.mpr ((div_le_one hm).mpr hu))
    (add_sub_cancel _ _)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
    Real.exp_zero,show y/m*(-b*m) = -b*y by field_simp] at he
  apply he.trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_left ha (div_nonneg hy hm.le)) _).trans
  exact le_of_eq (by field_simp;ring)

theorem exp_price {Ω : Type} [Fintype Ω] {p y : Ω → ℝ} {m a b c : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hy : ∀ i, 0 ≤ y i) (hm : 0 < m) (hu : ∀ i, y i ≤ m)
    (ha : Real.exp (-b*m) ≤ 1-a*m) (hc : c ≤ a*∑ i, y i*p i) :
    ∑ i, Real.exp (c-b*y i) * p i ≤ 1 := by
  have he := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (exp_segment (hy i) hm (hu i) ha) (hp i)
  simp only [sub_mul,sum_sub_distrib,one_mul,mul_assoc,← mul_sum,hs] at he
  have ht : (∑ i, Real.exp (-b*y i) * p i) ≤ Real.exp (-c) := by
    linarith only [Real.add_one_le_exp (-c),he,hc]
  simp only [sub_eq_add_neg,← neg_mul,Real.exp_add,mul_assoc,← mul_sum]
  apply (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem price_1 : Real.exp ((-1:ℝ)*1) ≤ 1 - 1/2*1 := by
  rw [mul_one, Real.exp_neg,← one_div]
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1+1)
    (Real.add_one_le_exp 1)).trans (by norm_num)

theorem price_21 : Real.exp ((-21:ℝ)*(1/7)) ≤ 1-33/5*(1/7) := by
  rw [show (-21:ℝ)*(1/7) = -3 by norm_num,Real.exp_neg,← one_div]
  apply le_trans (one_div_le_one_div_of_le (show 0 < lowExp 3 0 by norm_num [lowExp])
    (lowExp_le 3 (by norm_num : (0:ℝ) ≤ 0) (by norm_num)))
  norm_num [lowExp]

theorem price_soft : Real.exp ((-(3/1000:ℝ))*1) ≤ 1 - 2995/10^6*1 := by
  rw [mul_one,Real.exp_neg,← one_div]
  apply le_trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1+3/1000+(3/1000)^2/2)
    (Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3/1000)))
  norm_num

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

def advertised {ι : Type} (k : ι) (m : Option ι) : ℝ := if m = some k then 1 else 0

omit [Fintype ι] in
theorem advertised_range (k : ι) (m : Option ι) :
    0 ≤ advertised k m ∧ advertised k m ≤ 1 := by
  unfold advertised;split <;> norm_num

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def fraction (k : ι) (a : Report L n ι) := (D.paint F).tint a.1 k

theorem fraction_mean (k : ι) {y : Site L} (hy : y ∈ (D.target k).area) :
    ∑ a, D.fraction F k a * D.launch F y a = seedMass L h (D.target k).rate := by
  simp only [Fintype.sum_prod_type,launch,fraction,← mul_sum,Dye.law_one,mul_one]
  rw [← (D.target k).tint_mass F hy,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem fraction_cap (k : ι) (a : Report L n ι) : D.fraction F k a ≤ 1/7 := by
  apply ((D.target k).tint_le F a.1.1 a.1.2).2.trans
  split <;> norm_num

theorem fraction_pay (k : ι) {y : Site L} (hy : y ∈ (D.target k).area)
    (hr : (D.target k).rate = 195/10000) :
    ∑ a, Real.exp (26/100-21*D.fraction F k a)*D.launch F y a ≤ 1 := by
  apply exp_price (y := D.fraction F k) (D.launch_nn F y) (D.launch_sum F y) (fun _ => (D.paint F).nn _ k)
    (by norm_num : (0:ℝ)<1/7) (D.fraction_cap F k) price_21
  rw [D.fraction_mean F k hy]
  linarith only [((D.target k).seed_range F).1,hr]

theorem hit_pay (k : ι) {y : Site L} (hy : y ∈ (D.target k).area) {a b : ℝ}
    (hb : Real.exp (-b*1) ≤ 1-a*1) :
    ∑ w : Report L n ι, Real.exp (a * seedMass L h (D.target k).rate -
        b*advertised k w.2)*D.launch F y w ≤ 1 := by
  apply exp_price (D.launch_nn F y) (D.launch_sum F y) (fun w => (advertised_range k w.2).1)
    zero_lt_one (fun w => (advertised_range k w.2).2) hb
  rw [← D.active_prob F k hy]
  exact le_rfl

theorem sample_pay (k : ι) (a : Film L n × Film L n) :
    ∑ o, Real.exp (1/2*(D.paint F).tint a k-1*advertised k o)*(D.paint F).law a o ≤ 1 := by
  apply exp_price ((D.paint F).law_nn a) ((D.paint F).law_one a)
    (fun w => (advertised_range k w).1) zero_lt_one (fun w => (advertised_range k w).2) price_1
  simp only [advertised,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  exact le_rfl

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable (P : District L h K) (F : Frame L n h g)

def tally (w : K → Report L n ι → ℝ) (k : K) (A : Family (Report L n ι) N) :=
  ∑ i, if P.which (F.spot (A i)) = k then w k (A i) else 0

omit [Fintype ι] in
theorem tally_pair (w : K → Report L n ι → ℝ) (k : K) (A : Family (Report L n ι) N)
    (c b : ℝ) :
    P.tally F (fun j a => c-b*w j a) k A =
      c*P.living k (F.inspect A) - b*P.tally F w k A := by
  simp only [tally,living,Frame.inspect,Function.comp_apply,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : P.which (F.spot (A i)) = k <;> simp [h]

theorem tally_pay (D : Board L h ι) (w : K → Report L n ι → ℝ)
    (hp : ∀ y, ∑ a, Real.exp (w (P.which y) a)*D.launch F y a ≤ 1)
    (Y : Labels L N) :
    ∑ A, Real.exp (spill (P.tally F w) A-Fintype.card K*Real.exp (-8))*D.reference F Y A ≤ 1 := by
  let u := fun k i (a : Report L n ι) => if P.which (Y i) = k then w k a else 0
  have he := independent_cells univ 8 (fun i => D.launch F (Y i)) u
    (fun i => D.launch_nn F (Y i)) (fun i => D.launch_sum F (Y i))
    (P.which ∘ Y) (fun k i h a => ite_eq_right h.symm)
    (by intro i;simp only [u,Function.comp_apply,ite_true];exact hp _)
  rw [card_univ] at he
  apply le_trans _ he
  apply sum_le_sum
  intro A _
  rcases (D.reference_nn F Y A).eq_or_lt with ha|ha
  · change _ ≤ _ * D.reference F Y A
    rw [← ha,mul_zero,mul_zero]
  have ht : F.inspect A = Y := by
    by_contra h
    rw [D.reference_eq,ite_eq_right h] at ha
    exact lt_irrefl _ ha
  have hh (k) : P.tally F w k A = independentScore u k A := by
    unfold tally independentScore u
    rw [← ht]
    rfl
  simp only [spill,hh,Board.reference,le_refl]

def extent (P : District L h K) (w : K → ι) (D : Board L h ι) :=
  ∀ y, y ∈ (D.target (w (P.which y))).area

def tagged (w : K → ι) (k : K) (A : Family (Report L n ι) N) :=
  P.tally F (fun j a => advertised (w j) a.2) k A

def volumeOf (D : Board L h ι) (w : K → ι) (k : K) (A : Family (Report L n ι) N) :=
  P.tally F (fun j => D.fraction F (w j)) k A

end District

end

section

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
namespace Segment

variable (S : Segment L Ω) (D : Dye Ω ι)

theorem dye_test (M : Op L N) (f : Family (Ω × Option ι) N → ℝ) :
    (∑ A, f A * (S.dye D).massAt M A) =
    (∑ B : Family Ω N, (∑ o : Family (Option ι) N, f (fun i => (B i,o i)) * ∏ i, D.law (B i) (o i)) * S.massAt M B) := by
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin N)
    (fun _ => Ω) (fun _ => Option ι)).symm,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro B _
  rw [sum_mul]
  refine sum_congr rfl fun Y _ => ?_
  change f (fun i => (B i,Y i)) * (S.dye D).massAt M (fun i => (B i,Y i)) = _
  rw [dye_family]
  ring

theorem dye_exp (M : Op L N) (hm : ∀ X Y, 0 ≤ closure M X Y)
    (f : Family (Ω × Option ι) N → ℝ) (c : ℝ)
    (h : ∀ B : Family Ω N, ∑ o : Family (Option ι) N, Real.exp (f (fun i => (B i,o i))-c) * ∏ i, D.law (B i) (o i) ≤ 1) :
    ∑ A, f A * (S.dye D).massAt M A ≤ c * ∑ A, (S.dye D).massAt M A := by
  rw [dye_test,dye_total,mul_sum]
  apply sum_le_sum
  intro A _
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (S.value_nn A) (hm _ _))
  let p := fun o : Family (Option ι) N => ∏ i, D.law (A i) (o i)
  have hp : ∑ o, p o = 1 := by
    rw [show (∑ o, p o) = ∏ i, ∑ o, D.law (A i) o from
      (Fintype.prod_sum (fun i o => D.law (A i) o)).symm]
    simp [D.law_one]
  have hh := (sum_le_sum (s := univ) fun (o : Family (Option ι) N) =>
    fun _ => mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (f (fun i => (A i,o i))-c))
      (show 0 ≤ p o from prod_nonneg fun _ _ => D.law_nn _ _)).trans (h A)
  simp only [add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,← mul_sum,one_mul,hp,mul_one] at hh
  exact (by linarith only [hh] :
    ∑ o : Family (Option ι) N, f (fun i => (A i,o i))*p o ≤ c)

end Segment

end

end BH

end

/-!
## Inverse moments of the number of marked particles in a cell
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable {P : District L h K} {D : Board L h ι} {F : Frame L n h g} {β : ℝ}

structure Principal (P : District L h K) (D : Board L h ι) (w : K → ι) : Prop where
  filled : P.extent w D
  rate : ∀ k, (D.target (w k)).rate = 195/10000

def portion (L : ℕ) (h : ℝ) := seedMass L h (195/10000)

variable {w : K → ι}

theorem Principal.port (hw : P.Principal D w) (F : Frame L n h g) :
    397/10000 ≤ portion L h ∧ portion L h ≤ 45/1000 := by
  have he := (D.target (w (P.which 0))).seed_range F
  rw [hw.rate] at he
  unfold portion
  constructor <;> linarith

def deficit (m r : ℝ) := 249/1000*(underSquare m r/m)

def shortage (a b m p r z : ℝ) := max (a*p*r-b*z-8) 0 + deficit m r

def alarm (m r I z : ℝ) :=
  max (26/100*r-21*I-8) 0 + 42*max (1/2*I-z-8) 0 + deficit m r

theorem InRange.tag_debt (a : P.InRange D F N β) (hw : P.Principal D w)
    {b c : ℝ} (hb : Real.exp (-b*1) ≤ 1-c*1) :
    ∑ A : Family (Report L n ι) N, (∑ k, shortage c b (P.nominal N) (portion L h) (P.living k (F.inspect A))
      (P.tagged F w k A))*D.archive F β A ≤ 37/10^10*N*sectorZ L N g β := by
  let v := fun (k : K) (x : Report L n ι) => advertised (w k) x.2
  let u := fun k x => c*portion L h-b*v k x
  have hv (y) : ∑ x, Real.exp (u (P.which y) x)*D.launch F y x ≤ 1 := by
    have hh := D.hit_pay F _ (hw.filled y) hb
    rw [hw.rate] at hh
    exact hh
  have he := a.pool_budget _ (P.tally_pay F D u hv)
  simpa only [shortage,deficit,sum_add_distrib,← mul_sum,spill,excesses,u,P.tally_pair,
    miss,tagged,v] using he

end District

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable {P : District L h K} {D : Board L h ι} {F : Frame L n h g} {β : ℝ} {w : K → ι}

theorem InRange.sample_debt (a : P.InRange D F N β) (w : K → ι) :
    ∑ A : Family (Report L n ι) N, (∑ k, max (1/2*P.volumeOf F D w k A - P.tagged F w k A -8) 0) *
      D.archive F β A ≤ 2/10^13*N*sectorZ L N g β := by
  let v := fun k (x : Report L n ι) => 1/2*D.fraction F (w k) x - 1*advertised (w k) x.2
  let e := (Fintype.card K:ℝ)*Real.exp (-8)
  have hv (B : Family (Film L n × Film L n) N) :
      ∑ o : Family (Option ι) N, Real.exp (spill (P.tally F v) (fun i => (B i,o i))-e) *
        ∏ i, (D.paint F).law (B i) (o i) ≤ 1 := by
    let r := fun i => P.which (F.inner.seg.dst (B i).1)
    let u := fun (k : K) i o => if r i = k then v k (B i,o) else 0
    have he := independent_cells univ 8 (fun i => (D.paint F).law (B i)) u
      (fun i => (D.paint F).law_nn (B i)) (fun i => (D.paint F).law_one (B i))
      r (fun _ _ h _ => ite_eq_right h.symm)
      (by intro i;simp only [u,ite_true];exact D.sample_pay F _ _)
    rw [card_univ] at he
    exact he
  have he := F.inner.seg.fork.dye_exp (D.paint F) (bare L N g (β-scaleGap h))
    (fun X Y => (closure_pos g (sub_pos.mpr a.gap) X Y).le) _ e hv
  have ht (k : K) (A : Family (Report L n ι) N) :
      P.tally F v k A = 1/2*P.volumeOf F D w k A - P.tagged F w k A := by
    simp only [v,tally,volumeOf,tagged,one_mul,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by split <;> ring
  have hb : e*(∑ A : Family (Report L n ι) N, D.archive F β A) ≤
      2/10^13*N*sectorZ L N g β := by
    have hs : 100*e ≤ 1/10^11*N := P.small_exp a.scale
    linarith only [mul_le_mul_of_nonneg_left a.solvent.2.2 (show 0 ≤ e by unfold e;positivity),
      mul_le_mul_of_nonneg_right hs (sector_pos L N g β).le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sector_pos L N g β).le]
  simp only [spill,excesses,ht] at he
  exact he.trans hb

end District

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable {P : District L h K} {D : Board L h ι} {F : Frame L n h g} {β : ℝ} {w : K → ι}

theorem InRange.alarm_debt (a : P.InRange D F N β) (hw : P.Principal D w) :
    ∑ A : Family (Report L n ι) N, (∑ k, alarm (P.nominal N) (P.living k (F.inspect A))
      (P.volumeOf F D w k A) (P.tagged F w k A))*D.archive F β A ≤
      371/10^11*N*sectorZ L N g β := by
  let v := fun j => D.fraction F (w j)
  let u := fun k x => 26/100-21*v k x
  have hv (y) : ∑ x, Real.exp (u (P.which y) x)*D.launch F y x ≤ 1 :=
    D.fraction_pay F _ (hw.filled y) (hw.rate _)
  have he := a.pool_budget _ (P.tally_pay F D u hv)
  have he' := a.sample_debt w
  simp only [spill,excesses,u,P.tally_pair,miss,v,add_mul,sum_add_distrib] at he
  simp only [alarm,deficit,sum_add_distrib,← mul_sum,add_mul,sum_add_distrib,volumeOf,
    mul_assoc (42:ℝ),← mul_sum (a := (42:ℝ))]
  unfold volumeOf at he'
  linarith only [he,he',mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sector_pos L N g β).le]

end District

end

section

namespace District

theorem deficit_support {m : ℝ} (hm : 0 < m) (r : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    c*(m-r) - c^2/(996/1000)*m ≤ deficit m r := by
  unfold deficit underSquare
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_max_left (m-r) 0) hc) hm.le
  field_simp
  nlinarith only [h₁,sq_nonneg (249/500*max (m-r) 0-c*m)]

variable {m p r z I d f : ℝ}

theorem shortage_lower (hm : 0 < m) {a b : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    (a*p-(a*p)^2/(996/1000))*m - b*z - 8 ≤ shortage a b m p r z := by
  unfold shortage
  linarith only [deficit_support hm r (mul_nonneg ha hp.le),
    le_max_left (a*p*r-b*z-8) 0]

theorem alarm_floor (hm : 54*10^8 ≤ m) (hp : p ≤ 45/1000)
    (hz : z ≤ p*m/100) : 17/100*m ≤ alarm m r I z := by
  have hm' : 0 < m := by linarith only [hm]
  unfold alarm
  linarith only [hm,mul_le_mul_of_nonneg_right hp hm'.le,hz,
    deficit_support hm' r (by norm_num : (0:ℝ)≤26/100),
    le_max_left (26/100*r-21*I-8) 0,le_max_left (1/2*I-z-8) 0]

theorem shortage_hard (hm : 54*10^8 ≤ m) (hp : 397/10000 ≤ p)
    (hq : p ≤ 45/1000) (hz : z ≤ 2/5*p*m) :
    34/10000*m ≤ shortage (1/2) 1 m p r z := by
  have hm' : 0 < m := by linarith only [hm]
  have hi : 34/10000+1/10^8 ≤ (1/2*p-(1/2*p)^2/(996/1000))-2/5*p := by
    nlinarith only [hp,hq]
  linarith only [hm,hz,mul_le_mul_of_nonneg_right hi hm'.le,
    shortage_lower (r := r) (b := 1) (z := z) hm' (by norm_num : (0:ℝ)≤1/2) (by linarith : 0<p)]

theorem shortage_soft (hm : 54*10^8 ≤ m) (hp : 397/10000 ≤ p)
    (hq : p ≤ 45/1000) :
    3/1000*(998/1000*p*m-z) ≤ shortage (2995/10^6) (3/1000) m p r z := by
  have hm' : 0 < m := by linarith only [hm]
  have hi : 3/1000*(998/1000*p)+1/10^8 ≤
      2995/10^6*p-(2995/10^6*p)^2/(996/1000) := by
    nlinarith only [hp,hq]
  linarith only [hm,mul_le_mul_of_nonneg_right hi hm'.le,
    shortage_lower (r := r) (b := 3/1000) (z := z) hm'
      (by norm_num : (0:ℝ)≤2995/10^6) (by linarith : 0<p)]

end District

end

section

namespace District

def claimCost (p f d z : ℝ) := p*d^2/max z f

def premium (a b c m p f d z : ℝ) :=
  (if z ≤ p*m/100 then c else if z ≤ 2/5*p*m then b else a)*claimCost p f d z

variable {m p r z I d f : ℝ}

theorem light (hm : 54*10^8 ≤ m) (hp : 397/10000 ≤ p)
    (hq : p ≤ 45/1000) (hd : m ≤ d) (hu : d ≤ 10025/10000*m)
    (hz : 2/5*p*m < z) :
    claimCost p f d z ≤ 10046/10000*d+23000*shortage (2995/10^6) (3/1000) m p r z := by
  have hm' : 0 < m := by linarith only [hm]
  have hp' : 0 < p := by linarith only [hp]
  have hd' : 0 < d := hm'.trans_le hd
  have hz' : 0 < z := lt_trans (by positivity) hz
  have hs := shortage_soft (z := z) (r := r) hm hp hq
  let H := shortage (2995/10^6) (3/1000) m p r z
  have hn : 0 ≤ H := add_nonneg (le_max_right _ _) (mul_nonneg
    (by norm_num) (div_nonneg (sq_nonneg _) hm'.le))
  have hlo : d ≤ 64*z := by
    linarith only [hu,hz,mul_le_mul_of_nonneg_right hp hm'.le,hm']
  have ht : p*d ≤ 10046/10000*z+335*H := by
    unfold H at *
    linarith only [hs,hn,mul_le_mul_of_nonneg_left hu hp'.le,hz']
  exact (div_le_div_of_nonneg_left (by positivity) hz' (le_max_left z f)).trans
    ((div_le_iff₀ hz').mpr (by
      change _ ≤ (10046/10000*d+23000*H)*z
      linarith only [mul_le_mul_of_nonneg_right ht hd'.le,mul_le_mul_of_nonneg_right hlo hn,
        mul_nonneg hn hz'.le]))

theorem middle (hm : 54*10^8 ≤ m) (hp : 397/10000 ≤ p)
    (hq : p ≤ 45/1000) (hd : m ≤ d) (hu : d ≤ 10025/10000*m)
    (hz : p*m/100 < z) (hz' : z ≤ 2/5*p*m) :
    claimCost p f d z ≤ 30000*shortage (1/2) 1 m p r z := by
  have hm' : 0 < m := by linarith only [hm]
  have hp' : 0 < p := by linarith only [hp]
  have hd' : 0 < d := hm'.trans_le hd
  have hl : 0 < z := lt_trans (by positivity) hz
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd'.le hu 2) hp'.le
  exact (div_le_div_of_nonneg_left (by positivity) hl (le_max_left z f)).trans
    ((div_le_iff₀ hl).mpr (by
      linarith only [ht,mul_le_mul_of_nonneg_right hz.le hm'.le,
        mul_le_mul_of_nonneg_right (shortage_hard (r := r) hm hp hq hz') hl.le,
        mul_nonneg hm'.le hl.le]))

theorem heavy (hm : 54*10^8 ≤ m) (hp : 397/10000 ≤ p)
    (hq : p ≤ 45/1000) (hd : m ≤ d) (hu : d ≤ 10025/10000*m)
    (hf : m ≤ 2968750*f) (hz : z ≤ p*m/100) :
    claimCost p f d z ≤ 790000*alarm m r I z := by
  have hm' : 0 < m := by linarith only [hm]
  have hp' : 0 < p := by linarith only [hp]
  have hd' : 0 < d := hm'.trans_le hd
  have hf' : 0 < f := by linarith
  have ht := mul_le_mul hq (pow_le_pow_left₀ hd'.le hu 2) (sq_nonneg _) (by norm_num)
  exact (div_le_div_of_nonneg_left (by positivity) hf' (le_max_right z f)).trans
    ((div_le_iff₀ hf').mpr (by
      linarith only [ht,mul_le_mul_of_nonneg_right hf hm'.le,
        mul_le_mul_of_nonneg_right (alarm_floor (r := r) (I := I) hm hq hz) hf'.le,
        mul_nonneg hm'.le hf'.le]))

end District

end

section

namespace District

theorem premium_le {a b c m p r z f d I : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : 54*10^8 ≤ m) (hp : 397/10000 ≤ p) (hq : p ≤ 45/1000)
    (hd : m ≤ d) (hu : d ≤ 10025/10000*m) (hf : m ≤ 2968750*f) :
    premium a b c m p f d z ≤
      a*(10046/10000*d + 23000*shortage (2995/10^6) (3/1000) m p r z) +
      b*(30000*shortage (1/2) 1 m p r z) + c*(790000*alarm m r I z) := by
  have hm' : 0 < m := by linarith only [hm]
  have hd' : 0 ≤ d := hm'.le.trans hd
  have ht : 0 ≤ deficit m r := mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hm'.le)
  have hs (e l) : 0 ≤ shortage e l m p r z := add_nonneg (le_max_right _ _) ht
  have hi : 0 ≤ alarm m r I z := add_nonneg (add_nonneg (le_max_right _ _)
    (mul_nonneg (by norm_num) (le_max_right _ _))) ht
  have hu₁ := hs (2995/10^6) (3/1000)
  have hu₂ := hs (1/2) 1
  unfold premium
  split
  next hz => exact (mul_le_mul_of_nonneg_left (heavy hm hp hq hd hu hf hz) hc).trans (le_add_of_nonneg_left (by positivity))
  next hz =>
    split
    next hz' => exact (mul_le_mul_of_nonneg_left (middle hm hp hq hd hu (lt_of_not_ge hz) hz') hb).trans ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    next hz' => exact (mul_le_mul_of_nonneg_left (light hm hp hq hd hu (lt_of_not_ge hz')) ha).trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

end District

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable {P : District L h K} {D : Board L h ι} {F : Frame L n h g} {β : ℝ} {w : K → ι}

theorem room (P : District L h K) (s : Scale L N g h) :
    P.nominal N ≤ 2968750*floorRate (healingCount L N h) := by
  have he := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) P.upper 3) s.ρ.le
  unfold nominal cellMean floorRate healingCount
  linarith only [he]

theorem InRange.premium_bound (u : P.InRange D F N β) (hw : P.Principal D w)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∑ A : Family (Report L n ι) N, (∑ k, premium a b c (P.nominal N) (portion L h)
      (floorRate (healingCount L N h)) (P.demand N k) (P.tagged F w k A)) * D.archive F β A ≤
    (a*(10047/10000) + b*(12/10^5) + c*(30/10000))*N*sectorZ L N g β := by
  apply le_trans (sum_le_sum (s := univ) fun A _ => mul_le_mul_of_nonneg_right
    (sum_le_sum (s := univ) fun k _ => premium_le (I := P.volumeOf F D w k A)
      (r := P.living k (F.inspect A)) ha hb hc (P.nominal_floor u.scale)
      (hw.port F).1 (hw.port F).2 (P.demand_range u.scale k).1
      (P.demand_range u.scale k).2 (P.room u.scale)) (u.nn A))
  have ht := u.tag_debt hw price_soft
  have hl := u.tag_debt hw price_1
  have hr := u.alarm_debt hw
  simp only [sum_add_distrib,← mul_sum,P.demand_sum,add_mul,mul_assoc a,mul_assoc b,mul_assoc c,
    mul_assoc (23000:ℝ),mul_assoc (30000:ℝ),mul_assoc (790000:ℝ)]
  have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sector_pos L N g β).le
  have hx' := mul_le_mul_of_nonneg_left u.solvent.2.2 (Nat.cast_nonneg (α := ℝ) N)
  linarith only [mul_le_mul_of_nonneg_left ht ha,mul_le_mul_of_nonneg_left hl hb,
    mul_le_mul_of_nonneg_left hr hc,mul_le_mul_of_nonneg_left hx' ha,mul_nonneg ha hx,
    mul_nonneg hb hx,mul_nonneg hc hx]

end District

end

end BH

end

/-!
## Conditional mark probabilities given a two-time configuration
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {Ω ι : Type} [Fintype ι]

theorem independent_first {Ω : Type} [Fintype Ω] {p : Fin N → Ω → ℝ} (hp : ∀ j, ∑ o, p j o = 1)
    (i : Fin N) (f : Ω → ℝ) :
    (∑ Y : Family Ω N, f (Y i)*∏ j, p j (Y j)) = ∑ o, f o * p i o := by
  let r := fun (j : Fin N) (o : Ω) => if j=i then f o else 1
  have hr (Y : Family Ω N) : f (Y i) = ∏ j, r j (Y j) := by simp [r]
  have ht (j) : (∑ o, r j o * p j o) = if j=i then ∑ o, f o * p i o else 1 := by
    by_cases h : j=i <;> simp [r,h,hp]
  simp_rw [hr,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j o => r j o * p j o)]
  simp [ht]

theorem Segment.weighed_first [Fintype Ω] (S : Segment L Ω) (D : Dye Ω ι) (R Q : Field L N)
    (i : Fin N) (k : ι) (f : Family Ω N → ℝ) :
    (∑ A, advertised k (A i).2 * (f (Prod.fst ∘ A) * (S.dye D).weighed R Q A)) =
      ∑ A, D.tint (A i) k * (f A * S.weighed R Q A) := by
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin N)
    (fun _ => Ω) (fun _ => Option ι)).symm,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro A _
  have he := independent_first (fun j => D.law_one (A j)) i (advertised k)
  have hh (Y : Family (Option ι) N) :
      (S.dye D).weighed R Q (fun j => (A j,Y j)) =
      S.weighed R Q A * ∏ j, D.law (A j) (Y j) := by
    simp only [weighed,value,dye,prod_mul_distrib]
    change (∏ j, S.w (A j)) * (∏ j, D.law (A j) (Y j)) * Real.exp (-pairSum S.cost A) *
      R (S.start A) * Q (S.finish A) = _
    ring
  change (∑ Y : Family (Option ι) N, advertised k (Y i) *
    (f A * (S.dye D).weighed R Q (fun j => (A j,Y j)))) = _
  have hs : ∑ o, advertised k o * D.law (A i) o = D.tint (A i) k := by
    simp [advertised,ite_mul,Dye.law]
  rw [← hs,← he,sum_mul]
  exact sum_congr rfl fun Y _ => by rw [hh];ring

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable {D : Board L h ι} {F : Frame L n h g} {β x : ℝ}

structure Stable (D : Board L h ι) (F : Frame L n h g) (N : ℕ) (β x : ℝ) : Prop where
  left : 2*h^2 ≤ x
  right : 2*h^2 ≤ β-x
  debit : D.charge F N β x ≤ 1/4000000*N*sectorZ L N g β
  readout : ∀ m : Fock L N, ∀ Y,
    (1-1/10^8)*joint g β x m Y ≤ D.snapshot F β x m Y ∧
    D.snapshot F β x m Y ≤ (1+1/10^8)*joint g β x m Y

theorem stable_limit (D : Board L h ι) (s : Scale L N g h)
    (hx : 2*h^2 ≤ x) (hb : 2*h^2 ≤ β-x) :
    ∀ᶠ n in atTop, ∀ F : Frame L n h g, D.Stable F N β x := by
  filter_upwards [D.charge_bound s hx hb,D.snapshot_limit N s.coupling.le s.size hx hb
    (show (0:ℝ)<1/10^8 by norm_num)]
    with n he hs F
  exact ⟨hx,hb,he F,hs F⟩

def visible (D : Board L h ι) (F : Frame L n h g) (β x : ℝ) (m : Fock L N)
    (Y : Labels L N) (A : Family (Report L n ι) N) :=
  if F.inspect A = Y then D.assemble F β x m A else 0

def posterior (D : Board L h ι) (F : Frame L n h g) (β x : ℝ) (m : Fock L N)
    (Y : Labels L N) (i : Fin N) (k : ι) :=
  (∑ A, advertised k (A i).2 * D.visible F β x m Y A) / D.snapshot F β x m Y

theorem Stable.joint (u : D.Stable F N β x) (m : Fock L N) (Y : Labels L N) :
    0 < BH.joint g β x m Y :=
  mul_pos (boltz_pos g (by linarith only [u.right,pow_pos F.pos 2]) m Y)
    (boltz_pos g (by linarith only [u.left,pow_pos F.pos 2]) m Y)

theorem Stable.snap (u : D.Stable F N β x) (m : Fock L N) (Y : Labels L N) :
    0 < D.snapshot F β x m Y :=
  (mul_pos (by norm_num) (u.joint m Y)).trans_le (u.readout m Y).1

theorem Stable.nonneg (u : D.Stable F N β x) (m : Fock L N) (Y : Labels L N)
    (A : Family (Report L n ι) N) : 0 ≤ D.visible F β x m Y A :=
  ite_nonneg (D.assemble_nonneg F u.left u.right m A) le_rfl

theorem Stable.posterior_eq (u : D.Stable F N β x) (m : Fock L N) (Y : Labels L N)
    (i : Fin N) (k : ι) :
    D.posterior F β x m Y i k * D.snapshot F β x m Y =
      ∑ A, advertised k (A i).2 * D.visible F β x m Y A :=
  div_mul_cancel₀ _ (u.snap m Y).ne'

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable {D : Board L h ι} {F : Frame L n h g} {β x : ℝ}

theorem Stable.posterior_range (u : D.Stable F N β x) (m : Fock L N) (Y : Labels L N)
    (i : Fin N) (k : ι) :
    0 ≤ D.posterior F β x m Y i k ∧ D.posterior F β x m Y i k ≤ 1/7 := by
  constructor
  · exact div_nonneg (sum_nonneg fun A _ =>
      mul_nonneg (advertised_range k _).1 (u.nonneg m Y A)) (u.snap m Y).le
  rw [← mul_le_mul_iff_left₀ (u.snap m Y),u.posterior_eq]
  let R := boltz g (x-innerTick h) m
  let Q := boltz g (β-x-innerTick h) m
  let f := fun A : Family (Film L n × Film L n) N =>
    if F.inner.seg.centerAt A = Y then (1:ℝ) else 0
  have he (A : Family (Report L n ι) N) :
      D.visible F β x m Y A = f (Prod.fst ∘ A) * (D.core F).weighed R Q A := by
    unfold visible f
    rw [ite_mul,one_mul,zero_mul]
    rfl
  change _ ≤ _ * ∑ A, D.visible F β x m Y A
  simp only [he,core]
  rw [Segment.weighed_first,Segment.dye_weighed,mul_sum]
  apply sum_le_sum
  intro A _
  apply mul_le_mul_of_nonneg_right (D.fraction_cap F k (A i,none))
  apply mul_nonneg (ite_nonneg zero_le_one le_rfl)
  apply Segment.weighed_nn
  · exact fun _ => (boltz_pos g (by unfold innerTick;linarith only [u.left,pow_pos F.pos 2]) _ _).le
  exact fun _ => (boltz_pos g (by unfold innerTick;linarith only [u.right,pow_pos F.pos 2]) _ _).le

theorem visible_sum (D : Board L h ι) (F : Frame L n h g) (β x : ℝ) (m : Fock L N)
    (f : Labels L N → Family (Report L n ι) N → ℝ) :
    (∑ Y, ∑ A, f Y A * D.visible F β x m Y A) =
      ∑ A, f (F.inspect A) A * D.assemble F β x m A := by
  rw [sum_comm];simp [visible,mul_ite]

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable {D : Board L h ι} {F : Frame L n h g} {β x : ℝ}

theorem Stable.entropy (u : D.Stable F N β x) (m : Fock L N) (Y : Labels L N)
    (f : Family (Report L n ι) N → ℝ)
    (hf : ∑ A, Real.exp (f A)*D.reference F Y A ≤ 1) :
    (∑ A, f A * D.visible F β x m Y A) + D.snapshot F β x m Y ≤
      (∑ A, D.logOdds F β x m A * D.visible F β x m Y A) + BH.joint g β x m Y := by
  have he (A) :
      D.visible F β x m Y A = Real.exp (D.logOdds F β x m A) *
        (D.reference F Y A * BH.joint g β x m Y) := by
    rw [visible,D.assemble_factor F u.left u.right,D.reference_eq]
    split
    next hy => rw [hy]
    simp
  have hs := sum_le_sum (s := univ) fun A _ =>
    likelihood_pay (u.nonneg m Y A) (he A).le (f A)
  simp only [sum_add_distrib,← mul_assoc,← sum_mul] at hs
  apply hs.trans
  exact add_le_add le_rfl (mul_le_of_le_one_left (u.joint m Y).le hf)

theorem Stable.total_entropy (u : D.Stable F N β x) (hn : 0 < N)
    (f : Fock L N → Labels L N → Family (Report L n ι) N → ℝ)
    (hf : ∀ m Y, ∑ A, Real.exp (f m Y A)*D.reference F Y A ≤ 1) :
    (∑ m, ∑ Y, ∑ A, f m Y A * D.visible F β x m Y A) ≤
      26/10^8*N*sectorZ L N g β := by
  have hs := sum_le_sum (s := univ) fun m _ => sum_le_sum (s := univ) fun Y _ =>
    u.entropy m Y (f m Y) (hf m Y)
  simp only [sum_add_distrib,D.visible_sum F β x _ (fun _ A => D.logOdds F β x _ A),joint_sum] at hs
  have ht := sum_le_sum (s := univ) fun m _ => sum_le_sum (s := univ) fun Y _ =>
    (u.readout m Y).1
  simp only [← mul_sum,joint_sum] at ht
  have hu := u.debit
  unfold charge at hu
  linarith only [ht,hs,hu,mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ N by
    exact_mod_cast hn) (sector_pos L N g β).le]

end Board

end

section

variable {Ω : Type} [Fintype Ω]

def driftFee (v p t : ℝ) := v*t - (v+v^2)*p

theorem drift_pay (a : Ω → ℝ) (b : Ω → ℝ) (ha : ∀ i, 0 ≤ a i) (ht : ∑ i, a i = 1)
    (hb : ∀ i, b i = 0 ∨ b i = 1) {p v : ℝ} (hp : ∑ i, b i*a i = p) (hv : |v| ≤ 1) :
    ∑ i, Real.exp (driftFee v p (b i))*a i ≤ 1 := by
  have hh : ∑ i, Real.exp (v*b i)*a i ≤ Real.exp ((v+v^2)*p) := by
    have he (i) : Real.exp (v*b i) ≤ (v+v^2)*b i+1 := by
      rcases hb i with h|h
      · simp [h]
      rw [h,mul_one,mul_one]
      linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hv)).2]
    have hs := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_right (he i) (ha i)
    simp only [add_mul _ (1:ℝ), one_mul,sum_add_distrib,
      mul_assoc,← mul_sum,ht,hp] at hs
    exact hs.trans (Real.add_one_le_exp _)
  simp only [driftFee,Real.exp_sub,div_mul_eq_mul_div,← sum_div]
  exact (div_le_one (Real.exp_pos _)).mpr hh

theorem drift_product {p : ℝ} (a : Fin N → Ω → ℝ) (b : Fin N → Ω → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (ht : ∀ i, ∑ j, a i j = 1)
    (hb : ∀ i j, b i j = 0 ∨ b i j = 1) (hp : ∀ i, ∑ j, b i j*a i j = p)
    {v : Fin N → ℝ} (hv : ∀ i, |v i| ≤ 1) :
    ∑ A : Family Ω N, Real.exp (∑ i, driftFee (v i) p (b i (A i)))*
      ∏ i, a i (A i) ≤ 1 := by
  simp only [Real.exp_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i j => Real.exp (driftFee (v i) p (b i j)) * a i j)]
  exact prod_le_one₀
    (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (ha _ _))
    (fun i _ => drift_pay _ _ (ha i) (ht i) (hb i) (hp i) (hv i))

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable {P : District L h K} {D : Board L h ι} {F : Frame L n h g} {β : ℝ} {w : K → ι}

variable {x : ℝ}

def bias (P : District L h K) (D : Board L h ι) (F : Frame L n h g) (w : K → ι)
    (β x : ℝ) (m : Fock L N) (Y : Labels L N) (i : Fin N) :=
  D.posterior F β x m Y i (w (P.which (Y i))) - portion L h

theorem Principal.test_bias (hw : P.Principal D w) (u : D.Stable F N β x) (hn : 0 < N) :
    ∑ m : Fock L N, ∑ Y, ∑ i,
      (P.bias D F w β x m Y i)^2 * D.snapshot F β x m Y ≤
      6/10^8*N*sectorZ L N g β := by
  let p := portion L h
  let k := fun (Y : Labels L N) (i : Fin N) => w (P.which (Y i))
  let v := fun (m : Fock L N) Y i => 6*P.bias D F w β x m Y i
  let b := fun Y i (a : Report L n ι) => advertised (k Y i) a.2
  have hb (Y i a) : b Y i a = 0 ∨ b Y i a = 1 := by
    unfold b advertised;split <;> simp
  have hp (Y i) : ∑ a, b Y i a * D.launch F (Y i) a = p := by
    have he := D.active_prob F _ (hw.filled (Y i))
    rw [hw.rate] at he
    exact he
  have hv (m Y i) : |v m Y i| ≤ 1 := by
    have he := u.posterior_range m Y i (k Y i)
    unfold v bias
    unfold k at he
    exact abs_le.mpr (by constructor <;> linarith only [he.1,he.2,(hw.port F).1,(hw.port F).2])
  let f := fun m Y (A : Family (Report L n ι) N) => ∑ i, driftFee (v m Y i) p (b Y i (A i))
  have hh := u.total_entropy hn f (fun m Y =>
    drift_product (fun i => D.launch F (Y i)) (b Y) (fun _ => D.launch_nn F _)
      (fun _ => D.launch_sum F _) (hb Y) (hp Y) (hv m Y))
  have he (m : Fock L N) (Y i) : 438/100*((P.bias D F w β x m Y i)^2 * D.snapshot F β x m Y) ≤
      ∑ A, driftFee (v m Y i) p (b Y i (A i))*D.visible F β x m Y A := by
    simp only [driftFee,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,b,← u.posterior_eq]
    change _ ≤ _ - (v m Y i+(v m Y i)^2)*(p*D.snapshot F β x m Y)
    have hu : 36*p ≤ 162/100 := by unfold p;linarith only [(hw.port F).2]
    have hh' := mul_le_mul_of_nonneg_right hu
      (mul_nonneg (sq_nonneg (P.bias D F w β x m Y i)) (u.snap m Y).le)
    unfold v bias k p at *
    linarith only [hh']
  have hl := sum_le_sum (s := univ) fun m _ => sum_le_sum (s := univ) fun Y _ =>
    sum_le_sum (s := univ) fun i _ => he m Y i
  simp only [← mul_sum] at hl
  simp only [f,sum_mul] at hh
  simp_rw [sum_comm (s := (univ : Finset (Family (Report L n ι) N)))
    (t := (univ : Finset (Fin N)))] at hh
  linarith only [hl,hh,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sector_pos L N g β).le]

end District

end

end BH

end

/-!
## Second moment after projection onto physical observations
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable {P : District L h K} {D : Board L h ι} {F : Frame L n h g} {β : ℝ} {w : K → ι}

def flags (P : District L h K) (F : Frame L n h g) (w : K → ι)
    (A : Family (Report L n ι) N) (i : Fin N) :=
  advertised (w (P.which (F.inspect A i))) (A i).2

theorem Principal.mean (hw : P.Principal D w) (u : P.InRange D F N β) :
    ∑ A : Family (Report L n ι) N, (∑ i, P.flags F w A i)*D.archive F β A ≤
      (portion L h + 3/10^5)*N*sectorZ L N g β := by
  let p := portion L h
  let l : ℝ := 3/10000
  let t := fun A : Family (Report L n ι) N => ∑ i, driftFee l p (P.flags F w A i)
  have h₁ (Y : Labels L N) : ∑ A, Real.exp (t A)*D.reference F Y A ≤ 1 := by
    let b := fun i (a : Report L n ι) => advertised (w (P.which (Y i))) a.2
    have ht (i) : ∑ a, b i a*D.launch F (Y i) a = p := by
      have he := D.active_prob F _ (hw.filled (Y i))
      rw [hw.rate] at he
      exact he
    have he := drift_product (fun i => D.launch F (Y i)) b (fun _ => D.launch_nn F _)
      (fun _ => D.launch_sum F _) (by intros; unfold b advertised;split <;> simp)
      ht (v := fun _ => l) (by intro;norm_num [l])
    apply le_trans _ he
    refine sum_le_sum fun A _ => ?_
    change _ ≤ _ * D.reference F Y A
    by_cases hy : F.inspect A = Y
    · simp [t,flags,hy,b]
    rw [D.reference_eq,ite_eq_right hy,mul_zero,mul_zero]
  have he := D.solvent_pay F u.gap u.solvent t h₁
  have hd (A : Family (Report L n ι) N) : t A =
      l*(∑ i, P.flags F w A i)-N*((l+l^2)*p) := by
    simp only [t,driftFee,sum_sub_distrib,← mul_sum,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring
  simp only [hd,sub_mul,sum_sub_distrib,← mul_sum (a := (N:ℝ)*((l+l^2)*p)),
    mul_assoc l,← mul_sum (a := l)] at he
  have hp := (hw.port F).2
  have hz := (sector_pos L N g β).le
  have hN := Nat.cast_nonneg (α := ℝ) N
  have ht := mul_le_mul_of_nonneg_left u.solvent.2.2
    (show 0 ≤ (N:ℝ)*((l+l^2)*p) by
      have : 0 < p := lt_of_lt_of_le (by norm_num) (hw.port F).1
      unfold l;positivity)
  unfold p l at *
  linarith only [he,ht,mul_le_mul_of_nonneg_right (P.count_level u.scale) hz,
    mul_nonneg (mul_nonneg (fraction_nn L N P.r g β⁻¹) hN) hz,
    mul_le_mul_of_nonneg_right hp (mul_nonneg hN hz),mul_nonneg hN hz]

end District

end

section

variable {Ω : Type} [Fintype Ω]

theorem marked_cauchy {P w r : Ω → ℝ} {s p : ℝ} (hp : ∀ i, 0 ≤ P i)
    (hr : ∀ i, r i = 0 ∨ r i = 1) (hw : ∀ i, 0 < P i → r i = 0 → w i = 0)
    (ht : ∑ i, r i*P i ≤ 1/7*s) :
    (p*(∑ i, w i*P i) - ∑ i, r i*P i)^2 ≤
      (1/7*s)*∑ i, (p^2*w i^2-2*p*w i+r i)*P i := by
  have he (i) : r i*Real.sqrt (P i)*((p*w i - r i)*Real.sqrt (P i)) =
      p*(w i*P i)-r i*P i := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (hp i)]
    rcases (hp i).eq_or_lt with h|h
    · simp [← h]
    rcases hr i with he|he
    · simp [he,hw i h he]
    rw [he];ring
  have hg (i) : (r i*Real.sqrt (P i))^2 = r i*P i := by
    rw [mul_pow,Real.sq_sqrt (hp i)]
    rcases hr i with h|h <;> simp [h]
  have hf (i) : ((p*w i - r i)*Real.sqrt (P i))^2 =
      (p^2*w i^2-2*p*w i+r i)*P i := by
    rw [mul_pow,Real.sq_sqrt (hp i)]
    rcases hr i with h|h
    · rcases (hp i).eq_or_lt with ht|ht
      · simp [← ht]
      simp [h,hw _ ht h]
    rw [h];ring
  have hx := sum_mul_sq_le_sq_mul_sq univ (fun i => r i*Real.sqrt (P i))
    (fun i => (p*w i-r i)*Real.sqrt (P i))
  simp only [he,hg,sum_sub_distrib,← mul_sum (a := p)] at hx
  apply hx.trans
  rw [show (∑ i, (p^2*w i^2-2*p*w i+r i)*P i) =
    ∑ i, ((p*w i - r i)*Real.sqrt (P i))^2 from (sum_congr rfl fun i _ => hf i).symm]
  exact mul_le_mul_of_nonneg_right ht (sum_nonneg fun _ _ => sq_nonneg _)

theorem project_price {x s p a b m : ℝ} (hs : 0 < s) (ht : s ≤ (1+1/10^8)*m)
    (he : (p*x-(b+p)*s)^2 ≤ (1/7*s)*a) :
    p^2 * (x^2/m) ≤
      (1+1/10^8)*((51/350)*a + 51*(b^2*s) + 2*p^2*x - p^2*s) := by
  have hm : 0 < m := pos_of_mul_pos_right (hs.trans_le ht) (by norm_num)
  rw [← mul_div_assoc]
  apply (div_le_div_of_nonneg_left (by positivity)
    (div_pos hs (by norm_num)) ((div_le_iff₀' (by norm_num)).mpr ht)).trans
  rw [div_div_eq_mul_div,div_le_iff₀ hs]
  linarith only [he,sq_nonneg (p*x-(b+p)*s-50*b*s)]

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable {P : District L h K} {D : Board L h ι} {F : Frame L n h g} {β : ℝ} {w : K → ι}

variable {x : ℝ}

abbrev TagPay (L n N : ℕ) (ι : Type) := Family (Report L n ι) N → Fin N → ℝ

def face (D : Board L h ι) (F : Frame L n h g) (β x : ℝ) (W : TagPay L n N ι)
    (m : Fock L N) (Y : Labels L N) (i : Fin N) :=
  ∑ A, W A i*D.visible F β x m Y A

def OnlySelf (P : District L h K) (F : Frame L n h g) (w : K → ι) (W : TagPay L n N ι) :=
  ∀ A i, P.flags F w A i = 0 → W A i = 0

def bill (P : District L h K) (F : Frame L n h g) (w : K → ι)
    (W : TagPay L n N ι) (A : Family (Report L n ι) N) (i : Fin N) :=
  (portion L h)^2 * (W A i)^2 - 2*portion L h * W A i + P.flags F w A i

theorem OnlySelf.face_cost {W : TagPay L n N ι} (hw : P.OnlySelf F w W) (u : D.Stable F N β x)
    (m : Fock L N) (Y : Labels L N) (i : Fin N) :
    (portion L h)^2 * ((face D F β x W m Y i)^2/joint g β x m Y) ≤
    (1+1/10^8)*((51/350)*(∑ A, P.bill F w W A i * D.visible F β x m Y A) +
      51*((P.bias D F w β x m Y i)^2 * D.snapshot F β x m Y) +
      2*(portion L h)^2*face D F β x W m Y i - (portion L h)^2*D.snapshot F β x m Y) := by
  apply project_price (u.snap m Y) (u.readout m Y).2
  have he : ∑ A, P.flags F w A i * D.visible F β x m Y A =
      (P.bias D F w β x m Y i+portion L h) * D.snapshot F β x m Y := by
    rw [bias,sub_add_cancel,u.posterior_eq]
    apply sum_congr rfl
    intro A _
    by_cases h : F.inspect A = Y
    · simp [flags,h]
    simp [Board.visible,h]
  have ht : ∑ A, P.flags F w A i * D.visible F β x m Y A ≤
      1/7*D.snapshot F β x m Y := by
    rw [he,bias,sub_add_cancel]
    exact mul_le_mul_of_nonneg_right (u.posterior_range m Y i _).2 (u.snap m Y).le
  rw [← he]
  exact marked_cauchy (p := portion L h) (w := fun A => W A i) (u.nonneg m Y)
    (by intro A;unfold flags advertised;split <;> simp) (fun A _ => hw A i) ht

end District

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable {P : District L h K} {D : Board L h ι} {F : Frame L n h g} {β : ℝ} {w : K → ι}

variable {x : ℝ}

def tagAvg (D : Board L h ι) (F : Frame L n h g) (β : ℝ) (W : TagPay L n N ι) :=
  ∑ A, (∑ i, W A i)*D.archive F β A

theorem face_total (D : Board L h ι) (F : Frame L n h g) (β x : ℝ)
    (W : TagPay L n N ι) :
    ∑ m, ∑ Y, ∑ i, face D F β x W m Y i = tagAvg D F β W := by
  have ht (m : Fock L N) (Y) : ∑ i, face D F β x W m Y i =
      ∑ A, (∑ i, W A i)*D.visible F β x m Y A := by
    simp only [face,sum_mul]
    exact sum_comm
  simp only [ht,D.visible_sum F β x _ (fun _ A => ∑ i, W A i)]
  rw [sum_comm]
  simp only [← mul_sum,D.archive_eq,tagAvg]

theorem bill_total (P : District L h K) (D : Board L h ι) (F : Frame L n h g)
    (β : ℝ) (w : K → ι) (W : TagPay L n N ι) :
    tagAvg D F β (P.bill F w W) =
      (portion L h)^2*tagAvg D F β (fun A i => W A i ^ 2) -
      2*portion L h*tagAvg D F β W + tagAvg (N := N) D F β (P.flags F w) := by
  simp only [bill,tagAvg,sum_add_distrib,sum_sub_distrib,← mul_sum,add_mul,sub_mul,
    mul_assoc ((portion L h)^2),mul_assoc (2*portion L h)]

def second (g β x : ℝ) (f : Fock L N → Labels L N → Fin N → ℝ) :=
  ∑ m, ∑ Y, ∑ i, (f m Y i)^2 / joint g β x m Y

theorem OnlySelf.total_cost {W : TagPay L n N ι} (hW : P.OnlySelf F w W)
    (u : D.Stable F N β x) (hw : P.Principal D w) (a : P.InRange D F N β) :
    (portion L h)^2 * second g β x (face D F β x W) ≤
    (1+1/10^8)*((51/350)*((portion L h)^2*tagAvg D F β (fun A i => W A i ^ 2) -
      2*portion L h*tagAvg D F β W + (portion L h+3/10^5)*N*sectorZ L N g β) +
      51*(6/10^8*N*sectorZ L N g β) + 2*(portion L h)^2*tagAvg D F β W -
      (portion L h)^2*((N:ℝ)*((1-1/10^8)*sectorZ L N g β))) := by
  have he := sum_le_sum (s := univ) fun m _ => sum_le_sum (s := univ) fun Y _ =>
    sum_le_sum (s := univ) fun i _ => hW.face_cost u m Y i
  have hl := sum_le_sum (s := univ) fun m _ => sum_le_sum (s := univ) fun Y _ =>
    (u.readout m Y).1
  simp only [← mul_sum,joint_sum] at hl
  have hb (m Y i) : (∑ A, P.bill F w W A i * D.visible F β x m Y A) =
      face D F β x (P.bill F w W) m Y i := rfl
  simp only [hb,sum_add_distrib,sum_sub_distrib,← mul_sum,face_total,bill_total,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sub_le_sub _ (by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
      (Nat.cast_nonneg _)) (sq_nonneg _))
  apply add_le_add _ le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (hw.mean a)) (by norm_num))
    (mul_le_mul_of_nonneg_left (hw.test_bias u a.scale.number) (by norm_num))

end District

end

section

namespace District

theorem face_price {p w v y z e : ℝ} (hp : 397/10000 ≤ p) (hu : p ≤ 45/1000)
    (hz : 0 ≤ z) (he : 0 ≤ e)
    (hw : 9999/10000*z ≤ w) (hv : p*v ≤ (1+e)*z)
    (hc : p^2*y ≤ (1+1/10^8)*((51/350)*(p^2*v-2*p*w+(p+3/10^5)*z) +
      51*(6/10^8*z) + 2*p^2*w - p^2*((1-1/10^8)*z))) :
    y ≤ (1006/1000+368/100*e)*z := by
  have hp' : 0 < p := by linarith only [hp]
  have h₁ : 0 ≤ 51/350*2*p-2*p^2 := by nlinarith only [hu,hp']
  have h₂ : (1+1/10^8)*(51/350*p) ≤ 368/100*p^2 := by nlinarith only [hp,hp']
  have h₃ : (1+1/10^8)*((51/350)*(p-2*p*(9999/10000)+(p+3/10^5)) +
      51*(6/10^8)+2*p^2*(9999/10000)-p^2*(1-1/10^8)) ≤ 1006/1000*p^2 := by
    nlinarith only [hp]
  apply le_of_mul_le_mul_left _ (pow_pos hp' 2)
  linarith only [hc,mul_le_mul_of_nonneg_left hw h₁,mul_le_mul_of_nonneg_left hv hp'.le,
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg he hz),mul_le_mul_of_nonneg_right h₃ hz]

end District

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K]

namespace District

variable {P : District L h K} {D : Board L h ι} {F : Frame L n h g} {β : ℝ} {w : K → ι}

variable {x : ℝ} {T : Type} [Fintype T] [Nonempty T]

theorem Principal.mean_price (hw : P.Principal D w) (u : D.Stable F N β x)
    (a : P.InRange D F N β) (W : T → TagPay L n N ι)
    (hs : ∀ t, P.OnlySelf F w (W t))
    {e : ℝ} (he : 0 ≤ e)
    (hm : 9999/10000*(N*sectorZ L N g β) ≤ uniform (fun t => tagAvg D F β (W t)))
    (hh : portion L h * uniform (fun t => tagAvg D F β (fun A i => W t A i ^ 2)) ≤
      (1+e)*(N*sectorZ L N g β)) :
    uniform (fun t => second g β x (face D F β x (W t))) ≤
      (1006/1000+368/100*e)*(N*sectorZ L N g β) := by
  apply face_price (hw.port F).1 (hw.port F).2
    (mul_nonneg (Nat.cast_nonneg _) (sector_pos _ _ _ _).le) he hm hh
  have ht := uniform_mono fun t => (hs t).total_cost u hw a
  have ha (f k : T → ℝ) : uniform (fun t => f t + k t) =
      uniform f + uniform k := map_add uniform f k
  have hb (f k : T → ℝ) : uniform (fun t => f t - k t) =
      uniform f - uniform k := map_sub uniform f k
  simp only [ha,hb,uniform_const,uniform_scale] at ht
  convert ht using 1
  ring

end District

end

end BH

end
