module

public import BH.TagTests

/-!
# Second moments of replacements on one open path
-/

@[expose] public section
noncomputable section

/-!
## Comparison of the new marked contribution with the old one at fixed outside data
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

namespace Frame

variable (F : Frame L n h g)

def portal (a : Route L n) :=
  (F.inner.seg.src a.1.2,F.inner.seg.src a.2.2,F.inner.seg.dst a.1.2)

theorem portal_eq {x z u v y : Site L} {a : Route L n} (he : F.Matches x z u v y a) :
    F.portal a = (u,v,y) := by
  rw [portal,(F.inner.fly_stays he.2.1).1,(F.inner.fly_stays he.2.2.2).1,
    (F.inner.fly_stays he.2.1).2.1]

end Frame

namespace Board

variable {ι : Type} [Fintype ι] (D : Board L h ι) (F : Frame L n h g)

def restored (A : Family (Ticket L n ι) N) (i : Fin N)
    (x z : Site L) (G : Ticket L n ι → Prop) (b : Ticket L n ι) :=
  (D.layer F).trialPath (fun b => if G b then 1 else 0) x z b *
    Real.exp (-marginalCost (D.layer F).cost A i b)

theorem restored_nn (A : Family (Ticket L n ι) N) (i : Fin N) (x z : Site L)
    (G : Ticket L n ι → Prop) (b : Ticket L n ι) :
    0 ≤ D.restored F A i x z G b := by
  refine mul_nonneg ?_ (Real.exp_pos _).le
  unfold Segment.trialPath
  have := (D.layer F).nonneg b
  split_ifs <;> by_cases hg : G b <;> simp [hg,this]

theorem one_roll (A : Family (Ticket L n ι) N) (i : Fin N) (k : ι)
    {x z u v y : Site L} {G : Ticket L n ι → Prop}
    (ha : (D.target k).anchorsOk x z)
    (hp : (D.target k).eligible u v) (hy : y ∈ (D.target k).area)
    (hc : (∑ j, F.burden x z u v y (A j).1) ≤ 37/10)
    (he : ∀ a, F.Matches x z u v y a → G (a,some k)) :
    (D.target k).weight x z u v * (24/1000) ≤
      ∑ a, if (u,v,y) = F.portal a then D.restored F A i x z G (a,some k) else 0 := by
  have ht := D.roll_exp F ((D.target k).fits F ha hp hy) A i k hc
  apply le_trans (mul_le_mul_of_nonneg_left ht ((D.target k).weight_nn F.pos _ _ _ _))
  rw [Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rcases (F.roll_nn x z u v y a).eq_or_lt with hz|hz
  · rw [← hz,zero_mul,mul_zero]
    split
    · exact D.restored_nn _ _ _ _ _ _ _
    exact le_rfl
  have hm := F.roll_pos hz
  have hr : x = (D.layer F).src (a,some k) ∧ z = (D.layer F).dst (a,some k) :=
    ⟨(F.wing.fly_stays hm.1).1.symm,(F.wing.fly_stays hm.2.2.1).1.symm⟩
  rw [ite_eq_left (F.portal_eq hm).symm,restored,Segment.trialPath,
    ite_eq_left hr,ite_eq_left (he a hm),one_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (D.roll_lower F _ ha hp hy hm) (Real.exp_pos _).le

end Board

end

section

variable {n : ℕ} {h g : ℝ}

namespace Board

variable {ι : Type} [Fintype ι] (D : Board L h ι) (F : Frame L n h g)

theorem portal_sum (A : Family (Ticket L n ι) N) (i : Fin N) (k : ι)
    (x z : Site L) (G : Ticket L n ι → Prop) :
    (∑ u, ∑ v, ∑ y, ∑ a, if (u,v,y) = F.portal a then
      D.restored F A i x z G (a,some k) else 0) ≤ ∑ b, D.restored F A i x z G b := by
  have he := sum_over_key F.portal (fun a => D.restored F A i x z G (a,some k))
  rw [Fintype.sum_prod_type] at he
  simp_rw [Fintype.sum_prod_type (α₁ := Site L) (α₂ := Site L)] at he
  refine le_trans (le_of_eq (Eq.trans ?_ he)) ?_
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by congr 1
  rw [Fintype.sum_prod_type (α₁ := Route L n) (α₂ := Option ι)]
  refine sum_le_sum fun a _ => ?_
  exact single_le_sum (f := fun t => D.restored F A i x z G (a,t))
    (fun t _ => D.restored_nn _ _ _ _ _ _ _) (mem_univ (some k))

theorem offer_restored (A : Family (Ticket L n ι) N) (i : Fin N) (k : ι)
    {x z : Site L} {G : Ticket L n ι → Prop} (accept : Site L → Site L → Prop)
    (ha : (D.target k).anchorsOk x z)
    (hc : ∀ u v y, (D.target k).eligible u v → y ∈ (D.target k).area →
      (∑ j, F.burden x z u v y (A j).1) ≤ 37/10)
    (he : ∀ u v y, (D.target k).eligible u v → y ∈ (D.target k).area →
      accept u v → ∀ a, F.Matches x z u v y a → G (a,some k)) :
    (∑ u, ∑ v, if accept u v then (D.target k).weight x z u v else 0) *
      (D.target k).area.card * (24/1000) ≤ ∑ b, D.restored F A i x z G b := by
  apply le_trans _ (D.portal_sum F A i k _ _ G)
  simp only [Finset.sum_mul]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  have h₀ (y) (_ : y ∈ univ) :
      0 ≤ ∑ a, if (u,v,y) = F.portal a then D.restored F A i x z G (a,some k) else 0 :=
    sum_nonneg fun _ _ => by split; exact D.restored_nn _ _ _ _ _ _ _; exact le_rfl
  by_cases hu : accept u v ∧ 0 < (D.target k).weight x z u v
  · rw [ite_eq_left hu.1]
    have hp := (D.target k).weight_pins hu.2
    have hm := sum_le_sum (s := (D.target k).area) fun y hy =>
      D.one_roll F A i k ha hp hy (hc u v y hp hy) (he u v y hp hy hu.1)
    rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm ((D.target k).area.card:ℝ)] at hm
    apply hm.trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y hy _ => h₀ _ hy)
  apply le_trans _ (sum_nonneg h₀)
  split_ifs with he'
  · have hz := le_of_not_gt fun h' => hu ⟨he',h'⟩
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hz
      (Nat.cast_nonneg _)) (by norm_num)
  simp

end Board

end

section

variable {n : ℕ} {h g : ℝ}

namespace Board

variable {ι : Type} [Fintype ι] (D : Board L h ι) (F : Frame L n h g)

def stake (k : ι) (a : Ticket L n ι) :=
  let c := (D.target k).center
  F.side.via F.side.reverse (fun x y z => donor h (x-c) (y-c) (z-c)) a.1

theorem stake_range (k : ι) (a : Ticket L n ι) :
    0 ≤ D.stake F k a ∧ D.stake F k a ≤ 1 :=
  donor_range _ _ _ _

theorem stake_ready {k : ι} {a : Ticket L n ι} (ha : 0 < D.stake F k a) :
    (D.target k).anchorsOk ((D.layer F).src a) ((D.layer F).dst a) := by
  by_contra he
  let c := (D.target k).center
  let x := (D.layer F).src a
  let z := (D.layer F).dst a
  change 0 < donor h (x-c) (F.side.dst a.1.1-c) (z-c) at ha
  change ¬(Inside 12 (point h (x-c)) ∧ Inside 12 (point h (z-c))) at he
  simp [donor,failure,he] at ha

theorem stake_mass (k : ι) (x z : Site L) :
    (D.layer F).single (D.stake F k) x z =
      broadBody h (x-(D.target k).center) (z-(D.target k).center) *
        (1-failure h (x-(D.target k).center) (z-(D.target k).center)) := by
  let c := (D.target k).center
  let f := fun u y v => donor h (u-c) (y-c) (v-c)
  change (D.layer F).single (fun a => F.side.via F.side.reverse f a.1) x z = _
  rw [D.layer_total,viaKernel,of_apply,broadBody,Finset.sum_mul,
    ← Equiv.sum_comp (Equiv.subRight c) (fun y => weightedBody h (x-c) (z-c) y *
      (1-failure h (x-c) (z-c)))]
  refine sum_congr rfl fun y _ => ?_
  have hp : 0 ≤ largeTick h := by unfold largeTick;positivity
  change _ = weightedBody h (x-c) (z-c) (y-c) * _
  rw [weightedBody,walk_relocate hp,walk_relocate hp,walk_symm _ y x]
  unfold f donor
  ring

end Board

theorem Plot.total_weight (T : Plot L h) (x z : Site L) :
    ∑ u, ∑ v, T.weight x z u v =
    T.rate * offerMass h (x-T.center) (z-T.center) := by
  unfold weight offerMass
  simp only [← Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.subRight T.center)
    (fun u => ∑ v, shot h (x-T.center) (z-T.center) u v)]
  exact sum_congr rfl fun u _ => Equiv.sum_comp (Equiv.subRight T.center)
    (fun v => shot h (x-T.center) (z-T.center) (u-T.center) v)

end

section

variable {n : ℕ} {h g : ℝ}

namespace Board

variable {ι : Type} [Fintype ι] (D : Board L h ι) (F : Frame L n h g)

theorem restore_stake (k : ι) (x z : Site L) (accept : Site L → Site L → Prop)
    (ha : 4/5 * (∑ u, ∑ v, (D.target k).weight x z u v) ≤
      ∑ u, ∑ v, if accept u v then (D.target k).weight x z u v else 0) :
    112/10^10 * (D.layer F).single (D.stake F k) x z ≤
      (∑ u, ∑ v, if accept u v then (D.target k).weight x z u v else 0) *
        (D.target k).area.card * (24/1000) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)) (by norm_num))
  rw [Plot.total_weight]
  have hh := F.pos
  let T := D.target k
  have he : 196/100000/h^3 * (D.layer F).single (D.stake F k) x z ≤
      offerMass h (x-T.center) (z-T.center) := by
    rw [D.stake_mass]
    exact offer_floor F.size F.room _ _
  have hu := mul_le_mul_of_nonneg_left he T.rate_nn
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num)) (Nat.cast_nonneg _)) (by norm_num))
  let s := (D.layer F).single (D.stake F k) x z
  have hp : 0 ≤ s := (D.layer F).single_nn (fun a => (D.stake_range _ _ _).1) _ _
  have hd : 112/10^10 ≤ 4/5 * (196/100000/h^3) * (T.rate*T.area.card) * (24/1000) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left T.enough (by positivity)) (by norm_num))
    field_simp
    norm_num
  exact (mul_le_mul_of_nonneg_right hd hp).trans_eq (by dsimp [s,T];ring)

end Board

end

end BH

end

/-!
## How the four arc tests behave under confined replacements
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

def fenceSize (h : ℝ) := ⌈22*h⌉₊
def safetySize (h : ℝ) := ⌈32*h⌉₊ + 1

theorem inner_zone {d : ℝ} (hh : 5000 ≤ h) (hd : d ≤ 12)
    {x c : Site L} (he : Inside d (point h (x-c))) : Zone c (fenceSize h) x := by
  have hp : 0 < h := by linarith only [hh]
  apply Zone.rev
  intro j
  have hx := he j
  rw [point,abs_component hp,div_le_iff₀ hp] at hx
  have hx' : (radius ((x-c) j):ℝ) < (fenceSize h:ℝ) := by
    unfold fenceSize
    linarith only [hx,mul_le_mul_of_nonneg_right hd hp.le,hh,Nat.le_ceil (22*h)]
  exact_mod_cast hx'

theorem Zone.congr_right {x c : Site L} {r s : ℕ} (he : Zone c r x) (hr : r ≤ s) :
    Zone c s x := fun j => (he j).trans_le hr

theorem fenceSize_le (hh : 5000 ≤ h) : fenceSize h ≤ safetySize h := by
  unfold fenceSize safetySize
  exact (Nat.ceil_mono (by linarith only [hh])).trans (Nat.le_succ _)

theorem pin_zone {y x c : Site L} {r : ℕ} (hh : 5000 ≤ h)
    (hy : PinIn h (y-c)) (he : Zone y r x) (hr' : r ≤ 181/10*h) :
    Zone c (fenceSize h) x := by
  have hp : 0 < h := by linarith only [hh]
  have hs : Zone c ⌈(34/10)*h⌉₊ y := by
    apply Zone.rev
    intro j
    have hx := hy j
    rw [point,abs_component hp,div_le_iff₀ hp] at hx
    have ht : (radius ((y-c) j):ℝ) < (⌈(34/10)*h⌉₊:ℝ) := by
      linarith only [hx,hh,Nat.le_ceil (34/10*h)]
    exact_mod_cast ht
  apply (hs.trans he).congr_right
  have ht : (⌈34/10*h⌉₊:ℝ) + r ≤ (fenceSize h:ℝ) := by
    unfold fenceSize
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 34/10*h by positivity),hr',hh,Nat.le_ceil (22*h)]
  exact_mod_cast ht

namespace Arc

variable (R : Arc L n h g)

def Probe (c x y : Site L) := Inside 12 (point h (x-c)) ∧ PinIn h (y-c) ∧ R.Fit x y

def Safe (d : ℝ) (c : Site L) (m : ℕ) (B : Family (Film L n) N) :=
  ∀ x y, R.Probe c x y → ∑ j, R.against x y (B j) ≤ 119/100*d + 28/1000 + m*(49*g)

theorem probe_stays {c x y : Site L} (hq : R.Probe c x y) (hr : R.r ≤ 181/10*h)
    {a : Film L n} (ha : 0 < R.fly x y a) (j : MomentPair n) :
    Zone c (fenceSize h) (readAt L j a) :=
  pin_zone R.hsize hq.2.1 ((R.fly_stays ha).2.2 j) hr

theorem avoids {c c' x y : Site L} (hq : R.Probe c x y) (hr : R.r ≤ 181/10*h)
    (hc : ¬ Zone c (safetySize h + safetySize h) c') {b : Film L n}
    (hb : ∀ j, Zone c' (fenceSize h) (readAt L j b)) : R.against x y b = 0 := by
  refine sum_eq_zero fun a _ => ?_
  rcases (R.fly_nn x y a).eq_or_lt with ha|ha
  · rw [← ha,zero_mul]
  rw [seg,fee_sum]
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun j _ => ?_
  have hn : readAt L j a ≠ readAt L j b := by
    intro he
    have hu := R.probe_stays hq hr ha j
    rw [he] at hu
    exact hc ((hu.congr_right (fenceSize_le R.hsize)).trans
      ((hb j).rev.congr_right (fenceSize_le R.hsize)))
  rw [sameSite,ite_eq_right hn,mul_zero]

end Arc

end

section

variable {n : ℕ} {h g : ℝ}

theorem alter_sum {Ω : Type} (f : Ω → ℝ) (A : Family Ω N) (i : Fin N) (b : Ω) :
    ∑ j, f (Function.update A i b j) = ∑ j, f (A j) + f b - f (A i) := by
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j => f (A j)) (mem_univ i)]
  rw [sum_congr (s₂ := univ.erase i) (g := fun j => f (A j)) rfl (fun j hj =>
    by rw [Function.update_of_ne (mem_erase.mp hj).1]),Function.update_self]
  ring

namespace Arc

variable {R : Arc L n h g} {c : Site L} {d : ℝ} {m : ℕ} {B : Family (Film L n) N}

theorem Safe.step (hs : R.Safe d c m B) (i : Fin N) (b : Film L n) :
    R.Safe d c (m+1) (Function.update B i b) := by
  intro x y he
  rw [alter_sum,Nat.cast_add,Nat.cast_one]
  have hf : R.against x y b ≤ 49*g := R.fly_fixed he.2.2 b
  linarith only [hs x y he,hf,R.against_nn x y (B i)]

theorem Safe.far (hs : R.Safe d c m B) (i : Fin N) {b : Film L n}
    (hr : R.r ≤ 181/10*h) {c' : Site L}
    (hc : ¬ Zone c (safetySize h + safetySize h) c')
    (hb : ∀ j, Zone c' (fenceSize h) (readAt L j b)) :
    R.Safe d c m (Function.update B i b) := by
  intro x y he
  rw [alter_sum,R.avoids he hr hc hb,add_zero]
  exact le_trans (sub_le_self _ (R.against_nn _ _ _)) (hs x y he)

end Arc

namespace Frame

variable (F : Frame L n h g) {ι : Type}

def Quiet (c : Site L) (m : ℕ) (A : Family (Ticket L n ι) N) :=
  F.wing.Safe (11/8) c m ((fun a : Ticket L n ι => a.1.1.1) ∘ A) ∧
  F.inner.Safe (1/8) c m ((fun a : Ticket L n ι => a.1.1.2) ∘ A) ∧
  F.wing.Safe (11/8) c m ((fun a : Ticket L n ι => a.1.2.1) ∘ A) ∧
  F.inner.Safe (1/8) c m ((fun a : Ticket L n ι => a.1.2.2) ∘ A)

theorem quiet_step {c : Site L} {m : ℕ} {A : Family (Ticket L n ι) N}
    (hs : F.Quiet c m A) (i : Fin N) (b : Ticket L n ι) :
    F.Quiet c (m+1) (Function.update A i b) := by
  simp only [Quiet,Function.comp_update]
  exact ⟨hs.1.step _ _,hs.2.1.step _ _,hs.2.2.1.step _ _,hs.2.2.2.step _ _⟩

theorem wing_radius : F.wing.r ≤ 181/10*h := by
  change (⌈18*h⌉₊:ℝ) ≤ _
  have hp := F.pos
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 18*h),F.size]

theorem inner_radius : F.inner.r ≤ 181/10*h := by
  change (⌈41/10*h⌉₊:ℝ) ≤ _
  have hp := F.pos
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 41/10*h),F.size]

end Frame

end

section

variable {n : ℕ} {h g : ℝ}

namespace Plot

variable {ι : Type} {T : Plot L h} {F : Frame L n h g} {c x z u v y : Site L}

theorem wing_probe (F : Frame L n h g)
    (hx : Inside 12 (point h (x-c))) (hp : PinIn h (u-c)) : F.wing.Probe c x u :=
  ⟨hx,hp,F.wing_fit hx hp⟩

theorem inner_probe (F : Frame L n h g)
    (hp : PinIn h (u-c)) (hy : CoreIn h (y-c)) : F.inner.Probe c u y :=
  ⟨hp.smaller (by norm_num),hy.smaller (by norm_num),F.inner_fit hp hy⟩

theorem quiet_far {m : ℕ} {A : Family (Ticket L n ι) N} (hs : F.Quiet c m A)
    (hc : ¬ Zone c (safetySize h + safetySize h) T.center)
    (hx : T.anchorsOk x z) (hp : T.eligible u v) (hy : y ∈ T.area)
    {a : Route L n} (ha : F.Matches x z u v y a) (i : Fin N) (k : ι) :
    F.Quiet c m (Function.update A i (a,some k)) := by
  simp only [Frame.Quiet,Function.comp_update]
  have hy' := T.inside _ hy
  exact ⟨hs.1.far _ F.wing_radius hc (F.wing.probe_stays (wing_probe F hx.1 hp.1)
      F.wing_radius ha.1),
    hs.2.1.far _ F.inner_radius hc (F.inner.probe_stays (inner_probe F hp.1 hy')
      F.inner_radius ha.2.1),
    hs.2.2.1.far _ F.wing_radius hc (F.wing.probe_stays (wing_probe F hx.2 hp.2)
      F.wing_radius ha.2.2.1),
    hs.2.2.2.far _ F.inner_radius hc (F.inner.probe_stays (inner_probe F hp.2 hy')
      F.inner_radius ha.2.2.2)⟩

theorem burden_le {m : ℕ} {A : Family (Ticket L n ι) N} (hs : F.Quiet T.center m A)
    (hg : g ≤ 1/2^26) (hm : m ≤ 1000) (hx : T.anchorsOk x z)
    (hp : T.eligible u v) (hy : y ∈ T.area) :
    ∑ j, F.burden x z u v y (A j).1 ≤ 37/10 := by
  have h₁ := hs.1 _ _ (wing_probe F hx.1 hp.1)
  have h₂ := hs.2.1 _ _ (inner_probe F hp.1 (T.inside _ hy))
  have h₃ := hs.2.2.1 _ _ (wing_probe F hx.2 hp.2)
  have h₄ := hs.2.2.2 _ _ (inner_probe F hp.2 (T.inside _ hy))
  simp only [Function.comp_apply,Frame.burden,sum_add_distrib] at h₁ h₂ h₃ h₄ ⊢
  have hh : (m:ℝ) ≤ 1000 := by exact_mod_cast hm
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul hh hg F.coupl (by norm_num)]

end Plot

end

end BH

end

/-!
## Iterated insertion at separated targets in the interacting ensemble
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

abbrev Slot (L : ℕ) := Site L × Site L

structure Grading (L : ℕ) (ι : Type) where
  fee : ι → Slot L → Slot L → ℝ
  nn : ∀ k a b, 0 ≤ fee k a b
  cap : ι → ℝ

namespace Frame

variable (F : Frame L n h g)

def pins (a : Ticket L n ι) : Slot L := (F.inner.seg.src a.1.1.2,F.inner.seg.src a.1.2.2)

omit [Fintype ι] in
theorem pins_match {x z u v y : Site L} {a : Route L n} (k : ι)
    (he : F.Matches x z u v y a) : F.pins (a,some k) = (u,v) :=
  Prod.ext (F.inner.fly_stays he.2.1).1 (F.inner.fly_stays he.2.2.2).1

end Frame

namespace Board

variable (D : Board L h ι) (F : Frame L n h g) (R : Grading L ι)

def addr (k : ι) := (D.target k).center

def pool (k : ι) : Pool (Ticket L n ι) where
  ready a := a.2 = some k ∧ (D.target k).eligible (F.pins a).1 (F.pins a).2
  score a b := R.fee k (F.pins a) (F.pins b)
  nonneg _ _ := R.nn _ _ _
  bound := R.cap k

def deficiency (k : ι) (m : ℕ) (A : Family (Ticket L n ι) N) :=
  ((D.pool F R k).rank A:ℝ) ≤ floorRate (healingCount L N h)+m ∧
    94/100*healingCount L N h-m ≤ (∑ i, D.stake F k (A i)) ∧
    F.Quiet (D.addr k) m A

theorem deficient_step {k : ι} {m : ℕ} {A : Family (Ticket L n ι) N}
    (he : D.deficiency F R k m A) (i : Fin N) (b : Ticket L n ι) :
    D.deficiency F R k (m+1) (Function.update A i b) := by
  refine ⟨?_,?_,F.quiet_step he.2.2 _ _⟩
  · have ht : (((D.pool F R k).rank (Function.update A i b)):ℝ) ≤
        (D.pool F R k).rank A + (1:ℝ) := by
      exact_mod_cast (D.pool F R k).rank_change A i b
    push_cast
    linarith only [ht,he.1]
  rw [alter_sum]
  push_cast
  linarith only [he.2.1,(D.stake_range F k (A i)).2,(D.stake_range F k b).1]

theorem deficient_far {k j : ι} {A : Family (Ticket L n ι) N} {i : Fin N}
    (he : D.deficiency F R j 0 A)
    (hc : ¬ Zone (D.addr j) (safetySize h + safetySize h) (D.addr k))
    (hn : j ≠ k) (hd : 0 < D.stake F k (A i)) {u v y : Site L}
    (hp : (D.target k).eligible u v) (hy : y ∈ (D.target k).area)
    {a : Route L n} (ha : F.Matches ((D.layer F).src (A i)) ((D.layer F).dst (A i)) u v y a) :
    D.deficiency F R j 0 (Function.update A i (a,some k)) := by
  have hx := D.stake_ready F hd
  refine ⟨?_,?_,Plot.quiet_far he.2.2 hc hx hp hy ha _ _⟩
  · apply le_trans _ he.1
    exact Nat.cast_le.mpr ((D.pool F R j).no_rank_gain A i (a,some k)
      (fun h => hn (Option.some.inj h.1).symm))
  have ht : D.stake F j (A i) ≤ 0 := by
    apply le_of_not_gt
    intro ht
    have h₁ := (inner_zone F.size le_rfl (D.stake_ready F ht).1).congr_right (fenceSize_le F.size)
    have h₂ := (inner_zone F.size le_rfl hx.1).congr_right (fenceSize_le F.size)
    exact hc (h₁.trans h₂.rev)
  rw [alter_sum]
  linarith only [he.2.1,ht,(D.stake_range F j (a,some k)).1]

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Grading

variable (R : Grading L ι)

def surcharge (k : ι) (p : Family (Slot L) N) (I : Finset (Fin N)) (u v : Site L) :=
  R.fee k (u,v) (u,v) +
    ∑ j ∈ I, (R.fee k (u,v) (p j) + R.fee k (p j) (u,v))

def Retains (D : Board L h ι) (N : ℕ) :=
  ∀ k, ∀ x z, (D.target k).anchorsOk x z → ∀ (p : Family (Slot L) N) (I : Finset (Fin N)),
    (I.card:ℝ) ≤ floorRate (healingCount L N h)+1000 →
    (∀ j ∈ I, (D.target k).eligible (p j).1 (p j).2) →
    4/5 * (∑ u, ∑ v, (D.target k).weight x z u v) ≤
      ∑ u, ∑ v, if R.surcharge k p I u v ≤ R.cap k then (D.target k).weight x z u v else 0

end Grading

namespace Board

variable (D : Board L h ι) (F : Frame L n h g) (R : Grading L ι)

theorem replace_one {M : Op L N} (hM : ∀ x y, 0 ≤ closure M x y)
    (hg : g ≤ 1/2^26) (hr : R.Retains D N)
    {I : Finset ι} (hs : Separated I D.addr (safetySize h)) (k : ι) (hk : k ∈ I)
    (m : ℕ) (hm : m < 1000) (J : Finset ι) (hj : J ⊆ I) (hn : k ∉ J) :
    (D.pool F R k).Exchange (D.layer F).anchors (D.stake F k) (112/10^10)
      ((D.layer F).massAt M)
      (fun A => D.deficiency F R k m A ∧ ∀ j ∈ J, D.deficiency F R j 0 A)
      (fun A => D.deficiency F R k (m+1) A ∧ ∀ j ∈ J, D.deficiency F R j 0 A) := by
  apply (D.layer F).exchange_build hM (D.layer_cost F)
    (fun _ => (D.stake_range _ _ _).1) (by norm_num)
  intro A hA i _ hd
  let x := (D.layer F).src (A i)
  let z := (D.layer F).dst (A i)
  let P := D.pool F R k
  let p := F.pins ∘ A
  let accept := fun u v => R.surcharge k p (P.pick A) u v ≤ R.cap k
  have ha := D.stake_ready F hd
  have hs₀ : ((P.pick A).card:ℝ) ≤ floorRate (healingCount L N h)+1000 := by
    apply hA.1.1.trans
    exact add_le_add_right (by exact_mod_cast hm.le) _
  have h₁ := hr k x z ha p (P.pick A) hs₀ (fun j hj => ((P.pick_valid A).1 j hj).2)
  refine le_trans (D.restore_stake F k x z accept h₁) ?_
  let G := fun b => P.CanAdd A b ∧ D.deficiency F R k (m+1) (Function.update A i b) ∧
    ∀ j ∈ J, D.deficiency F R j 0 (Function.update A i b)
  refine le_trans (D.offer_restored F A i k (G := G) accept ha ?_ ?_) ?_
  case refine_3 =>
    apply le_of_eq
    apply sum_congr rfl
    intro b _
    unfold restored Segment.trialPath
    simp only [G,P]
    split_ifs <;> rfl
  · exact fun u v y hp hy => Plot.burden_le hA.1.2.2 hg hm.le ha hp hy
  intro u v y hp hy hv a he
  have hpin := F.pins_match k he
  refine ⟨⟨⟨rfl,?_⟩,?_⟩,D.deficient_step F R hA.1 _ _,?_⟩
  · rw [hpin]
    exact hp
  · change R.surcharge k p (P.pick A) (F.pins (a,some k)).1 (F.pins (a,some k)).2 ≤ R.cap k
    rw [hpin]
    exact hv
  intro j h
  have hne : j ≠ k := ne_of_mem_of_not_mem h hn
  exact D.deficient_far F R (hA.2 _ h) (hs (hj h) hk hne) hne hd hp hy he

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

theorem deficit_tail (s : Scale L N g h) {M : Op L N} (hM : ∀ x y, 0 ≤ closure M x y)
    {R : Grading L ι} (hr : R.Retains D N)
    {I : Finset ι} (hs : Separated I D.addr (safetySize h)) :
    chance ((D.layer F).massAt M) (fun A => ∀ i ∈ I, D.deficiency F R i 0 A) ≤
      Real.exp (-440*I.card) * ∑ A, F.scene.massAt M A := by
  rw [← F.scene.dye_total (D.color F) M]
  apply pool_tail s.bulk_floor ((D.layer F).massAt M) (fun _ =>
    mul_nonneg (Segment.value_nn _ _) (hM _ _)) (D.layer F).anchors I
    (D.pool F R) (D.stake F) (D.deficiency F R)
  · exact fun k _ => D.stake_range F k
  · exact fun _ _ _ _ _ ha => ha.2.1
  · exact fun _ _ _ _ _ ha => ha.1
  exact D.replace_one F R hM s.small hr hs

def flat (L : ℕ) (ι : Type) : Grading L ι where
  fee _ _ _ := 0
  nn _ _ _ := le_rfl
  cap _ := 0

theorem flat_retains (D : Board L h ι) (N : ℕ) (hp : 0 < h) :
    (flat L ι).Retains D N := by
  intro k x z _ p I _ _
  simp only [Grading.surcharge,flat,add_zero,sum_const_zero,le_refl,ite_true]
  exact mul_le_of_le_one_left (sum_nonneg fun u _ => sum_nonneg fun v _ =>
    (D.target k).weight_nn hp _ _ _ _) (by norm_num)

end Board

end

end BH

end

/-!
## Integrating the three unobserved arcs
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

theorem MatLimit.below {X Y : Type} [Fintype X] [Fintype Y]
    {m : ℕ → Matrix X Y ℝ} {M : Matrix X Y ℝ} (he : MatLimit m M)
    (hp : ∀ i j, 0 < M i j) :
    ∀ᶠ n in atTop, ∀ i j, m n i j ≤ 2*M i j := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  exact (he i j).eventually (eventually_le_nhds (by linarith only [hp i j]))

theorem Segment.compare_trace {Ω : Type} [Fintype Ω] (S : Segment L Ω)
    {M : Op L N} {D : Raw L N} (hD : ∀ i j, D i j ≤ 2 * closure M i j)
    {f : Family Ω N → ℝ} (hf : ∀ A, 0 ≤ f A) :
    (D * S.measure N f).trace ≤ 2 * S.closed M f := by
  rw [closed_trace,← closure_trace]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right (hD i j)
  rw [measure_apply]
  exact sum_nonneg fun A _ => mul_nonneg (hf A) (S.fixed_nn _ _ _)

theorem Segment.fork_side {Ω : Type} [Fintype Ω] (S : Segment L Ω)
    {M : Op L N} (hm : Mᵀ = M) (f : Family Ω N → ℝ) :
    S.fork.closed M (fun A => f (Prod.snd ∘ A)) =
    S.fork.closed M (fun A => f (Prod.fst ∘ A)) := by
  simp only [fork,closed_trace,← closure_trace,measure_first,measure_second,reverse_matrix,
    reverse_measure]
  rw [← trace_transpose,transpose_mul,transpose_mul,transpose_transpose,
    closure_symm hm,Matrix.trace_mul_comm]

theorem Segment.fork_first {Ω : Type} [Fintype Ω] (S : Segment L Ω)
    (M : Op L N) (f : Family Ω N → ℝ) :
    S.fork.closed M (fun A => f (Prod.fst ∘ A)) =
    (S.reverse.matrix N * closure M * S.measure N f).trace := by
  rw [fork,closed_trace,← closure_trace,measure_first,trace_mul_cycle',Matrix.mul_assoc]

theorem Segment.fork_wing {Ω T : Type} [Fintype Ω] [Fintype T]
    (S : Segment L Ω) (D : Segment L T) (M : Op L N) (f : Family Ω N → ℝ) :
    (S.link D).fork.closed M (fun A => f ((fun a => a.1.1) ∘ A)) =
    (D.matrix N * ((S.link D).reverse.matrix N * closure M) * S.measure N f).trace := by
  refine Eq.trans ((S.link D).fork_first M (fun a => f (Prod.fst ∘ a))) ?_
  rw [measure_first,
    trace_mul_cycle']
  simp only [Matrix.mul_assoc]

theorem Segment.fork_inner {Ω T : Type} [Fintype Ω] [Fintype T]
    (S : Segment L Ω) (D : Segment L T) (M : Op L N) (f : Family T N → ℝ) :
    (S.link D).fork.closed M (fun A => f ((fun a => a.1.2) ∘ A)) =
    ((S.link D).reverse.matrix N * closure M * S.matrix N * D.measure N f).trace := by
  refine Eq.trans ((S.link D).fork_first M (fun a => f (Prod.snd ∘ a))) ?_
  rw [measure_second]
  simp only [Matrix.mul_assoc]

end

section

variable {n : ℕ} {h g : ℝ}

def slabGap (β h : ℝ) := β-(largeTick h+largeTick h)

theorem slabGap_pos {β : ℝ} (hh : 5000 ≤ h) (hb : 2^18*h^2 ≤ β) : 0 < slabGap β h := by
  unfold slabGap largeTick
  linarith only [hb,pow_le_pow_left₀ (by norm_num) hh 2]

theorem side_length (h : ℝ) : wingTick h + innerTick h = largeTick h := by
  unfold largeTick wingTick innerTick
  ring

def quad (L : ℕ) {g t r : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (hr : 0 ≤ r) (n : ℕ) :=
  (runFilm L hg ht n).link (runFilm L hg hr n)

theorem side_limit (L : ℕ) (hg : 0 ≤ g) (hh : 5000 ≤ h) :
    Approaches (quad L hg (show 0 ≤ wingTick h by unfold wingTick;positivity)
      (show 0 ≤ innerTick h by unfold innerTick;positivity)) g (largeTick h) := by
  rw [← side_length]
  exact (film_limit _ hg (by linarith only [(tick_sizes hh).1,(tick_sizes hh).2.1])).link
    (film_limit _ hg (by linarith only [(tick_sizes hh).1]))

def cutaway (L N : ℕ) (g h β : ℝ) := bare L N g (slabGap β h)

theorem cutaway_limits (L N : ℕ) {β : ℝ} (hg : 0 ≤ g)
    (hh : 5000 ≤ h) (hb : 2^18*h^2 ≤ β) :
    ∀ᶠ n in atTop, ∀ F : Frame L n h g,
      (∀ X Y, (F.inner.seg.matrix N * (F.side.reverse.matrix N * closure (cutaway L N g h β))) X Y ≤
        2 * closure (bare L N g (β-wingTick h)) X Y) ∧
      (∀ X Y, (F.side.reverse.matrix N * closure (cutaway L N g h β) * F.wing.seg.matrix N) X Y ≤
        2 * closure (bare L N g (β-innerTick h)) X Y) := by
  have hr : 0 < innerTick h := by linarith only [(tick_sizes hh).1]
  have ht : 0 < wingTick h := hr.trans_le (tick_sizes hh).2.1
  have hk := ((side_limit L hg hh).reverse N).mul (MatLimit.const (closure (cutaway L N g h β)))
  unfold cutaway at hk
  rw [paths_closure] at hk
  have hs := (film_limit L hg hr N).mul hk
  have hd := hk.mul (film_limit L hg ht N)
  rw [paths_closure,show innerTick h+(largeTick h+slabGap β h) = β-wingTick h
    by unfold slabGap; linarith only [side_length h]] at hs
  rw [closure_paths,show largeTick h+slabGap β h+wingTick h = β-innerTick h
    by unfold slabGap; linarith only [side_length h]] at hd
  have hu : 0 < β-wingTick h := by
    have := slabGap_pos hh hb
    unfold slabGap at this; linarith only [this,side_length h,hr,ht]
  have hv : 0 < β-innerTick h := by linarith only [hu,(tick_sizes hh).2.1]
  filter_upwards [hs.below (closure_pos g hu),hd.below (closure_pos g hv)] with n hs' hd' F
  exact ⟨hs',hd'⟩

end

end BH

end

/-!
## Uniform control of time slices and donor counts in the marked ensemble
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

def chooseLeg {Ω : Type} (b : Bool) (a : Ω × Ω) := if b then a.2 else a.1

def frameRead (b w : Bool) (a : Route L n) : Film L n :=
  chooseLeg w (chooseLeg b a)

def SceneControl (F : Frame L n h g) (N : ℕ) (β : ℝ) :=
  ∀ (b w : Bool) (i : MomentPair n),
    Dominated (F.scene.massAt (cutaway L N g h β))
      (fun A => observe (frameRead b w ∘ A) i) g β (4*sectorZ L N g β)

theorem four_controls (L N : ℕ) {β : ℝ} (hg : 0 ≤ g)
    (hh : 5000 ≤ h) (hb : 2^18*h^2 ≤ β) :
    ∀ᶠ n in atTop, ∀ F : Frame L n h g, SceneControl F N β := by
  have hr : 0 < innerTick h := by linarith only [(tick_sizes hh).1]
  have ht : 0 < wingTick h := hr.trans_le (tick_sizes hh).2.1
  have hu : wingTick h ≤ β := by linarith only [hb,(tick_sizes hh).2.2,sq_nonneg h]
  have hv : innerTick h ≤ β := (tick_sizes hh).2.1.trans hu
  filter_upwards [cutaway_limits L N hg hh hb,read_control L N hg hr hv
    (by norm_num : (1:ℝ) < 2),read_control L N hg ht hu (by norm_num : (1:ℝ) < 2)]
    with n h₀ h₁ h₂ F b w i f hf
  let fn := fun A : Family (Film L n) N => f (observe A i)
  let M := cutaway L N g h β
  let leg := fun A : Family (Film L n × Film L n) N => fn (chooseLeg w ∘ A)
  have he :
      F.scene.closed M (fun A => leg (chooseLeg b ∘ A)) =
      F.scene.closed M (fun A => leg (Prod.fst ∘ A)) := by
    cases b
    · rfl
    exact F.side.fork_side (bare_symm _ _ _ _) leg
  change F.scene.closed M (fun A => leg (chooseLeg b ∘ A)) ≤ _
  rw [he]
  have hf' : ∀ A, 0 ≤ fn A := fun _ => hf _
  cases w
  · refine le_trans (le_of_eq (F.wing.seg.fork_wing F.inner.seg M fn)) ?_
    apply le_trans (F.wing.seg.compare_trace (h₀ F).1 hf')
    have hw : F.wing.seg.closed (bare L N g (β-wingTick h)) fn ≤
        2 * (sectorZ L N g β * testAvg g β 0 f) := h₂ i f hf
    linarith only [hw]
  refine le_trans (le_of_eq (F.wing.seg.fork_inner F.inner.seg M fn)) ?_
  apply le_trans (F.inner.seg.compare_trace (h₀ F).2 hf')
  have hw : F.inner.seg.closed (bare L N g (β-innerTick h)) fn ≤
      2 * (sectorZ L N g β * testAvg g β 0 f) := h₁ i f hf
  linarith only [hw]

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Frame

theorem mass_limit (s : Scale L N g h) {β : ℝ} (hb : 2^18*h^2 ≤ β) :
    ∀ᶠ n in atTop, ∀ F : Frame L n h g,
      (∑ A, F.scene.massAt (cutaway L N g h β) A) ≤ 2 * sectorZ L N g β := by
  have hi := side_limit L s.coupling.le s.size
  have ht := pin_limit hi hi.reverse β (fun _ : Fock L N => (1:ℝ))
  have hp : 0 < β := by have := s.pos;exact lt_of_lt_of_le (by positivity) hb
  have hc : testAvg g β 0 (fun _ : Fock L N => (1:ℝ)) = 1 := by
    rw [testAvg_diag,ext_state _ _ _ hp]
    simp only [mul_one]
    exact state_trace _ _ _ _
  simp only [hc,mul_one,Segment.closed,Function.comp_apply,one_mul] at ht
  filter_upwards [ht.eventually (eventually_le_nhds
    (show sectorZ L N g β < 2 * sectorZ L N g β by linarith only [sector_pos L N g β]))]
    with n hn F
  exact hn

end Frame

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def law (N : ℕ) (β : ℝ) := (D.layer F).massAt (cutaway L N g h β)

theorem law_nn {β : ℝ} (hb : 2^18*h^2 ≤ β) (A : Family (Ticket L n ι) N) :
    0 ≤ D.law F N β A :=
  mul_nonneg ((D.layer F).value_nn _) (closure_pos g (slabGap_pos F.size hb) _ _).le

theorem law_read {β : ℝ} (hs : SceneControl F N β) (b w : Bool) (i : MomentPair n) :
    Dominated (D.law F N β) (fun A => BH.observe ((frameRead b w ∘ Prod.fst) ∘ A) i)
      g β (4*sectorZ L N g β) := by
  intro f hf
  have he := F.scene.dye_closed (D.color F) (cutaway L N g h β)
    (fun A => f (BH.observe (frameRead b w ∘ A) i))
  exact he.trans_le (hs b w i f hf)

def Thin (k : ι) (A : Family (Ticket L n ι) N) :=
  ∑ i, D.stake F k (A i) ≤ 94/100*healingCount L N h

theorem thin_bound {I : Finset ι} {β : ℝ} (hb : 2^18*h^2 ≤ β)
    (he : F.scene.closed (cutaway L N g h β)
        (fun A => if (∑ i, F.side.via F.side.reverse (theirTriple I D.addr (donor h)) (A i)) ≤
          94/100 * (healingCount L N h * I.card) then 1 else 0) ≤
      4 * sectorZ L N g β * Real.exp (4-6/10^8*healingCount L N h*I.card)) :
    chance (D.law F N β) (fun A => ∀ k ∈ I, D.Thin F k A) ≤
      4 * sectorZ L N g β * Real.exp (4-6/10^8*healingCount L N h*I.card) := by
  rw [← F.scene.dye_closed (D.color F)] at he
  apply le_trans _ he
  apply sum_le_sum
  intro A _
  simp only [Function.comp_apply,ite_mul,zero_mul,one_mul]
  have hl (ht : ∀ k ∈ I, D.Thin F k A) :
      (∑ i, F.side.via F.side.reverse (theirTriple I D.addr (donor h)) (A i).1) ≤
          94/100 * (healingCount L N h * I.card) := by
    have hw := sum_le_sum (s := I) fun k hk => show (∑ i, D.stake F k (A i)) ≤ _ from ht k hk
    rw [sum_comm,sum_const,nsmul_eq_mul] at hw
    exact hw.trans_eq (by ring)
  split_ifs <;> first | exact le_rfl | exact D.law_nn _ hb _ | solve_by_elim

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

theorem thin_limit (D : Board L h ι) (s : Scale L N g h) (hl : 512*h ≤ L+3)
    {β : ℝ} (hb : 2^18*h^2 ≤ β) {I : Finset ι}
    (hs : Separated I D.addr (safetySize h)) :
    ∀ᶠ n in atTop, ∀ F : Frame L n h g,
      chance (D.law F N β) (fun A => ∀ k ∈ I, D.Thin F k A) ≤
        4 * sectorZ L N g β * Real.exp (4-6/10^8*healingCount L N h*I.card) := by
  have hi := side_limit L s.coupling.le s.size
  have hn := Frame.eventually s.coupling.le s.size hl
  have hp := s.pos
  have hw := s.donor_supply hl hb (r := ⌈32*h⌉₊)
    (by linarith only [hp,Nat.le_ceil (32*h)])
    (by linarith only [s.size,Nat.ceil_lt_add_one (by positivity : 0 ≤ 32*h)])
    hs hi hi.reverse (hn.mono fun _ F => F.side_walk)
    (hn.mono fun _ F => F.side.reverse_walk F.side_walk)
  filter_upwards [hw] with n ht F
  exact D.thin_bound F hb ht

def Samples (D : Board L h ι) (F : Frame L n h g) (N : ℕ) (β : ℝ) :=
  SceneControl F N β ∧
    (∑ A, F.scene.massAt (cutaway L N g h β) A) ≤ 2 * sectorZ L N g β ∧
    ∀ I, Separated I D.addr (safetySize h) →
      chance (D.law F N β) (fun A => ∀ k ∈ I, D.Thin F k A) ≤
        4 * sectorZ L N g β * Real.exp (4-6/10^8*healingCount L N h*I.card)

theorem samples_limit (D : Board L h ι) (s : Scale L N g h) (hl : 512*h ≤ L+3)
    {β : ℝ} (hb : 2^18*h^2 ≤ β) :
    ∀ᶠ n in atTop, ∀ F : Frame L n h g, D.Samples F N β := by
  have he : ∀ᶠ n in atTop, ∀ I, Separated I D.addr (safetySize h) →
      ∀ F : Frame L n h g, chance (D.law F N β) (fun A => ∀ k ∈ I, D.Thin F k A) ≤
        4 * sectorZ L N g β * Real.exp (4-6/10^8*healingCount L N h*I.card) := by
    apply eventually_all.mpr
    intro I
    by_cases hi : Separated I D.addr (safetySize h)
    · exact (D.thin_limit s hl hb hi).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => False.elim (hi h)
  filter_upwards [he,four_controls L N s.coupling.le s.size hb,
    Frame.mass_limit s hb] with n he h₀ h₁ F
  exact ⟨h₀ F,h₁ F,fun I h => he I h F⟩

end Board

end

end BH

end

/-!
## Localized tests on separated families of four-arc paths
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} {I : Finset ι} {c : ι → Site L}

theorem exists_pos_of_sum_pos {s : Finset ι} {f : ι → ℝ} (he : 0 < ∑ i ∈ s, f i) :
    ∃ i ∈ s, 0 < f i := by
  by_contra! h
  exact not_le.mpr he (sum_nonpos h)

theorem separated_sums {r : ℕ} (hs : Separated I c r)
    (f : ι → ℝ) (hf : ∀ i ∈ I, 0 ≤ f i)
    (z : Site L) (hz : ∀ i ∈ I, 0 < f i → Zone (c i) r z)
    {u : ℝ} (hu : 0 ≤ u) (he : ∀ i ∈ I, f i ≤ u) :
    ∑ i ∈ I, f i ≤ u := by
  by_cases hx : ∃ i ∈ I, 0 < f i
  · obtain ⟨i,hi,hp⟩ := hx
    rw [sum_eq_single_of_mem i hi]
    · exact he i hi
    intro j hj h
    apply le_antisymm _ (hf j hj)
    exact le_of_not_gt fun hj' => hs hj hi h ((hz j hj hj').trans (hz i hi hp).rev)
  exact (sum_nonpos fun i hi => le_of_not_gt fun h => hx ⟨i,hi,h⟩).trans hu

theorem separated_sparse {r s k : ℕ} (hs : Separated I c r) (hk : s+k ≤ r)
    (f : ι → Landscape L) (hf : ∀ i ∈ I, ∀ z, 0 ≤ f i z)
    (hz : ∀ i ∈ I, ∀ z, 0 < f i z → Zone (c i) s z)
    (he : ∀ i ∈ I, ∑ z, f i z ≤ 1) :
    Sparse k (fun z => ∑ i ∈ I, f i z) 1 := by
  intro z
  rw [sum_comm]
  refine separated_sums hs _ (fun i hi => sum_nonneg fun y _ => hf i hi _)
    z ?_ zero_le_one ?_
  · intro i hi hp
    obtain ⟨y,hy,h⟩ := exists_pos_of_sum_pos hp
    have hj : Zone (z+y) k z := by
      unfold Zone;rw [add_sub_cancel_left]
      simpa only [Zone,sub_zero] using cube_zone hy
    exact ((hz i hi _ h).trans hj).congr_right hk
  intro i hi
  rw [← sum_image (g := fun y => z+y) (f := f i) (add_right_injective z).injOn]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hf i hi y))
    (he _ hi)

theorem separated_cover {r s : ℕ} (hs : Separated I c r) (hr : 0 < r) :
    (I.image (corner s ∘ c)).card = I.card := by
  apply card_image_of_injOn
  intro i hi j hj he
  change corner s (c i) = corner s (c j) at he
  have hv : c i = c j := by
    funext t
    exact sub_left_inj.mp (congrFun he t)
  by_contra hn
  apply hs hi hj hn
  intro t
  rw [hv,sub_self,Pi.zero_apply]
  simp [radius,hr]

theorem covered_sum {s : ℕ} (f : ι → Landscape L)
    (hz : ∀ i ∈ I, ∀ z, 0 < f i z → Zone (c i) s z)
    (z : Site L) (he : 0 < ∑ i ∈ I, f i z) :
    covered (2*s) (I.image (corner s ∘ c)) z := by
  obtain ⟨i,hi,hp⟩ := exists_pos_of_sum_pos he
  have ht : Zone 0 s (z-c i) := by
    unfold Zone
    rw [zero_sub,neg_sub]
    exact hz i hi z hp
  exact ⟨corner s (c i),mem_image_of_mem (corner s ∘ c) hi,z-corner s (c i),ht.cover,
    (add_sub_cancel _ _).symm⟩

end

section

variable {n : ℕ} {h g : ℝ}

theorem sizes_le (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) :
    (⌈8*h⌉₊ ≤ L+3 ∧ 8*h ≤ (⌈8*h⌉₊:ℝ)) ∧
    (2*fenceSize h : ℕ) ≤ (100:ℝ)*h ∧
    fenceSize h+⌈8*h⌉₊ ≤ safetySize h := by
  have hp : 0 < h := by linarith only [hh]
  have hs := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*h)
  have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ 22*h)
  unfold fenceSize safetySize
  refine ⟨⟨?_,Nat.le_ceil _⟩,?_,?_⟩
  · exact_mod_cast (show (⌈8*h⌉₊:ℝ) ≤ L+3 by linarith only [hs,hl,hh])
  · push_cast;linarith only [ht,hh]
  exact_mod_cast (show (⌈22*h⌉₊:ℝ) + ⌈8*h⌉₊ ≤ (⌈32*h⌉₊:ℝ)+1 by
    linarith only [hs,ht,hh,Nat.le_ceil (32*h)])

theorem sum_integral {ι : Type} {T : Type} [Fintype T] (δ : T → ℝ)
    (I : Finset ι) (f : ι → T → Landscape L) (Y : T → Fock L N) :
    g * integralObs δ (fun i z => ∑ k ∈ I, f k i z) Y =
      ∑ k ∈ I, g * integralObs δ (f k) Y := by
  have he (i : T) : countW (fun z => ∑ k ∈ I, f k i z) (Y i) =
      ∑ k ∈ I, countW (f k i) (Y i) := by
    simp only [countW,sum_mul]
    rw [sum_comm]
  simp only [integralObs,he,mul_sum]
  rw [sum_comm]

theorem Arc.probe_exposure (R : Arc L n h g) {c x y : Site L}
    (hq : R.Probe c x y) (hr : R.r ≤ 181/10*h) (i : MomentPair n)
    (z : Site L) (hz : 0 < exposure (R.fly x y) i z) :
    Zone c (fenceSize h) z := by
  obtain ⟨a,_,ha⟩ := exists_pos_of_sum_pos hz
  unfold sameSite at ha
  split_ifs at ha with he
  · rw [one_mul] at ha
    rw [← he]
    exact R.probe_stays hq hr ha i
  simp at ha

theorem count_probe {ι : Type} (I : Finset ι) (R : Arc L n h g)
    {c : ι → Site L} {j : ι → Slot L}
    (hq : ∀ k ∈ I, R.Probe (c k) (j k).1 (j k).2) (i : MomentPair n) :
    ∑ z, (∑ k ∈ I, exposure (R.fly (j k).1 (j k).2) i z) = I.card := by
  rw [sum_comm]
  simp_rw [exposure_sum]
  rw [sum_congr rfl (g := fun _ => 1)
    (fun k hk => R.fly_total (hq k hk).2.2.1)]
  simp

end

end BH

end

/-!
## Simultaneous large-exposure exceptions over all admissible pins
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

namespace Arc

variable {ι Ω : Type} [Fintype Ω] {I : Finset ι} {c : ι → Site L} {β d C : ℝ}
  (s : Scale L N g h) (R : Arc L n h g) (p : Ω → ℝ)
  (B : Ω → Family (Film L n) N)

include s

theorem probe_tail (hb : 2^18*h^2 ≤ β) (hr : R.r ≤ 181/10*h)
    (ht : R.t = d*h^2) (hs : Separated I c (safetySize h)) (hi : I.Nonempty)
    (hp : ∀ a, 0 ≤ p a) (hC : 0 ≤ C)
    (hy : ∀ i, Dominated p (fun a => observe (B a) i) g β C)
    (j : ι → Slot L) (hq : ∀ k ∈ I, R.Probe (c k) (j k).1 (j k).2) :
    chance p (fun a => ∀ k ∈ I, 119/100*d+28/1000 ≤
        ∑ l, R.against (j k).1 (j k).2 (B a l)) ≤
      C * Real.exp (-499*Real.log h*I.card) := by
  let f := fun k => exposure (R.fly (j k).1 (j k).2)
  let J := I.image (corner (fenceSize h) ∘ c)
  have hj : J.card = I.card := separated_cover hs (Nat.succ_pos _)
  have hf (k : ι) (i : MomentPair n) (z : Site L) : 0 ≤ f k i z :=
    exposure_nn (R.fly_nn _ _) _ _
  have hz (k) (hk : k ∈ I) (i z) (he : 0 < f k i z) : Zone (c k) (fenceSize h) z :=
    R.probe_exposure (hq k hk) hr i z he
  have hu := sizes_le R.hsize R.room
  rw [← hj]
  apply s.arc_tail (by linarith only [R.room,R.hsize]) hb hu.1.1 hu.1.2
    hu.2.1 (show J.Nonempty from hi.image _) R.steps R.step_pos R.fine
    (R.total.trans ht) p (fun i a => observe (B a) i) hp hC hy
    (fun i z => ∑ k ∈ I, f k i z)
  · exact fun _ _ => sum_nonneg (fun k _ => hf _ _ _)
  · exact fun i z => separated_sums hs _ (fun _ _ => hf _ _ _) z
      (fun k hk h' => (hz k hk i z h').congr_right (fenceSize_le R.hsize))
      (returnCap_pos R.step_pos.le i).le (fun k hk => R.fly_cap (hq k hk).2.2 i z)
  · exact fun i => separated_sparse hs hu.2.2 (fun k => f k i) (fun k _ => hf k i)
      (fun k hk => hz k hk i) (fun k hk => by
        unfold f
        rw [exposure_sum,R.fly_total (hq k hk).2.2.1])
  · exact fun i z => covered_sum (fun k => f k i) (fun k hk => hz k hk i) z
  · intro i
    rw [hj]
    exact (count_probe I R hq i).le
  intro a ha
  rw [hj,sum_integral _ I f]
  have hc := sum_le_sum (s := I) ha
  rw [sum_const,nsmul_eq_mul,mul_comm] at hc
  exact hc.trans_eq (sum_congr rfl fun _ _ => R.against_total _ _ _)

end Arc

end

section

variable {n : ℕ} {h g : ℝ}

namespace Arc

variable (R : Arc L n h g)

def probes (c : Site L) :=
  univ.filter (fun p : Slot L => R.Probe c p.1 p.2)

theorem probes_card (c : Site L) : ((R.probes c).card:ℝ) ≤ h^12 := by
  let s := fenceSize h
  let J := cube L (2*s)
  let sh := fun x => x - corner s c
  have hu {x : Site L} (hx : Inside 12 (point h (x-c))) : sh x ∈ J := by
    have he : Zone 0 s (x-c) := by
      unfold Zone
      rw [zero_sub,neg_sub]
      exact inner_zone R.hsize le_rfl hx
    exact he.cover
  have hs : (2*s:ℕ) ≤ (100:ℝ)*h := (sizes_le R.hsize R.room).2.1
  have hr : (100:ℝ)*h ≤ L+3 := by linarith only [R.room,R.hsize]
  have hl : 2*s ≤ L+3 := by exact_mod_cast hs.trans hr
  have he : (R.probes c).card ≤ (J ×ˢ J).card := by
    apply card_le_card_of_injOn (fun p : Slot L => (sh p.1,sh p.2))
    · intro p hp
      have hq := (mem_filter.mp hp).2
      exact mem_product.mpr ⟨hu hq.1,hu (hq.2.1.smaller (by norm_num))⟩
    intro p _ q _ hpq
    exact Prod.ext (sub_left_inj.mp (Prod.mk.inj hpq).1) (sub_left_inj.mp (Prod.mk.inj hpq).2)
  rw [card_product,show J.card = (2*s)^3 from cube_card hl,← pow_add] at he
  have h₁ : ((R.probes c).card:ℝ) ≤ ((2*s:ℕ):ℝ)^6 := by exact_mod_cast he
  rw [show h^12 = (h^2)^6 by ring]
  refine h₁.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hs.trans ?_) 6)
  nlinarith only [R.hsize]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def survey (c : ι → Site L) (I : Finset ι) :=
  Fintype.piFinset (fun k => if k ∈ I then R.probes (c k) else {(0 : Slot L)})

theorem survey_mem {c : ι → Site L} {I : Finset ι} {j : ι → Slot L}
    (hj : j ∈ R.survey c I) (k : ι) (hk : k ∈ I) :
    R.Probe (c k) (j k).1 (j k).2 := by
  have he := Fintype.mem_piFinset.mp hj k
  rw [ite_eq_left hk] at he
  exact (mem_filter.mp he).2

theorem survey_card (c : ι → Site L) (I : Finset ι) :
    ((R.survey c I).card:ℝ) ≤ Real.exp (12*Real.log h*I.card) := by
  have hp : 0 < h := by linarith only [R.hsize]
  have he (k : ι) : (if k ∈ I then R.probes (c k) else {(0 : Slot L)}).card =
      if k ∈ I then (R.probes (c k)).card else 1 := by split <;> simp
  rw [survey,Fintype.card_piFinset,mul_comm _ (I.card:ℝ),Real.exp_nat_mul]
  simp_rw [he]
  rw [prod_ite_mem,univ_inter,Nat.cast_prod,
    show Real.exp (12*Real.log h) = h^12 by simpa [Real.exp_log hp] using Real.exp_nat_mul (Real.log h) 12]
  exact (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun k _ => R.probes_card (c k))).trans_eq
    (prod_const _)

end Arc

end

section

variable {n : ℕ} {h g : ℝ}

theorem Arc.fail_safe {ι Ω : Type} [Fintype ι] [Fintype Ω]
    {I : Finset ι} {c : ι → Site L} {β d C : ℝ}
    (s : Scale L N g h) (R : Arc L n h g) (p : Ω → ℝ)
    (B : Ω → Family (Film L n) N)
    (hb : 2^18*h^2 ≤ β) (hr : R.r ≤ 181/10*h)
    (ht : R.t = d*h^2) (hs : Separated I c (safetySize h)) (hi : I.Nonempty)
    (hp : ∀ a, 0 ≤ p a) (hC : 0 ≤ C)
    (hy : ∀ i, Dominated p (fun a => observe (B a) i) g β C) :
    chance p (fun a => ∀ k ∈ I, ¬R.Safe d (c k) 0 (B a)) ≤
      C * Real.exp (-3800*I.card) := by
  let E := fun (j : ι → Slot L) a => ∀ k ∈ I, 119/100*d+28/1000 ≤
    ∑ l, R.against (j k).1 (j k).2 (B a l)
  apply le_trans (chance_union hp (R.survey c I) (F := E) ?_)
  · have he := sum_le_sum (s := R.survey c I) fun j hj =>
      R.probe_tail s p B hb hr ht hs hi hp hC hy j (R.survey_mem hj)
    rw [sum_const,nsmul_eq_mul] at he
    apply he.trans
    apply le_trans (mul_le_mul_of_nonneg_right (R.survey_card c I) (by positivity))
    rw [mul_left_comm,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right (log_scale s.size)
      (Nat.cast_nonneg (α := ℝ) I.card),Nat.cast_nonneg (α := ℝ) I.card]
  intro a ha
  have hj (k : ι) : ∃ w : Slot L, w ∈ (if k ∈ I then R.probes (c k) else {0}) ∧
      (k ∈ I → 119/100*d+28/1000 ≤ ∑ l, R.against w.1 w.2 (B a l)) := by
    split_ifs with hk
    · have he := ha k hk
      simp only [Arc.Safe,Nat.cast_zero,zero_mul,add_zero] at he
      push Not at he
      obtain ⟨x,y,hq,hl⟩ := he
      exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hq⟩,fun _ => hl.le⟩
    exact ⟨0,mem_singleton_self _,fun h => False.elim (hk h)⟩
  choose j hj' h using hj
  exact ⟨j,Fintype.mem_piFinset.mpr hj',h⟩

end

end BH

end

/-!
## Uniform exponential lower tails for the available reserve
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

def rare {ι Ω : Type} [Fintype Ω] (I : Finset ι) (p : Ω → ℝ)
    (E : ι → Ω → Prop) (C r : ℝ) :=
  ∀ J ⊆ I, J.Nonempty →
    chance p (fun a => ∀ k ∈ J, E k a) ≤ C * Real.exp (-r*J.card)

theorem rare.mono {ι Ω : Type} [Fintype Ω] {I : Finset ι} {p : Ω → ℝ}
    {E F : ι → Ω → Prop} {C r : ℝ} (h : rare I p E C r) (hp : ∀ a, 0 ≤ p a)
    (he : ∀ k a, F k a → E k a) : rare I p F C r := by
  intro J hj hn
  exact le_trans (chance_mono hp (fun a h k hk => he k a (h k hk))) (h J hj hn)

theorem rare.or {ι Ω : Type} [Fintype Ω] {I : Finset ι} {p : Ω → ℝ}
    {E F : ι → Ω → Prop} {C r s t : ℝ}
    (h : rare I p E C r) (h' : rare I p F C s)
    (hp : ∀ a, 0 ≤ p a) (hc : 0 ≤ C) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (he : (t+1)*(r+s) ≤ r*s) : rare I p (fun k a => E k a ∨ F k a) C t := by
  intro J hj hn
  let H := fun K : Finset ι => fun a => (∀ k ∈ K, E k a) ∧ (∀ k ∈ J \ K, F k a)
  have hb (K) (hk : K ∈ J.powerset) :
      chance p (H K) ≤ C * Real.exp (-(t+1)*J.card) := by
    have hu := mem_powerset.mp hk
    have hv : (0:ℝ) < J.card := Nat.cast_pos.mpr hn.card_pos
    have hh := mul_pos (show 0 < t+1 by positivity) hv
    by_cases hd : (t+1)*J.card ≤ r*K.card
    · have hn' : K.Nonempty := card_pos.mp (Nat.cast_pos.mp
        (pos_of_mul_pos_right (hh.trans_le hd) hr.le))
      apply le_trans (chance_mono hp (fun a ha => ha.1))
      apply le_trans (h K (hu.trans hj) hn')
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hd])) hc
    have he' : ((J \ K).card:ℝ) + K.card = J.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hu
    have hd' : (t+1)*J.card ≤ s*(J \ K).card := by
      apply le_of_mul_le_mul_left _ hr
      linarith only [mul_le_mul_of_nonneg_right he hv.le,
        mul_le_mul_of_nonneg_left (le_of_not_ge hd) hs.le,
        congrArg (fun x => r*s*x) he']
    have hn' : (J \ K).Nonempty := card_pos.mp (Nat.cast_pos.mp
      (pos_of_mul_pos_right (hh.trans_le hd') hs.le))
    apply le_trans (chance_mono hp (fun a ha => ha.2))
    apply le_trans (h' _ (sdiff_subset.trans hj) hn')
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hd'])) hc
  apply le_trans (chance_union hp J.powerset (F := H) ?_)
  · have hu := sum_le_sum hb
    rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at hu
    apply hu.trans
    apply le_trans (mul_le_mul_of_nonneg_right (exp_nat_lower _) (by positivity))
    rw [mul_left_comm,← Real.exp_add,show (J.card:ℝ) + -(t+1)*J.card = -t*J.card by ring]
  intro a ha
  refine ⟨J.filter (fun k => E k a),mem_powerset.mpr (filter_subset _ _),
    fun k hk => (mem_filter.mp hk).2,?_⟩
  intro k hk
  have hh := mem_sdiff.mp hk
  exact (ha _ hh.1).resolve_left fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem Separated.mono {c : ι → Site L} {I J : Finset ι} {r : ℕ}
    (hs : Separated I c r) (hj : J ⊆ I) : Separated J c r :=
  fun _ hi _ hk => hs (hj hi) (hj hk)

namespace Board

variable {D : Board L h ι} {F : Frame L n h g} {β : ℝ} {I : Finset ι}

def highArc (D : Board L h ι) (F : Frame L n h g) (b w : Bool) (k : ι)
    (A : Family (Ticket L n ι) N) :=
  let R := if w then F.inner else F.wing
  let d : ℝ := if w then 1/8 else 11/8
  ¬R.Safe d (D.addr k) 0 ((frameRead b w ∘ Prod.fst) ∘ A)

theorem Samples.high_rare (he : D.Samples F N β) (s : Scale L N g h)
    (hb : 2^18*h^2 ≤ β) (hs : Separated I D.addr (safetySize h)) (b w : Bool) :
    rare I (D.law F N β) (D.highArc F b w) (4*sectorZ L N g β) 3800 := by
  intro J hj hn
  have h₀ := D.law_read F he.1 b w
  let R := if w then F.inner else F.wing
  let d : ℝ := if w then 1/8 else 11/8
  have hr : R.r ≤ 181/10*h := by
    cases w
    · exact F.wing_radius
    exact F.inner_radius
  have ht : R.t = d*h^2 := by cases w <;> rfl
  exact R.fail_safe s _ (fun A => ((frameRead b w ∘ Prod.fst) ∘ A))
    hb hr ht (hs.mono hj) hn (D.law_nn F hb)
    (mul_nonneg (by norm_num) (sector_pos _ _ _ _).le) h₀

theorem Samples.noisy (he : D.Samples F N β) (s : Scale L N g h)
    (hb : 2^18*h^2 ≤ β) (hs : Separated I D.addr (safetySize h)) :
    rare I (D.law F N β) (fun k A => ¬F.Quiet (D.addr k) 0 A)
      (4*sectorZ L N g β) 948 := by
  have hp := D.law_nn F (N := N) hb
  have hc := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sector_pos L N g β).le
  have hu (b : Bool) := (he.high_rare s hb hs b false).or (he.high_rare s hb hs b true)
    hp hc (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 1899) (by norm_num)
  apply ((hu false).or (hu true) hp hc (by norm_num) (by norm_num)
    (by norm_num : (0:ℝ) < 948) (by norm_num)).mono hp
  intro k A ha
  simp only [Frame.Quiet] at ha
  simp only [highArc,ite_true]
  tauto

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable {D : Board L h ι} {F : Frame L n h g} {β : ℝ} {I : Finset ι}

theorem Samples.thin_rare (he : D.Samples F N β) (s : Scale L N g h)
    (hs : Separated I D.addr (safetySize h)) :
    rare I (D.law F N β) (D.Thin F) (4*sectorZ L N g β) 22000 := by
  intro J hj hn
  apply (he.2.2 J (hs.mono hj)).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (sector_pos _ _ _ _).le)
  apply Real.exp_le_exp.mpr
  have h₀ : 1 ≤ (J.card:ℝ) := by exact_mod_cast hn.card_pos
  linarith only [h₀,mul_le_mul_of_nonneg_right s.bulk_floor (Nat.cast_nonneg (α := ℝ) J.card)]

theorem Samples.screen_rare (he : D.Samples F N β) (s : Scale L N g h)
    (hb : 2^18*h^2 ≤ β) (hs : Separated I D.addr (safetySize h))
    {R : Grading L ι} (hr : R.Retains D N) :
    rare I (D.law F N β) (fun k A => D.deficiency F R k 0 A) (4*sectorZ L N g β) 440 := by
  intro J hj _
  have hm : ∀ x y, 0 ≤ closure (cutaway L N g h β) x y :=
    fun _ _ => (closure_pos g (slabGap_pos F.size hb) _ _).le
  apply le_trans (D.deficit_tail F s hm hr (hs.mono hj))
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith only [he.2.1,sector_pos L N g β]

def scarce (D : Board L h ι) (F : Frame L n h g) (R : Grading L ι) (k : ι)
    (A : Family (Ticket L n ι) N) :=
  ((D.pool F R k).rank A:ℝ) ≤ floorRate (healingCount L N h)

theorem Samples.pool_shortage (he : D.Samples F N β) (s : Scale L N g h)
    (hb : 2^18*h^2 ≤ β) (hs : Separated I D.addr (safetySize h))
    {R : Grading L ι} (hr : R.Retains D N) :
    rare I (D.law F N β) (D.scarce F R) (4*sectorZ L N g β) 294 := by
  have hp := D.law_nn F (N := N) hb
  have hc := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sector_pos L N g β).le
  have hu := (he.noisy s hb hs).or (he.thin_rare s hs)
    hp hc (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 907) (by norm_num)
  apply (hu.or (he.screen_rare s hb hs hr) hp hc (by norm_num) (by norm_num)
    (by norm_num : (0:ℝ) < 294) (by norm_num)).mono hp
  intro k A ha
  by_cases hq : F.Quiet (D.addr k) 0 A
  · by_cases ht : D.Thin F k A
    · exact Or.inl (Or.inr ht)
    right
    simpa only [deficiency,scarce,Nat.cast_zero,add_zero,sub_zero] using
      And.intro ha (And.intro (le_of_not_ge ht) hq)
  exact Or.inl (Or.inl hq)

theorem Samples.presence (he : D.Samples F N β) (s : Scale L N g h)
    (hb : 2^18*h^2 ≤ β) (hs : Separated I D.addr (safetySize h)) (hi : I.Nonempty) :
    chance (D.law F N β) (fun A => ∀ k ∈ I, D.scarce F (flat L ι) k A) ≤
      4*sectorZ L N g β * Real.exp (-294*I.card) :=
  he.pool_shortage s hb hs (flat_retains _ N s.pos) I (Subset.refl _) hi

end Board

end

end BH

end

/-!
## The time-marginal density after averaging a proposal and a uniform endpoint
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L : ℕ}

section

variable {n : ℕ} {h g : ℝ}

theorem arch_shift {v w : ℝ} (x y z b : Site L) :
    arch v w (x+b) (y+b) (z+b) = arch v w x y z := by
  rw [arch,arch,walk_shift,walk_shift,walk_shift]

theorem arch_drift {v w : ℝ} (ht : 0 < v+w) (z a : Site L) :
    ∑ y, arch v w (a+y) y z = 1 := by
  have he (y : Site L) : arch v w (a+y) y z = arch v w a 0 (z-y) := by
    simpa only [zero_add,sub_add_cancel] using arch_shift (v := v) (w := w) a 0 (z-y) y
  simp_rw [he]
  exact (Equiv.sum_comp (Equiv.subLeft z) (arch v w a 0)).trans (arch_sum ht _ _)

theorem arch_moving {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 < v+w)
    (hh : 5000 ≤ h) (m : Vec3) (z : Site L) (A : Finset (Site L)) :
    ∑ y ∈ A, ∑ u, movingBell h m (u-y) * arch v w u y z ≤ 34/10 := by
  have hp : 0 < h := by linarith only [hh]
  have he (y : Site L) :
      ∑ u, movingBell h m (u-y) * arch v w u y z =
      ∑ a, movingBell h m a * arch v w (a+y) y z := by
    rw [← Equiv.sum_comp (Equiv.addRight y) (fun u =>
      movingBell h m (u-y) * arch v w u y z)]
    simp
  simp_rw [he]
  rw [sum_comm]
  apply le_trans _ (moving_mass L hh m)
  refine sum_le_sum fun a _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_of_le_one_right (moving_nn hp m _)
  rw [← arch_drift ht z a]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => arch_pos hv hw _ _ _

theorem Arc.fly_arch (R : Arc L n h g) {x y : Site L} (hf : R.Fit x y)
    (i : MomentPair n) (z : Site L) :
    exposure (R.fly x y) i z ≤
      1000/999 * arch (instant i * R.δ) ((n-instant i:ℕ)*R.δ) x y z := by
  have h₂ := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left
    (R.fly_le hf a) (show 0 ≤ sameSite (readAt L i a) z by unfold sameSite;split <;> simp)
  simp only [mul_left_comm _ (1000/999:ℝ),← Finset.mul_sum] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left (exposure_arch _ _ _ _ _ _ _) (by norm_num))

end

section

variable {n : ℕ} {h g : ℝ}

namespace Plot

variable (T : Plot L h) (F : Frame L n h g)

def Round := ∀ y ∈ T.area, sizeSq (point h (y-T.center)) ≤ 96/1000

def ray (u : Site L) (i : MomentPair n) (z : Site L) :=
  (∑ y ∈ T.area, exposure (F.inner.fly u y) i z) / T.area.card

theorem ray_nn (u : Site L) (i : MomentPair n) (z : Site L) :
    0 ≤ T.ray F u i z :=
  div_nonneg (sum_nonneg fun _ _ => exposure_nn (F.inner.fly_nn _ _) _ _) (Nat.cast_nonneg _)

theorem area_pos (hp : 0 < h) : 0 < (T.area.card:ℝ) :=
  lt_of_lt_of_le (by positivity) (T.size)

theorem ray_sum {u : Site L} (hu : PinIn h (u-T.center)) (i : MomentPair n) :
    ∑ z, T.ray F u i z = 1 := by
  simp only [ray,← sum_div]
  rw [sum_comm]
  simp_rw [exposure_sum]
  rw [sum_congr rfl (g := fun _ => 1) (fun y hy =>
    F.inner.fly_total (F.inner_fit hu (T.inside _ hy)).1)]
  rw [sum_const,nsmul_eq_mul,mul_one,div_self (T.area_pos F.pos).ne']

theorem ray_peak {u : Site L} (hu : PinIn h (u-T.center)) (i : MomentPair n) (z : Site L) :
    T.ray F u i z ≤ 1000/999 * peakCap (markTime F.inner.δ i) := by
  rw [ray,div_le_iff₀ (T.area_pos F.pos)]
  apply le_trans (sum_le_sum (s := T.area) (fun y hy =>
    F.inner.fly_peak (F.inner_fit hu (T.inside _ hy)) i z))
  exact le_of_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

theorem weight_flip (x z u v : Site L) : T.weight x z u v = T.weight z x v u := by
  unfold weight;rw [shot_swap]

def supply (x z : Site L) := ∑ u, ∑ v, T.weight x z u v

theorem supply_flip (x z : Site L) : T.supply x z = T.supply z x := by
  unfold supply;rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => T.weight_flip _ _ _ _

theorem supply_nn (hp : 0 < h) (x z : Site L) : 0 ≤ T.supply x z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => T.weight_nn hp _ _ _ _

theorem single_weight (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (hr : T.Round)
    {x z y : Site L} (ha : T.anchorsOk x z) (hy : y ∈ T.area) (v : Site L) :
    ∑ u, T.weight x z u v ≤ T.supply x z * movingBell h
      (offsetV (point h (x-T.center)) (point h (z-T.center))) (v-y) := by
  unfold supply
  rw [T.total_weight,mul_assoc]
  simp only [weight,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ T.rate_nn
  have he := shot_travel hh hl ha.1 ha.2 (v-T.center) (y-T.center)
    (T.inside _ hy) (hr y hy)
  rw [sub_sub_sub_cancel_right] at he
  apply le_trans _ he
  exact le_of_eq (Equiv.sum_comp (Equiv.subRight T.center)
    (fun u => shot h (x-T.center) (z-T.center) u (v-T.center)))

end Plot

end

section

variable {n : ℕ} {h g : ℝ}

namespace Plot

variable (T : Plot L h) (F : Frame L n h g)

theorem travel_point (hr : T.Round) {x z : Site L} (ha : T.anchorsOk x z) (i : MomentPair n)
    (w v y : Site L) (hy : y ∈ T.area) :
    (∑ u, T.weight x z u v) * exposure (F.inner.fly v y) i w ≤
      (T.supply x z * (1000/999)) * (movingBell h
        (offsetV (point h (x-T.center)) (point h (z-T.center))) (v-y) *
        arch (instant i*F.inner.δ) ((n-instant i:ℕ)*F.inner.δ) v y w) := by
  have hp := T.supply_nn F.pos x z
  have hδ := F.inner.step_pos
  by_cases hv : PinIn h (v-T.center)
  · apply le_trans (mul_le_mul (T.single_weight F.size F.room hr ha hy v)
      (F.inner.fly_arch (F.inner_fit hv (T.inside _ hy)) i w)
      (exposure_nn (F.inner.fly_nn _ _) i w)
      (mul_nonneg hp (moving_nn F.pos _ _)))
    exact le_of_eq (by ring)
  have he (u : Site L) : T.weight x z u v = 0 :=
    le_antisymm (le_of_not_gt (fun h => hv (T.weight_pins h).2)) (T.weight_nn F.pos x z u v)
  simp only [he,sum_const_zero,zero_mul]
  exact mul_nonneg (mul_nonneg hp (by norm_num))
    (mul_nonneg (moving_nn F.pos _ _) (arch_pos (by positivity) (by positivity) _ _ _))

theorem travel_ray (hr : T.Round) {x z : Site L} (ha : T.anchorsOk x z)
    (i : MomentPair n) (w : Site L) :
    (∑ u, ∑ v, T.weight x z u v * T.ray F v i w) ≤
      T.supply x z * (230/h^3) := by
  have hp := T.supply_nn F.pos x z
  have hh := F.pos
  have ht := F.inner.step_pos
  rw [sum_comm]
  simp only [ray,← sum_mul,← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (T.area_pos hh)]
  simp only [mul_sum]
  rw [sum_comm]
  have he := sum_le_sum (s := T.area) fun y hy =>
    sum_le_sum (s := univ) fun v _ => T.travel_point F hr ha i w v y hy
  simp only [← Finset.mul_sum (a := T.supply x z * (1000/999))] at he
  apply he.trans
  have hm : 0 < instant i * F.inner.δ + (n-instant i:ℕ)*F.inner.δ := by
    rw [markTime_eq,F.inner.total]
    exact F.inner.pos
  apply le_trans (mul_le_mul_of_nonneg_left
    (arch_moving (by positivity) (by positivity) hm F.size _ w T.area) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left T.size (by positivity))
  field_simp
  linarith only [hp]

end Plot

end

end BH

end

/-!
## Averaged contacts of inner bridges with independent uniform endpoints
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L : ℕ}

section

variable {n : ℕ} {h g : ℝ}

def broadCap (h v : ℝ) := min (230/h^3) (1000/999*peakCap v)

theorem broadCap_pos (hh : 0 < h) (v : ℝ) : 0 < broadCap h v :=
  lt_min (by positivity) (mul_pos (by norm_num) (peakCap_pos _))

theorem scaled_peak (hh : 5000 ≤ h) (v : ℝ) :
    broadCap h v ≤ (1000/999)/(h/(61/10))^3 * peakCap (v/(h/(61/10))^2) := by
  have hp : 0 < h := by linarith only [hh]
  let s := h/(61/10)
  have hs : 0 < s := by unfold s;positivity
  change _ ≤ (1000/999)/s^3 * peakCap (v/s^2)
  rcases le_total (v/s^2) (2/5) with he|he
  · refine le_trans (min_le_left _ _) ?_
    rw [peakCap,max_eq_left he]
    have hm : Real.sqrt (2/5) ≤ 6325/10000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    dsimp [s]
    field_simp
    linarith only [hm]
  have hv' : 2/5 ≤ v := by
    have h₀ := (le_div_iff₀ (by positivity : 0 < s^2)).mp he
    have h₁ : 1 ≤ s := by unfold s;linarith only [hh]
    linarith only [pow_le_pow_left₀ (by norm_num) h₁ 2,h₀]
  have hv : 0 < v := by linarith only [hv']
  refine le_trans (min_le_right _ _) ?_
  rw [peakCap,peakCap,max_eq_right he,max_eq_right hv',
    Real.sqrt_div hv.le,Real.sqrt_sq hs.le]
  exact le_of_eq (by field_simp)

theorem broad_grid {δ : ℝ} (hh : 5000 ≤ h) (hd : 0 ≤ δ) (hd' : δ ≤ 1/40) (n : ℕ) :
    ∑ i : MomentPair n, δ/2 * broadCap h (markTime δ i) ≤ 17/h := by
  have hp : 0 < h := by linarith only [hh]
  let s := h/(61/10)
  have hs : 0 < s := by unfold s;positivity
  have he := sum_le_sum (s := (univ : Finset (MomentPair n))) fun i _ =>
    mul_le_mul_of_nonneg_left (scaled_peak hh (markTime δ i)) (by positivity : (0:ℝ) ≤ δ/2)
  apply he.trans
  have ht : δ/s^2 ≤ 1/40 := by
    rw [div_le_iff₀ (by positivity)]
    have hu : 1 ≤ s := by unfold s;linarith only [hh]
    linarith only [pow_le_pow_left₀ (by norm_num) hu 2,hd']
  have h₁ := double_clock (show 0 ≤ δ/s^2 by positivity) n peakCap
    (fun v _ => (peakCap_pos v).le) (peakCap_anti.antitoneOn _)
  have h₂ := peak_grid (by positivity) ht n
  have hu := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  refine le_trans (b := ((1000/999)/s)*(2*(134/100))) ?_ ?_
  · apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => le_of_eq ?_
    have hm : markTime (δ/s^2) i = markTime δ i/s^2 := by
      simp only [markTime,← mul_div_assoc,min_div_div_right (by positivity : 0 ≤ s^2)]
    rw [hm]
    change δ/2 * (1000/999/s^3 * peakCap (markTime δ i/s^2)) = _
    ring
  dsimp [s]
  field_simp
  norm_num

end

section

variable {n : ℕ} {h g : ℝ}

namespace Plot

variable (T : Plot L h) (F : Frame L n h g)

theorem avg_peak (hr : T.Round) {x z : Site L} (ha : T.anchorsOk x z)
    (i : MomentPair n) (w : Site L) :
    (∑ u, ∑ v, T.weight x z u v * T.ray F v i w) ≤
      T.supply x z * broadCap h (markTime F.inner.δ i) := by
  unfold broadCap
  rw [mul_min_of_nonneg _ _ (T.supply_nn F.pos _ _)]
  refine le_min (T.travel_ray F hr ha i w) ?_
  simp only [supply,Finset.sum_mul]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  rcases (T.weight_nn F.pos x z u v).eq_or_lt with hw|hw
  · rw [← hw,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (T.ray_peak F (T.weight_pins hw).2 _ _) hw.le

def overlap (u v : Site L) :=
  g * ∑ i, F.inner.δ/2 * (∑ w, T.ray F u i w * T.ray F v i w)

theorem overlap_nn (u v : Site L) : 0 ≤ T.overlap F u v :=
  mul_nonneg F.coupl (sum_nonneg fun _ _ =>
    mul_nonneg (half_pos F.inner.step_pos).le (sum_nonneg fun _ _ =>
      mul_nonneg (T.ray_nn _ _ _ _) (T.ray_nn _ _ _ _)))

theorem overlap_symm (u v : Site L) : T.overlap F u v = T.overlap F v u := by
  simp only [overlap,mul_comm (T.ray F u _ _) (T.ray F v _ _)]

theorem overlap_max {u v : Site L} (hu : PinIn h (u-T.center)) (hv : PinIn h (v-T.center)) :
    T.overlap F u v ≤ 27/10*g := by
  unfold overlap
  have h₀ := double_clock F.inner.step_pos.le n peakCap
    (fun v _ => (peakCap_pos v).le) (peakCap_anti.antitoneOn _)
  have h₁ := peak_grid F.inner.step_pos.le F.small_step n
  rw [mul_comm _ g]
  apply mul_le_mul_of_nonneg_left _ F.coupl
  apply le_trans _ (b := 1000/999 * (∑ i : MomentPair n, F.inner.δ/2 *
    peakCap (markTime F.inner.δ i)))
  · linarith only [h₀,h₁]
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (1000/999:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (half_pos F.inner.step_pos).le
  apply (sum_le_sum (s := univ) fun w _ =>
    mul_le_mul_of_nonneg_right (T.ray_peak F hu i w) (T.ray_nn F v i w)).trans
  rw [← Finset.mul_sum,T.ray_sum F hv,mul_one]

end Plot

end

section

theorem sum_cycle₃ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
  rw [sum_comm (f := fun k i => ∑ j, f i j k)]
  exact sum_congr rfl fun i _ => sum_comm

variable {n : ℕ} {h g : ℝ}

namespace Plot

variable (T : Plot L h) (F : Frame L n h g)

theorem overlap_moment (hr : T.Round) {x z v' : Site L} (ha : T.anchorsOk x z)
    (hv : PinIn h (v'-T.center)) (i : MomentPair n) :
    (∑ u, ∑ v, T.weight x z u v * (∑ w, T.ray F v i w * T.ray F v' i w)) ≤
      T.supply x z * broadCap h (markTime F.inner.δ i) := by
  have he := sum_le_sum (s := univ) fun w _ =>
    mul_le_mul_of_nonneg_right (T.avg_peak F hr ha i w) (T.ray_nn F v' i w)
  rw [← Finset.mul_sum,T.ray_sum F hv,mul_one] at he
  simp only [Finset.sum_mul,mul_assoc] at he
  simp only [Finset.mul_sum]
  apply le_trans _ he
  rw [sum_cycle₃]

theorem overlap_average (hr : T.Round) {x z v' : Site L} (ha : T.anchorsOk x z)
    (hv : PinIn h (v'-T.center)) :
    (∑ u, ∑ v, T.weight x z u v * T.overlap F v v') ≤
      T.supply x z * (17*g/h) := by
  have he := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (T.overlap_moment F hr ha hv i)
      (half_pos F.inner.step_pos).le
  have hu := mul_le_mul_of_nonneg_left he F.coupl
  apply le_trans _ (hu.trans ?_)
  · simp only [overlap,Finset.mul_sum]
    rw [sum_cycle₃]
    refine le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_)
    ring
  simp only [mul_left_comm (F.inner.δ/2) (T.supply x z),← Finset.mul_sum (a := T.supply x z)]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (broad_grid F.size F.inner.step_pos.le F.small_step n) (T.supply_nn F.pos _ _)) F.coupl)
  exact le_of_eq (by ring)

end Plot

end

end BH

end

/-!
## Many labels with controlled mutual exposure on every retained target
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

namespace Plot

variable (T : Plot L h) (F : Frame L n h g)

def likeness (p q : Slot L) := T.overlap F p.1 q.1 + T.overlap F p.2 q.2

theorem like_nn (p q : Slot L) : 0 ≤ T.likeness F p q :=
  add_nonneg (T.overlap_nn _ _ _) (T.overlap_nn _ _ _)

theorem like_symm (p q : Slot L) : T.likeness F p q = T.likeness F q p :=
  congrArg₂ (·+·) (T.overlap_symm F _ _) (T.overlap_symm F _ _)

theorem like_max {p q : Slot L} (hp : T.eligible p.1 p.2) (hq : T.eligible q.1 q.2) :
    T.likeness F p q ≤ 54/10*g := by
  unfold likeness
  linarith only [T.overlap_max F hp.1 hq.1,T.overlap_max F hp.2 hq.2]

theorem like_average (hr : T.Round) {x z : Site L} (ha : T.anchorsOk x z) (p : Slot L)
    (hp : T.eligible p.1 p.2) :
    (∑ u, ∑ v, T.weight x z u v * T.likeness F (u,v) p) ≤ T.supply x z * (34*g/h) := by
  have hu := T.overlap_average F hr (show T.anchorsOk z x from ⟨ha.2,ha.1⟩) hp.1
  rw [sum_comm,T.supply_flip] at hu
  simp_rw [T.weight_flip z x] at hu
  have hv := T.overlap_average F hr ha hp.2
  simp only [likeness,mul_add,sum_add_distrib]
  apply (add_le_add hu hv).trans
  exact le_of_eq (by ring)

theorem like_many (hr : T.Round) {x z : Site L} (ha : T.anchorsOk x z)
    (p : Family (Slot L) N) (I : Finset (Fin N))
    (hp : ∀ j ∈ I, T.eligible (p j).1 (p j).2) :
    (∑ u, ∑ v, T.weight x z u v * (∑ j ∈ I, T.likeness F (u,v) (p j))) ≤
      I.card * (T.supply x z * (34*g/h)) := by
  have hu := sum_le_sum (s := I) fun j hj => T.like_average F hr ha (p j) (hp j hj)
  rw [sum_const,nsmul_eq_mul] at hu
  apply le_trans _ hu
  simp only [mul_sum]
  rw [sum_comm (s := I)]
  exact le_of_eq (sum_congr rfl fun u _ => sum_comm)

end Plot

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def balanced : Grading L ι where
  fee k := (D.target k).likeness F
  nn k := (D.target k).like_nn F
  cap _ := 283/10^8

theorem surcharge_estimate (s : Scale L N g h)
    {I : Finset (Fin N)} (hi : (I.card:ℝ) ≤ floorRate (healingCount L N h)+1000) :
    (I.card:ℝ) * (34*g/h) ≤ 27/10^8 := by
  let B := healingCount L N h
  have hp : 0 < B := lt_of_lt_of_le (by norm_num) s.bulk_floor
  have he : g/h = 1/B := by
    rw [div_eq_div_iff s.pos.ne' hp.ne',mul_comm]
    simpa [B,healingCount] using s.higher
  rw [show 34*g/h = 34*(g/h) by ring,he,← mul_div_assoc,mul_one,← mul_div_assoc,
    div_le_iff₀ hp]
  change (I.card:ℝ) ≤ B/(190*10^6)+1000 at hi
  have hu : 38*10^10 ≤ B := s.bulk_floor
  linarith only [hu,hi]

theorem surcharge_low (s : Scale L N g h) (k : ι) {x z : Site L}
    (p : Family (Slot L) N) (I : Finset (Fin N)) (u v : Site L) :
    (D.target k).weight x z u v ≤
      (if (D.balanced F).surcharge k p I u v ≤ (D.balanced F).cap k then
        (D.target k).weight x z u v else 0) +
      735000 * ((D.target k).weight x z u v *
        ∑ j ∈ I, (D.target k).likeness F (u,v) (p j)) := by
  have hw := (D.target k).weight_nn F.pos x z u v
  have hn := mul_nonneg hw (sum_nonneg (s := I) (fun j _ =>
    (D.target k).like_nn F (u,v) (p j)))
  split
  · exact le_add_of_nonneg_right (by positivity)
  next ha =>
    rcases hw.eq_or_lt with he|he
    · simp [← he]
    have hp : (D.target k).eligible (u,v).1 (u,v).2 := (D.target k).weight_pins he
    have h₀ := (D.target k).like_max F hp hp
    simp only [Grading.surcharge,balanced,(D.target k).like_symm F _ (u,v),
      sum_add_distrib] at ha
    have hs : 1 ≤ 735000 * (∑ j ∈ I, (D.target k).likeness F (u,v) (p j)) := by
      linarith only [ha,h₀,s.small]
    rw [zero_add,mul_left_comm]
    exact le_mul_of_one_le_right hw hs

end Board

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def Round := ∀ k, (D.target k).Round

theorem retained (s : Scale L N g h) (hr : D.Round) : (D.balanced F).Retains D N := by
  intro k x z ha p I hi hp
  have he := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ)
    fun v _ => D.surcharge_low F s k (x := x) (z := z) p I u v
  simp only [sum_add_distrib,← Finset.mul_sum (a := (735000:ℝ))] at he
  have h₀ := (D.target k).like_many F (hr k) ha p I hp
  have hw := (D.target k).supply_nn F.pos x z
  have hu := mul_le_mul_of_nonneg_left (surcharge_estimate s hi) hw
  unfold Plot.supply at hw hu h₀
  linarith only [he,hu,h₀,hw]

theorem Samples.balanced_shortage {β : ℝ} {I : Finset ι} (he : D.Samples F N β)
    (s : Scale L N g h) (hb : 2^18*h^2 ≤ β) (hr : D.Round)
    (hs : Separated I D.addr (safetySize h)) (hi : I.Nonempty) :
    chance (D.law F N β) (fun A => ∀ k ∈ I, D.scarce F (D.balanced F) k A) ≤
      4*sectorZ L N g β * Real.exp (-294*I.card) :=
  he.pool_shortage s hb hs (D.retained F s hr) I (Subset.refl _) hi

theorem balance_bound {k : ι} {A : Family (Ticket L n ι) N}
    {I : Finset (Fin N)} (hv : (D.pool F (D.balanced F) k).Valid A I) :
    (∑ i ∈ I, ∑ j ∈ I, (D.target k).likeness F (F.pins (A i)) (F.pins (A j))) ≤
      283/10^8 * I.card := hv.2 _ (Subset.refl _)

theorem size_of_supply (s : Scale L N g h) {k : ι} {A : Family (Ticket L n ι) N}
    (hs : ¬D.scarce F (D.balanced F) k A) :
    2000 ≤ ((D.pool F (D.balanced F) k).pick A).card := by
  have he := lt_of_not_ge hs
  have hv : 2000 ≤ floorRate (healingCount L N h) := by
    unfold floorRate
    linarith only [s.bulk_floor]
  exact_mod_cast hv.trans he.le

end Board

end

end BH

end

/-!
## Comparison between two pools by the quadratic mean
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}



namespace Plot

variable (T U : Plot L h) (F : Frame L n h g)

def collision (u v : Site L) :=
  g * ∑ i, F.inner.δ/2 * (∑ w, T.ray F u i w * U.ray F v i w)

theorem collision_pair (p q : Family (Site L) N)
    (I J : Finset (Fin N)) :
    2 * (∑ i ∈ I, ∑ j ∈ J, T.collision U F (p i) (q j)) ≤
      (∑ i ∈ I, ∑ j ∈ I, T.overlap F (p i) (p j)) +
      (∑ i ∈ J, ∑ j ∈ J, U.overlap F (q i) (q j)) := by
  have he (p q : Fin N → Site L) (T U : Plot L h) (I J : Finset (Fin N)) :
      (∑ i ∈ I, ∑ j ∈ J, T.collision U F (p i) (q j)) =
        g * ∑ t, F.inner.δ/2 *
          (∑ z, (∑ i ∈ I, T.ray F (p i) t z) * (∑ j ∈ J, U.ray F (q j) t z)) := by
    simp only [collision,← Finset.mul_sum (a := g)]
    congr 1
    rw [sum_comm (s := I)]
    simp_rw [sum_comm (s := I) (t := (univ : Finset (MomentPair n)))]
    rw [sum_comm (s := J)]
    apply sum_congr rfl
    intro t _
    rw [sum_comm (s := J)]
    simp only [← Finset.mul_sum (a := F.inner.δ/2)]
    congr 1
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [sum_comm (s := (univ : Finset (Site L)))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
  rw [he]
  change _ ≤ (∑ i ∈ I, ∑ j ∈ I, T.collision T F (p i) (p j)) +
    (∑ i ∈ J, ∑ j ∈ J, U.collision U F (q i) (q j))
  rw [he,he,← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ F.coupl
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (half_pos F.inner.step_pos).le
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun z _ => by
    linarith only [sq_nonneg ((∑ i ∈ I, T.ray F (p i) t z) - (∑ j ∈ J, U.ray F (q j) t z))]

end Plot

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

def Plot.cross (T U : Plot L h) (F : Frame L n h g) (p q : Slot L) :=
  T.collision U F p.1 q.1 + T.collision U F p.2 q.2

theorem Board.cross_pool (D : Board L h ι) (F : Frame L n h g)
    {k l : ι} {A : Family (Ticket L n ι) N} {I J : Finset (Fin N)}
    (hi : (D.pool F (D.balanced F) k).Valid A I)
    (hj : (D.pool F (D.balanced F) l).Valid A J)
    (hI : 2000 ≤ I.card) (hJ : 2000 ≤ J.card) :
    (∑ i ∈ I, ∑ j ∈ J, (D.target k).cross (D.target l) F (F.pins (A i)) (F.pins (A j))) ≤
      142/10^11 * I.card * J.card := by
  have h₀ := D.balance_bound F hi
  have h₁ := D.balance_bound F hj
  simp only [Plot.likeness,Plot.cross,sum_add_distrib] at h₀ h₁ ⊢
  let p := fun i => (F.pins (A i)).1
  let q := fun i => (F.pins (A i)).2
  have h₂ := (D.target k).collision_pair (D.target l) F p p I J
  have h₃ := (D.target k).collision_pair (D.target l) F q q I J
  dsimp only [p,q] at h₂ h₃
  have hi' : (2000:ℝ) ≤ I.card := by exact_mod_cast hI
  have hj' : (2000:ℝ) ≤ J.card := by exact_mod_cast hJ
  linarith only [h₀,h₁,h₂,h₃,hi',hj',
    mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α := ℝ) J.card),
    mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg (α := ℝ) I.card)]

end

end BH

end
