module

public import BH.Routes

/-!
# Path costs, displacement identities and condensation
-/

@[expose] public section
noncomputable section

/-!
## Average excess of a translated pair of paths over the ordinary collision cost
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

abbrev total (_C : City L N n m b h g β) := (N:ℝ)*sectorZ L N g β

abbrev normCount := C.P.district.nominal N

abbrev weightAt (x : Cell m) := C.P.district.demand N x

abbrev floorCost (_C : City L N n m b h g β) := floorRate (healingCount L N h)

abbrev chanceTag (_C : City L N n m b h g β) := portion L h

theorem total_pos : 0 < C.total :=
  mul_pos (Nat.cast_pos.mpr C.cert.scale.number) (sector_pos _ _ _ _)

theorem norm_pos : 0 < C.normCount := C.P.district.nominal_nn C.cert.scale

theorem wt_range (x : Cell m) :
    C.normCount ≤ C.weightAt x ∧ C.weightAt x ≤ 10025/10000*C.normCount :=
  C.P.district.demand_range C.cert.scale _

theorem wt_pos (x : Cell m) : 0 < C.weightAt x := C.norm_pos.trans_le (C.wt_range x).1

theorem wt_sum : ∑ x : Cell m, C.weightAt x = N := C.P.district.demand_sum _

theorem floor_pos : 0 < C.floorCost := by
  have ha : C.normCount ≤ 2968750*C.floorCost := C.P.district.room C.cert.scale
  linarith only [C.norm_pos,ha]

theorem tag_range : 397/10000 ≤ C.chanceTag ∧ C.chanceTag ≤ 45/1000 :=
  C.P.principal.port C.F

theorem tag_pos : 0 < C.chanceTag := lt_of_lt_of_le (by norm_num) C.tag_range.1

abbrev Bill (C : City L N n m b h g β) := Cell m → C.Book → ℝ

def fund (f : C.Bill) :=
  ∑ x : Cell m, ∑ a : C.Book, f x a * C.D.archive C.F β a

theorem fund_eq (f : C.Bill) :
    C.fund f = ∑ a : C.Book, (∑ x : Cell m, f x a)*C.D.archive C.F β a := by
  simp only [fund,sum_mul]
  rw [sum_comm]

theorem fund_mono {f k : C.Bill} (h : ∀ x a, f x a ≤ k x a) :
    C.fund f ≤ C.fund k := sum_le_sum fun x _ => sum_le_sum fun a _ =>
  mul_le_mul_of_nonneg_right (h x a) (C.cert.nonneg a)

theorem fund_nonneg {f : C.Bill} (h : ∀ x a, 0 ≤ f x a) :
    0 ≤ C.fund f := sum_nonneg fun x _ => sum_nonneg fun a _ =>
  mul_nonneg (h x a) (C.cert.nonneg a)

theorem fund_add (f k : C.Bill) :
    C.fund (fun x a => f x a + k x a) = C.fund f + C.fund k := by
  simp only [fund,add_mul,sum_add_distrib]

theorem fund_scale (r : ℝ) (f : C.Bill) :
    C.fund (fun x a => r*f x a) = r*C.fund f := by
  simp only [fund,mul_assoc,← mul_sum]

theorem fund_avg (f : C.Bill) :
    C.fund f = ∑ x : Cell m, C.cert.reports.avg (f x)*C.D.reportZ C.F N β := by
  simp only [fund,C.cert.avg,div_mul_cancel₀ _ C.cert.pos.ne']

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

theorem fund_sum {ι : Type} (I : Finset ι) (F : ι → C.Bill) :
    C.fund (fun x a => ∑ j ∈ I, F j x a) = ∑ j ∈ I, C.fund (F j) := by
  simp only [fund,sum_mul]
  rw [sum_comm (s := I)]
  exact sum_congr rfl fun x _ => sum_comm

theorem fund_uniform {ι : Type} [Fintype ι] (F : ι → C.Bill) :
    C.fund (fun x a => uniform (fun j => F j x a)) = uniform (fun j => C.fund (F j)) := by
  simp only [uniform_def,div_eq_inv_mul,C.fund_scale,C.fund_sum]

theorem fund_bound {c : ℝ} (hc : 0 ≤ c) {f : C.Bill}
    (h : ∀ x, C.cert.reports.avg (f x) ≤ c*C.normCount) :
    C.fund f ≤ (1+1/10^8)*c*C.total := by
  rw [C.fund_avg]
  apply (sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_right (h x) C.cert.pos.le).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  have he : (Fintype.card (Cell m):ℝ)*C.normCount ≤ N := by
    have ha := sum_le_sum (s := univ) fun x _ => (C.wt_range x).1
    rwa [sum_const,card_univ,nsmul_eq_mul,C.wt_sum] at ha
  have hu := mul_le_mul he C.cert.ub C.cert.pos.le (Nat.cast_nonneg _)
  unfold total
  linarith only [mul_le_mul_of_nonneg_left hu hc]

theorem shifted_bound {k : Post m} (hk : ∃ y j, k = linkAt y j) (o : Cell m) :
    C.fund (fun x a => C.normCount*C.chance a (move (x-o) k)) ≤ 35/10^6*C.total := by
  obtain ⟨y,j,rfl⟩ := hk
  have hw : C.P.district.extent (fun v => linkAt v j) C.D :=
    fun z => (C.P.sockets _ j).1.1 (C.P.principal.filled z)
  have hh := C.range_ok.risk_budget hw (linkAt_inj _) (fun v => C.P.large v j)
  rw [C.fund_eq]
  unfold total
  rw [← mul_assoc]
  apply le_trans _ hh
  apply sum_le_sum
  intro a _
  let e := (Equiv.subRight o).trans (Equiv.addLeft y)
  have he := e.sum_comp (fun v => C.normCount*C.chance a (linkAt v j))
  exact le_of_eq (congrArg (· * C.D.archive C.F β a) he)

end City

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

open Tour

def toll (full : Bool) (k l : Post m) :=
  (if k = l then eqRate full else 0) + if Prox k l then closeRate full else 0

theorem toll_nn (full : Bool) (k l : Post m) : 0 ≤ toll full k l :=
  add_nonneg (ite_nonneg (eqRate_nn _) le_rfl) (ite_nonneg (closeRate_nn _) le_rfl)

theorem toll_grows (k l : Post m) : toll false k l ≤ toll true k l := by
  unfold toll
  apply add_le_add <;> split <;> norm_num [eqRate,closeRate]

theorem toll_move (full : Bool) (x : Cell m) (k l : Post m) :
    toll full (move x k) (move x l) = toll full k l := by
  simp only [toll,prox_move,(move_one _).eq_iff]

theorem toll_sum (full : Bool) (S T : Finset (Post m)) :
    ∑ k ∈ S, ∑ l ∈ T, toll full k l = contact full S T := by
  simp only [toll,sum_add_distrib,contact,hit,brush,hits,crowdAt,mul_sum,mul_ite,mul_one,
    mul_zero,sum_ite_eq]

end Road

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

open Tour

theorem clash_sum (a : C.Book) (S T : Finset (Post m)) :
    C.D.collisionCost (C.chance a) S T = ∑ k ∈ S, ∑ l ∈ T,
      ((if k = l then 2*shareCap (C.chance a l) else 0) +
        193/10*C.D.price (C.chance a) k l) := by
  rw [collisionCost,sharedExp]
  simp only [mul_sum,sum_add_distrib,mul_ite,mul_zero]
  congr 1
  rw [sum_comm (s := S)]
  simp only [sum_ite_eq']

def splitRisk (a : C.Book) (k l : Post m) :=
  1/2*C.chance a k + 1/2*C.chance a l

theorem splits (a : C.Book) (k l : Post m) : 0 ≤ C.splitRisk a k l ∧ C.splitRisk a k l ≤ 1 := by
  unfold splitRisk
  constructor <;> linarith only [C.chance_range a k,C.chance_range a l]

theorem price_board (a : C.Book) (k l : Post m) :
    (if k = l then 2*shareCap (C.chance a l) else 0) +
        193/10*C.D.price (C.chance a) k l ≤
      Road.toll false k l + (Road.toll true k l - Road.toll false k l)*C.splitRisk a k l := by
  have he : (if k = l then 2*shareCap (C.chance a l) else 0) ≤
      (if k = l then eqRate false else 0) +
        ((if k = l then eqRate true else 0) - (if k = l then eqRate false else 0))*
          C.splitRisk a k l := by
    split
    next h =>
      subst k
      unfold eqRate splitRisk shareCap
      norm_num
      linarith only [(C.chance_range a l).1,min_le_right (1/2000:ℝ)
        (1/(36*10^6)+C.chance a l/2000)]
    simp
  have hc : 193/10*C.D.price (C.chance a) k l ≤
      (if Prox k l then closeRate false else 0) +
        ((if Prox k l then closeRate true else 0) - (if Prox k l then closeRate false else 0))*
          C.splitRisk a k l := by
    unfold Board.price
    split
    next h =>
      have h' : Prox k l := C.P.touch h
      have hl (v : Post m) := min_le_right (142/10^11:ℝ) (45/10^12 + 142/10^11*C.chance a v)
      simp only [h',↓reduceIte,splitRisk,closeRate,Bool.false_eq_true,pairCap]
      linarith only [hl k,hl l,(C.chance_range a l).1,(C.chance_range a k).1]
    split
    · simp only [closeRate,Bool.false_eq_true,↓reduceIte]
      linarith only [(C.splits a k l).1]
    simp
  unfold Road.toll
  linarith only [he,hc]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

def surcharge (a : C.Book) :=
  ∑ k ∈ X.raw false, ∑ l ∈ X.raw true,
    (Road.toll true k l - Road.toll false k l)*C.splitRisk a k l

omit [NeZero m] in
theorem gap : X.meet true - X.meet false =
    ∑ k ∈ X.raw false, ∑ l ∈ X.raw true, (Road.toll true k l - Road.toll false k l) := by
  simp only [sum_sub_distrib,toll_sum,Race.meet]

theorem surcharge_range (a : C.Book) :
    0 ≤ C.surcharge X a ∧ C.surcharge X a ≤ X.meet true - X.meet false := by
  rw [gap]
  refine ⟨sum_nonneg fun k _ => sum_nonneg fun l _ =>
    mul_nonneg (sub_nonneg.mpr (toll_grows k l)) (C.splits a k l).1,?_⟩
  exact sum_le_sum fun k _ => sum_le_sum fun l _ =>
    mul_le_of_le_one_right (sub_nonneg.mpr (toll_grows _ _)) (C.splits a k l).2

theorem clash_le (a : C.Book) : C.clash X a ≤ X.meet false + C.surcharge X a := by
  rw [clash,C.clash_sum]
  apply (sum_le_sum (s := X.raw false) fun k _ =>
    sum_le_sum (s := X.raw true) fun l _ => C.price_board a k l).trans_eq
  simp only [sum_add_distrib,toll_sum,surcharge,Race.meet]

theorem worst (a : C.Book) : C.clash X a ≤ X.meet true :=
  (C.clash_le X a).trans ((add_le_add le_rfl (C.surcharge_range X a).2).trans_eq
    (add_sub_cancel _ _))

theorem surcharge_roll (y : Cell m) (a : C.Book) :
    C.surcharge (X.roll y) a =
      ∑ k ∈ X.raw false, ∑ l ∈ X.raw true,
        (Road.toll true k l - Road.toll false k l)*C.splitRisk a (move y k) (move y l) := by
  simp only [surcharge,Race.roll_raw,sum_image (move_one _).injOn,toll_move]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

theorem shifted_pair {k l : Post m} (hk : k ∈ X.raw false) (hl : l ∈ X.raw true)
    (o : Cell m) :
    C.fund (fun x a => C.normCount*C.splitRisk a (move (x-o) k) (move (x-o) l)) ≤
      35/10^6*C.total := by
  have he : ∀ m a b : ℝ, m*(1/2*a+1/2*b) = 1/2*(m*a) + 1/2*(m*b) := by intros;ring
  simp only [splitRisk,he,C.fund_add,C.fund_scale]
  have hh := C.shifted_bound (Road.consists hk) o
  have hv := C.shifted_bound (Road.consists hl) o
  rw [C.fund_scale] at hh hv
  linarith only [hh,hv]

theorem surcharge_cap (o : Cell m) :
    C.fund (fun x a => C.normCount*C.surcharge (X.roll (x-o)) a) ≤
      (X.meet true - X.meet false)*(35/10^6*C.total) := by
  have he (m r v : ℝ) : m*(r*v) = r*(m*v) := mul_left_comm _ _ _
  rw [gap]
  simp only [C.surcharge_roll,mul_sum,C.fund_sum,sum_mul]
  refine sum_le_sum fun k hk => sum_le_sum fun l hl => ?_
  simp only [he C.normCount,C.fund_scale]
  have hi := C.shifted_pair X hk hl o
  rw [C.fund_scale] at hi
  exact mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (toll_grows _ _))

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

def fractionRisk (a : C.Book) := (X.meet true-X.meet false)⁻¹ * C.surcharge X a

theorem fraction_range (a : C.Book) :
    0 ≤ C.fractionRisk X a ∧ C.fractionRisk X a ≤ 1 := by
  obtain ⟨hl,hu⟩ := C.surcharge_range X a
  rw [fractionRisk,← div_eq_inv_mul]
  exact ⟨div_nonneg hl (hl.trans hu),div_le_one_of_le₀ hu (hl.trans hu)⟩

theorem fraction_bound (o : Cell m) :
    C.fund (fun x a => C.normCount*C.fractionRisk (X.roll (x-o)) a) ≤ 35/10^6*C.total := by
  let d := X.meet true-X.meet false
  have hd : 0 ≤ d := by
    unfold d
    rw [gap]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sub_nonneg.mpr (toll_grows _ _)
  simp only [fractionRisk,Race.roll_meet,C.fund_scale]
  have hh := C.surcharge_cap X o
  rw [C.fund_scale] at hh
  have hv : 0 ≤ 35/10^6*C.total := mul_nonneg (by norm_num) C.total_pos.le
  have he : d⁻¹*(d*(35/10^6*C.total)) ≤ 35/10^6*C.total := by
    rcases hd.eq_or_lt with h|h
    · rwa [← h,_root_.inv_zero,zero_mul]
    exact (inv_mul_cancel_left₀ h.ne' _).le
  apply le_trans _ he
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hd)

theorem clash_exp (a : C.Book) :
    Real.exp (C.clash X a) ≤ Real.exp (X.meet false) +
      C.fractionRisk X a * Real.exp (X.meet true) := by
  let r := C.fractionRisk X a
  have hr : 0 ≤ r ∧ r ≤ 1 := C.fraction_range X a
  have he : r * (X.meet true - X.meet false) = C.surcharge X a := by
    obtain ⟨h,h'⟩ := C.surcharge_range X a
    rcases (h.trans h').eq_or_lt with h₀|h₀
    · rw [← h₀,mul_zero]
      exact h.antisymm (h'.trans_eq h₀.symm)
    unfold r fractionRisk
    rw [← div_eq_inv_mul,div_mul_cancel₀ _ h₀.ne']
  have hu := convexOn_exp.2 (Set.mem_univ (X.meet false)) (Set.mem_univ (X.meet true))
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul] at hu
  apply le_trans _ (hu.trans (add_le_add (mul_le_of_le_one_left (Real.exp_pos _).le
    (sub_le_self _ hr.1)) le_rfl))
  exact Real.exp_le_exp.mpr (by linarith only [C.clash_le X a,he])

end City

end

end BH

end

/-!
## Integrated payment for a pair, split into ordinary passes and diverted ones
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

def tokens (x : Cell m) (a : C.Book) := C.P.district.tagged C.F home x a

def adequate (x : Cell m) (a : C.Book) := 2/5*C.chanceTag*C.normCount < C.tokens x a

def baseCost (x : Cell m) (a : C.Book) :=
  claimCost C.chanceTag C.floorCost (C.weightAt x) (C.tokens x a)

def regularCost (x : Cell m) (a : C.Book) :=
  if C.adequate x a then C.baseCost x a else 0

def highCost (x : Cell m) (a : C.Book) :=
  if C.adequate x a then 0 else C.baseCost x a

theorem base_nn (x : Cell m) (a : C.Book) : 0 ≤ C.baseCost x a :=
  div_nonneg (mul_nonneg C.tag_pos.le (sq_nonneg _))
    (C.floor_pos.le.trans (le_max_right _ _))

theorem regular_nn (x : Cell m) (a : C.Book) : 0 ≤ C.regularCost x a :=
  ite_nonneg (C.base_nn _ _) le_rfl

theorem high_nn (x : Cell m) (a : C.Book) : 0 ≤ C.highCost x a :=
  ite_nonneg le_rfl (C.base_nn _ _)

theorem premium_eq (x : Cell m) (a : C.Book) (r s : ℝ) :
    r*C.regularCost x a + s*C.highCost x a =
      premium r s s C.normCount C.chanceTag C.floorCost (C.weightAt x) (C.tokens x a) := by
  have he : C.chanceTag*C.normCount/100 ≤ 2/5*C.chanceTag*C.normCount := by
    linarith only [mul_pos C.tag_pos C.norm_pos]
  unfold premium regularCost highCost adequate baseCost
  split_ifs <;> first | simp; done | linarith

theorem base_split (x : Cell m) (a : C.Book) :
    C.regularCost x a + C.highCost x a = C.baseCost x a := by
  unfold regularCost highCost;split <;> simp

theorem premiums {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r*C.fund C.regularCost + s*C.fund C.highCost ≤
    (r*(10047/10000)+s*(312/10^5))*C.total := by
  rw [← C.fund_scale,← C.fund_scale,← C.fund_add,C.fund_eq]
  simp only [C.premium_eq]
  apply (C.range_ok.premium_bound C.P.principal hr hs hs).trans_eq
  unfold total
  ring

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

theorem base_cap (x : Cell m) (a : C.Book) : C.baseCost x a ≤ 150000*C.normCount := by
  apply (div_le_iff₀ (C.floor_pos.trans_le (le_max_right _ (C.floorCost)))).mpr
  have hu : C.normCount ≤ 2968750*C.floorCost := C.P.district.room C.cert.scale
  have hh := mul_le_mul C.tag_range.2
    (pow_le_pow_left₀ (C.wt_pos x).le (C.wt_range x).2 2) (sq_nonneg _) (by norm_num)
  apply hh.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (show 0 ≤ 150000*C.normCount from mul_nonneg (by norm_num) C.norm_pos.le))
  linarith only [sq_nonneg C.normCount,mul_le_mul_of_nonneg_left hu C.norm_pos.le]

theorem regular_cap (x : Cell m) (a : C.Book) :
    C.regularCost x a ≤ 252/100*C.normCount := by
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (C.wt_pos x).le (C.wt_range x).2 2) C.tag_pos.le
  unfold regularCost
  split
  next he =>
    have hl : 2/5*C.chanceTag*C.normCount ≤ max (C.tokens x a) C.floorCost :=
      (le_of_lt he).trans (le_max_left _ _)
    apply (div_le_iff₀ (C.floor_pos.trans_le (le_max_right _ _))).mpr
    apply hh.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 252/100*C.normCount from mul_nonneg (by norm_num) C.norm_pos.le))
    linarith only [mul_nonneg C.tag_pos.le (sq_nonneg C.normCount)]
  exact mul_nonneg (by norm_num) C.norm_pos.le

def normalCharge (f : C.Bill) := C.fund fun x a => f x a * C.regularCost x a
def higherCharge (f : C.Bill) := C.fund fun x a => f x a * C.highCost x a

def Allow (f : C.Bill) := ∀ x a, 0 ≤ f x a ∧ f x a ≤ 1

theorem charges_nn {f : C.Bill} (hf : C.Allow f) :
    0 ≤ C.normalCharge f ∧ 0 ≤ C.higherCharge f :=
  ⟨C.fund_nonneg fun _ _ => mul_nonneg (hf _ _).1 (C.regular_nn _ _),
    C.fund_nonneg fun _ _ => mul_nonneg (hf _ _).1 (C.high_nn _ _)⟩

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

def wager (x : Cell m) (a : C.Book) := if C.ok X a then
  C.table.expense (C.key a) (home x) (C.road X a false) (C.road X a true) a else 0

theorem wager_nn (x : Cell m) (a : C.Book) : 0 ≤ C.wager X x a :=
  ite_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) le_rfl

theorem wager_bound (x : Cell m) (a : C.Book) :
    C.wager X x a ≤ 1026/1000*(Real.exp (C.clash X a) *
      Real.exp (C.excess X (home x) a)) := by
  unfold wager
  split
  next h =>
    rw [← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    rw [excess,ite_eq_left h]
    exact sub_le_iff_le_add'.mp (le_max_right _ _)
  positivity

theorem base_expense (full : Bool) : Real.exp (X.meet full) ≤ X.expense C.depth full := by
  rw [Race.expense_eq]
  exact Real.exp_le_exp.mpr (le_add_of_nonneg_right
    (mul_nonneg Tour.flareRate_nn (C.toll_nn X)))

theorem wage_raw (x : Cell m) (a : C.Book) :
    C.wager X x a ≤ 1026/1000 * (Real.exp (C.clash X a) +
      Real.exp (X.meet true)*(Real.exp (C.excess X (home x) a)-1)) := by
  apply (C.wager_bound X x a).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (C.worst X a))
    (sub_nonneg.mpr (Real.one_le_exp (C.excess_nn X (home x) a)))
  linarith only [he]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

def stake (f : C.Bill) (x : Cell m) (a : C.Book) :=
  f x a * C.baseCost x a * C.wager X x a

variable {C} {f : C.Bill}

theorem Allow.stake_nn (hf : C.Allow f) (x : Cell m) (a : C.Book) :
    0 ≤ C.stake X f x a :=
  mul_nonneg (mul_nonneg (hf x a).1 (C.base_nn _ _)) (C.wager_nn _ _ _)

theorem Allow.worst (hf : C.Allow f) (x : Cell m) (a : C.Book) :
    f x a * C.baseCost x a ≤ 150000*C.normCount :=
  (mul_le_of_le_one_left (C.base_nn _ _) (hf x a).2).trans (C.base_cap x a)

theorem Allow.blend (hf : C.Allow f) (x : Cell m) (a : C.Book) :
    f x a * C.baseCost x a * Real.exp (C.clash X a) ≤
      X.expense C.depth false * (f x a*C.regularCost x a) +
      X.expense C.depth true * (f x a*C.highCost x a +
        252/100 * (C.normCount*C.fractionRisk X a)) := by
  rw [← C.base_split,mul_add,add_mul]
  have hu := (C.clash_exp X a).trans (add_le_add (C.base_expense X false)
    (mul_le_mul_of_nonneg_left (C.base_expense X true) (C.fraction_range X a).1))
  have ha := mul_le_mul_of_nonneg_left hu
    (mul_nonneg (hf x a).1 (C.regular_nn x a))
  have hb := mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr (C.worst X a)).trans (C.base_expense X true))
    (mul_nonneg (hf x a).1 (C.high_nn x a))
  have hc := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (C.regular_nn x a) (hf x a).2).trans (C.regular_cap x a))
    (mul_nonneg (C.fraction_range X a).1 (X.expense_nn C.depth true))
  linarith only [ha,hb,hc]

theorem Allow.quote (hf : C.Allow f) (x : Cell m) (a : C.Book) :
    C.stake X f x a ≤ 1026/1000 * (
      X.expense C.depth false * (f x a*C.regularCost x a) +
      X.expense C.depth true * (f x a*C.highCost x a +
        252/100 * (C.normCount*C.fractionRisk X a)) +
      (150000*Real.exp (X.meet true)) *
        (C.normCount*(Real.exp (C.excess X (home x) a)-1))) := by
  apply (mul_le_mul_of_nonneg_left (C.wage_raw X x a)
    (mul_nonneg (hf x a).1 (C.base_nn x a))).trans
  rw [mul_left_comm _ (1026/1000),mul_add (f x a * _)]
  refine mul_le_mul_of_nonneg_left (add_le_add (hf.blend X x a) ?_) (by norm_num)
  have he := mul_le_mul_of_nonneg_right (hf.worst x a)
    (mul_nonneg (Real.exp_pos (X.meet true)).le
      (sub_nonneg.mpr (Real.one_le_exp (C.excess_nn X (home x) a))))
  exact he.trans_eq (by ring)

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

theorem excess_average (o : Cell m) :
    C.fund (fun x a => (150000*Real.exp (X.meet true)) *
      (C.normCount*(Real.exp (C.excess (X.roll (x-o)) (home x) a)-1))) ≤
    (16/10^6)*X.expense C.depth true * C.total := by
  let r := 150000/10^10 * X.expense C.depth true
  apply le_trans (C.fund_bound (c := r)
    (mul_nonneg (by norm_num) (X.expense_nn _ _)) ?_)
  · unfold r
    linarith only [mul_nonneg (X.expense_nn C.depth true) C.total_pos.le]
  intro x
  rw [Law.smul,Law.smul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (C.overcharge (X.roll (x-o)) (home x)) C.norm_pos.le)
    (by positivity : 0 ≤ 150000*Real.exp (X.meet true))).trans_eq
  unfold r
  conv_rhs => rw [← X.roll_expense (x-o)]
  rw [Race.expense_eq,Race.roll_meet,Real.exp_add]
  unfold tollTotal Tour.flareRate
  ring

def forecast (f : C.Bill) := 1026/1000 * (
  X.expense C.depth false * C.normalCharge f +
  X.expense C.depth true * (C.higherCharge f + 11/10^5*C.total))

theorem Allow.usual {C : City L N n m b h g β} {f : C.Bill} (hf : C.Allow f) (o : Cell m) :
    C.fund (fun x => C.stake (X.roll (x-o)) f x) ≤ C.forecast X f := by
  apply le_trans (C.fund_mono fun x a => hf.quote (X.roll (x-o)) x a)
  simp only [Race.roll_expense,Race.roll_meet]
  rw [C.fund_scale,C.fund_add,C.fund_add,C.fund_scale,C.fund_scale,C.fund_add,
    C.fund_scale (252/100)]
  unfold forecast normalCharge higherCharge
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh := mul_le_mul_of_nonneg_left (C.fraction_bound X o) (X.expense_nn C.depth true)
  linarith only [hh,C.excess_average X o,mul_nonneg (X.expense_nn C.depth true) C.total_pos.le]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

def diversionBill (k : Post m) :=
  160000*C.total * (slip X.σ k C.depth (X.R false) (X.R true) * X.expense C.depth true)

variable {C} {f : C.Bill}

theorem Allow.divert (hf : C.Allow f) (k : Post m) (x : Cell m) :
    C.cert.reports.avg (fun a => lit (C.diverted X k a)*C.stake X f x a) ≤
      (154000*tieFee X k C.depth*X.expense C.depth true)*C.normCount := by
  let c := 150000*C.normCount*(1026/1000*Real.exp (X.meet true))
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) C.norm_pos.le) (by positivity)
  apply le_trans _ (show c * C.cert.reports.restrict (C.diverted X k)
    (fun a => Real.exp (C.excess X (home x) a)) ≤ _ from ?_)
  · rw [Law.restrict,← Law.smul]
    apply Law.mono
    intro a
    by_cases e : C.diverted X k a
    · rw [lit_yes e,one_mul,ite_eq_left e]
      unfold stake c
      apply (mul_le_mul (hf.worst x a) (C.wager_bound X _ _) (C.wager_nn _ _ _)
        (mul_nonneg (by norm_num) C.norm_pos.le)).trans
      rw [mul_assoc _ _ (Real.exp _),mul_assoc (1026/1000)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (C.worst X a))
          (Real.exp_pos _).le) (by norm_num)) (mul_nonneg (by norm_num) C.norm_pos.le)
    rw [lit_no e,zero_mul,ite_eq_right e,mul_zero]
  apply (mul_le_mul_of_nonneg_left (C.divert_cost X k _) hc).trans
  have he : Real.exp (X.meet true)*Real.exp (C.tollTotal X) ≤ X.expense C.depth true := by
    rw [← Real.exp_add,Race.expense_eq]
    exact Real.exp_le_exp.mpr (add_le_add le_rfl (le_mul_of_one_le_left (C.toll_nn X)
      (by norm_num [Tour.flareRate])))
  unfold c
  have h₀ := mul_nonneg C.norm_pos.le (tie_nn X k C.depth)
  linarith only [mul_le_mul_of_nonneg_left he h₀,mul_nonneg h₀ (X.expense_nn C.depth true)]

theorem Allow.accidental (hf : C.Allow f) (o : Cell m) (k : Post m) :
    C.fund (fun x a => lit (C.diverted (X.roll (x-o)) (move (x-o) k) a) *
      C.stake (X.roll (x-o)) f x a) ≤ C.diversionBill X k := by
  let v := slip X.σ k C.depth (X.R false) (X.R true)
  have hv : 0 ≤ v := by simpa only [Race.roll_tieFee] using
    (tie_nn (X.roll 0) (move 0 k) C.depth)
  apply le_trans (C.fund_bound (c := 154000*v*X.expense C.depth true)
    (mul_nonneg (mul_nonneg (by norm_num) hv) (X.expense_nn _ _)) ?_)
  · change _ ≤ 160000*C.total * (v*X.expense C.depth true)
    linarith only [mul_nonneg (mul_nonneg hv (X.expense_nn C.depth true)) C.total_pos.le]
  intro x
  exact (hf.divert (X.roll (x-o)) (move (x-o) k) x).trans_eq
    (by rw [Race.roll_tieFee,Race.roll_expense])

end City

end

end BH

end

/-!
## Paired estimates for open paths and two adjacent faces of a cell
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

open Sway Roof Road

namespace Tour

variable {m w : ℕ} [NeZero m] {wind : Bool} {σ : Equiv.Perm Axis} {I : Finset (ZMod m)}
  (B : Tour m w wind σ I) {T : Track m} {i : ℕ}

def dual (Y Z : Sway.Draw w) := Race.tandem σ I (B.slow Y 0) (B.slow Z 0)

theorem dual_cost (B : Tour m w false σ I) (H : ℕ) (full : Bool) :
    uniform (fun Y => uniform fun Z => (B.dual Y Z).expense H full) ≤
      if full then 241/100 else 10091/10000 := by
  rw [uniform_exchange]
  apply le_trans _ (uniform_const (Sway.Draw w) _).le
  apply uniform_mono
  intro Z
  exact (B.expected (B.speed Z 0) H full 0).trans (open_factor full)

end Tour

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

theorem allow_all : C.Allow (fun _ _ => 1) := fun _ _ => ⟨zero_le_one,le_rfl⟩

theorem plain_pair {w : ℕ} {σ : Equiv.Perm Axis} {I : Finset (ZMod m)}
    (B : Tour m w false σ I) (o : Cell m) :
    C.fund (fun x a => uniform fun Y => uniform fun Z =>
      C.baseCost x a * C.wager ((B.dual Y Z).roll (x-o)) x a) ≤ 1049/1000*C.total := by
  rw [C.fund_uniform]
  simp only [C.fund_uniform]
  apply le_trans _ (show uniform (fun Y => uniform fun Z =>
      C.forecast (B.dual Y Z) (fun _ _ => 1)) ≤ _ from ?_)
  · apply uniform_mono
    intro Y
    apply uniform_mono
    intro Z
    apply le_trans _ (C.allow_all.usual (B.dual Y Z) o)
    exact C.fund_mono fun x a => by rw [stake,one_mul]
  simp only [forecast,uniform_scale,uniform_add,uniform_mul,normalCharge,higherCharge,one_mul]
  have h₁ : 0 ≤ C.fund C.regularCost := C.fund_nonneg C.regular_nn
  have h₂ : 0 ≤ C.fund C.highCost + 11/10^5*C.total :=
    add_nonneg (C.fund_nonneg C.high_nn) (mul_nonneg (by positivity) C.total_pos.le)
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (B.dual_cost C.depth false) h₁)
    (mul_le_mul_of_nonneg_right (B.dual_cost C.depth true) h₂))
    (by norm_num : (0:ℝ) ≤ 1026/1000)).trans
  simp
  linarith only [C.total_pos,C.premiums (by norm_num : (0:ℝ) ≤ 10091/10000)
    (by norm_num : (0:ℝ) ≤ 241/100)]

end City

end

section

open Roof Sway

namespace Road

variable {m : ℕ} {σ : Equiv.Perm Axis}

variable [NeZero m]

theorem loops_add (f g : Rider m → Rider m → ℝ) :
    loops (fun r s => f r s + g r s) = loops f + loops g := by
  simp only [loops,uniform_add,mul_add]

theorem loops_scale (c : ℝ) (f : Rider m → Rider m → ℝ) :
    loops (fun r s => c*f r s) = c*loops f := by
  simp only [loops,uniform_scale,mul_left_comm _ c]

theorem loops_mul (c : ℝ) (f : Rider m → Rider m → ℝ) :
    loops (fun r s => f r s*c) = loops f*c := by
  simp only [loops,uniform_mul,mul_assoc]

theorem ride_slow (r : Rider m) : Speed (ride r) 2 2 :=
  (around (Equiv.refl Axis) r.1).slow r.2.1 r.2.2

def contest (σ : Equiv.Perm Axis) (r s : Rider m) :=
  Race.tandem σ univ (ride_slow r) (ride_slow s)

theorem shift_contest (σ : Equiv.Perm Axis) (x : Cell m) (r s : Rider m) :
    contest σ (shifted σ x r) (shifted σ x s) = (contest σ r s).roll x := by
  unfold contest Race.tandem Race.roll
  congr 1
  · exact (slide_all σ x).symm
  funext j
  cases j <;> simp [ride_shifted]

end Road

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (X : Race m)

def traverses (K : C.Keys) (σ : Equiv.Perm Axis) (d : Axis) (v : Cell m)
    (s : Bool) (R : Track m) :=
  visits σ d v s (C.reroute K σ R)

def pass (d : Axis) (v : Cell m) (s : Bool) (a : C.Book) :=
  ∀ j, C.traverses (C.key a) X.σ d v s (X.R j)

theorem direct {K : C.Keys} {σ : Equiv.Perm Axis} {d : Axis} {x : Cell m}
    {s : Bool} {R : Track m} (he : ¬ C.affects K σ R (axis σ x)) :
    C.traverses K σ d x s R ↔ visits σ d x s R := by
  have h := not_not.mp he
  rw [traverses,visits,reroute,C.Q.bend_flat _ h,C.Q.bend_flat_step _ h,visits]

def clear (d : Axis) (v : Cell m) (s : Bool) :=
  lit (visits X.σ d v s (X.R false))*lit (visits X.σ d v s (X.R true))

omit [NeZero m] in
theorem clear_nn (d : Axis) (v : Cell m) (s : Bool) : 0 ≤ clear X d v s :=
  mul_nonneg (lit_nn _) (lit_nn _)

theorem active_bound (d : Axis) (v x : Cell m) (s : Bool) (a : C.Book)
    (hu : X.I = univ) :
    lit (C.pass (X.roll x) d (v+x) s a) ≤ clear X d v s +
      lit (C.diverted (X.roll x) (move x (linkAt v (X.σ d))) a) := by
  let k := move x (linkAt v (X.σ d))
  by_cases h : C.pass (X.roll x) d (v+x) s a
  · rw [lit_yes h]
    by_cases hc : C.bent (X.roll x) k a
    · have hd : C.diverted (X.roll x) k a := by
        refine ⟨fun j => ?_,hc⟩
        unfold road route
        rw [show (X.roll x).I = univ by change slideSet _ _ X.I = _;rw [hu,slide_all]]
        exact travels (h j)
      rw [lit_yes hd]
      exact le_add_of_nonneg_left (clear_nn _ _ _ _)
    have e (j : Bool) : visits X.σ d v s (X.R j) :=
      (shift_visits _ _ _ _ _ _).mp
        ((C.direct (fun ht => hc ⟨j,ht⟩)).mp (h j))
    rw [clear,lit_yes (e false),lit_yes (e true),one_mul]
    exact le_add_of_nonneg_right (lit_nn _)
  rw [lit_no h]
  exact add_nonneg (clear_nn _ _ _ _) (lit_nn _)

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

def encounter (σ : Equiv.Perm Axis) (d : Axis) (v : Cell m) (s : Bool) (f : C.Bill)
    (x : Cell m) (a : C.Book) (r q : Rider m) :=
  lit (C.pass (contest σ r q) d (v+x) s a)*C.stake (contest σ r q) f x a

theorem fund_loops (f : Cell m → C.Book → Rider m → Rider m → ℝ)
    (σ : Equiv.Perm Axis) :
    C.fund (fun x a => loops (f x a)) =
      loops (fun r q => C.fund fun x a => f x a (shifted σ x r) (shifted σ x q)) := by
  apply Eq.trans (b := C.fund (fun x a => loops
    (fun r q => f x a (shifted σ x r) (shifted σ x q))))
  · apply congrArg C.fund
    ext x a
    exact (loops_perm (f x a) _).symm
  simp only [loops,C.fund_scale,C.fund_uniform]

variable {C} {f : C.Bill}

theorem Allow.encounters (hf : C.Allow f) (σ : Equiv.Perm Axis) (d : Axis)
    (v : Cell m) (s : Bool) (r q : Rider m) :
    C.fund (fun x a => C.encounter σ d v s f x a (shifted σ x r) (shifted σ x q)) ≤
      clear (contest σ r q) d v s * C.forecast (contest σ r q) f +
      C.diversionBill (contest σ r q) (linkAt v (σ d)) := by
  let X := contest σ r q
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (hf.usual X 0)
    (clear_nn X d v s)) (hf.accidental X 0 (linkAt v (σ d))))
  rw [← C.fund_scale,← C.fund_add]
  apply C.fund_mono
  intro x a
  simp only [encounter,shift_contest,sub_zero,← add_mul]
  exact mul_le_mul_of_nonneg_right (C.active_bound X d v x s a rfl)
    (hf.stake_nn (X.roll x) x a)

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

def loopPrice (f : C.Bill) := 1026/1000 * (capacity false * C.normalCharge f +
  capacity true * (C.higherCharge f + 11/10^5*C.total))

theorem incidental (σ : Equiv.Perm Axis) (k : Post m) :
    loops (fun r q => C.diversionBill (contest σ r q) k) ≤ 16/10^11*C.total := by
  unfold diversionBill
  rw [loops_scale]
  have hh := mul_le_mul_of_nonneg_left (slip_total σ k C.depth)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 160000) C.total_pos.le)
  apply hh.trans
  exact le_of_eq (by ring)

variable {C} {f : C.Bill}

theorem Allow.loop_request (hf : C.Allow f) (σ : Equiv.Perm Axis) (d : Axis)
    (v : Cell m) (s : Bool) :
    loops (fun r q : Rider m => clear (contest σ r q) d v s * C.forecast (contest σ r q) f)
      ≤ intensityAt m d s ^ 2 * C.loopPrice f := by
  let g full r q := clear (contest σ r q) d v s * (contest σ r q).expense C.depth full
  have hg (full) : loops (g full) ≤ capacity full * intensityAt m d s ^ 2 :=
    visit_cost σ _ _ _ _ _
  have h (r q : Rider m) :
      clear (contest σ r q) d v s * C.forecast (contest σ r q) f =
        1026/1000 * (g false r q*C.normalCharge f +
          g true r q*(C.higherCharge f + 11/10^5*C.total)) := by
    unfold g forecast
    ring
  simp only [h,loops_scale,loops_add,loops_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (hg false) (C.charges_nn hf).1)
    (mul_le_mul_of_nonneg_right (hg true) (add_nonneg (C.charges_nn hf).2
      (mul_nonneg (by norm_num) C.total_pos.le)))) (by norm_num : (0:ℝ) ≤ 1026/1000))
  unfold loopPrice
  exact le_of_eq (by ring)

theorem Allow.visits (hf : C.Allow f) (σ : Equiv.Perm Axis) (d : Axis)
    (v : Cell m) (s : Bool) :
    C.fund (fun x a => loops (C.encounter σ d v s f x a)) ≤
      intensityAt m d s ^ 2 * C.loopPrice f + 16/10^11*C.total := by
  rw [C.fund_loops _ σ]
  apply (loops_mono (hf.encounters σ d v s)).trans
  rw [loops_add]
  exact add_le_add (hf.loop_request σ d v s) (C.incidental _ _)

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

theorem combine {f k : C.Bill} (hc : ∀ x a, f x a + k x a ≤ 1) :
    C.loopPrice f + C.loopPrice k ≤ 1051/1000*C.total := by
  have h₁ : C.normalCharge f + C.normalCharge k ≤ C.fund C.regularCost := by
    rw [normalCharge,normalCharge,← C.fund_add]
    exact C.fund_mono fun x a => by
      rw [← add_mul]
      exact mul_le_of_le_one_left (C.regular_nn _ _) (hc x a)
  have h₂ : C.higherCharge f + C.higherCharge k ≤ C.fund C.highCost := by
    rw [higherCharge,higherCharge,← C.fund_add]
    exact C.fund_mono fun x a => by
      rw [← add_mul]
      exact mul_le_of_le_one_left (C.high_nn _ _) (hc x a)
  have h₃ := C.premiums (by norm_num : (0:ℝ) ≤ 10103/10000) (by norm_num : (0:ℝ) ≤ 277/100)
  norm_num [loopPrice,capacity]
  linarith only [h₁,h₂,h₃,C.total_pos]

theorem two_faces {f k : C.Bill} (hf : C.Allow f) (hk : C.Allow k)
    (hc : ∀ x a, f x a+k x a ≤ 1) (σ : Equiv.Perm Axis) (d : Axis)
    (u v : Cell m) (s : Bool) :
    C.fund (fun x a => loops (C.encounter σ d u s f x a)) +
      C.fund (fun x a => loops (C.encounter σ d v s k x a)) ≤
      (1051/1000*intensityAt m d s ^ 2 + 32/10^11)*C.total := by
  linarith only [hf.visits σ d u s,hk.visits σ d v s,mul_le_mul_of_nonneg_left
    (C.combine hc) (sq_nonneg (intensityAt m d s))]

end City

end

end BH

end

/-!
## Moving one label and preserving the common distribution of the others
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

abbrev audit (K : C.Keys) := C.D.ledger C.F K

abbrev paid (f : C.Book → ℝ) :=
  ∑ a : C.Book, f a * C.D.archive C.F β a

variable {K : C.Keys} {f v : C.Book → ℝ}

theorem paid_le (h : ∀ K, C.audit K f ≤ C.audit K v) : C.paid f ≤ C.paid v := by
  have ha : ∀ M : Fock L N,
      (∑ a : C.Book, f a*C.D.assemble C.F β (β/2) M a) ≤
      (∑ a : C.Book, v a*C.D.assemble C.F β (β/2) M a) := by
    intro M
    have ht := C.cert.cold
    have hp := pow_pos C.F.pos 2
    apply C.D.switch_le C.F (f := fun _ => f) (v := fun _ => v) _ _ h
    · exact fun _ => (boltz_pos _ (by unfold innerTick; linarith only [ht,hp]) _ _).le
    exact fun _ => (boltz_pos _ (by unfold innerTick; linarith only [ht,hp]) _ _).le
  have hh := sum_le_sum (s := univ) fun M _ => ha M
  rw [sum_comm,sum_comm (f := fun M a => v a*C.D.assemble C.F β (β/2) M a)] at hh
  simpa only [← mul_sum,C.D.archive_eq] using hh

theorem transfer_eq (t : ℝ) (M : Fock L N) (h : ∀ K, C.audit K f = C.audit K v) :
    ∑ a : C.Book, f a*C.D.assemble C.F β t M a =
      ∑ a : C.Book, v a*C.D.assemble C.F β t M a := by
  unfold Board.assemble
  rw [C.D.split_sum C.F _ _ (fun _ => f),C.D.split_sum C.F _ _ (fun _ => v)]
  exact sum_congr rfl fun K _ => congrArg (_ * ·) (h K)

theorem supported (h : ∀ a, 0 < C.D.lot C.F K a → f a ≤ v a) :
    C.audit K f ≤ C.audit K v := by
  rw [audit,C.D.ledger_eq,C.D.ledger_eq]
  apply sum_le_sum
  intro a _
  rcases (show 0 ≤ C.D.lot C.F K a from
    prod_nonneg fun _ _ => (C.D.sourceLaw C.F _).nn _).eq_or_lt with hz|hz
  · rw [← hz,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h a hz)
    ((C.D.chamber C.F K).weight_pos a).le) hz.le

theorem audit_eq (h : ∀ a, 0 < C.D.lot C.F K a → f a = v a) :
    C.audit K f = C.audit K v :=
  le_antisymm (C.supported fun a ha => (h a ha).le)
    (C.supported fun a ha => (h a ha).ge)

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable {K : C.Keys} {a : C.Book} {x : Cell m} {i : Fin N}

abbrev pool (K : C.Keys) (x : Cell m) := C.D.crowd K (home x)

def resident (a : C.Book) (i : Fin N) := C.P.atCell (C.F.inspect a i)

theorem pool_mem : i ∈ C.pool K x ↔ C.D.marked K i (home x) := by
  simp only [pool,Board.crowd,mem_filter,mem_univ,true_and]

theorem pool_large (hk : ¬ C.D.depleted C.F K (home x)) :
    C.floorCost < (C.pool K x).card := by
  let D := C.D.backup C.F (home x)
  have he : C.floorCost < (D.rank K:ℝ) := lt_of_not_ge hk
  apply he.trans_le
  exact Nat.cast_le.mpr (card_le_card (fun i hi => C.pool_mem.mpr
    ((D.pick_valid K).1 i hi)))

theorem pool_at (ha : 0 < C.D.lot C.F K a) (hi : i ∈ C.pool K x) :
    C.resident a i = x := by
  have hp := C.D.lot_pos C.F ha i
  have he : 0 < (C.D.place C.F (K i)).pm (C.F.spot (a i)) := by
    by_contra! h
    apply (not_le.mpr hp)
    apply le_trans _ ((C.D.place C.F (K i)).const 0).le
    apply Law.on_support
    intro y hy
    by_contra! ht
    exact (not_le.mpr hy) ((C.D.flight_read C.F hy ht) ▸ h)
  change 0 < ((C.D.exhibit C.F K).law i).pm _ at he
  rw [C.D.mark_law C.F (C.pool_mem.mp hi)] at he
  exact C.P.mem_tiles.mp ((Law.flat_active (C.D.nonempty (home x) C.F.pos)).mp he)

theorem tag_at (ha : 0 < C.D.lot C.F K a) (i : Fin N) : C.D.tag (K i) = (a i).2 :=
  (C.D.source_active C.F (C.D.lot_pos C.F ha i)).2

theorem tokens_eq (ha : 0 < C.D.lot C.F K a) (x : Cell m) :
    C.tokens x a = (C.pool K x).card := by
  rw [tokens,tagged,District.tally,pool,Board.crowd,← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases hi : C.D.marked K i (home x)
  · have ht : C.P.district.which (C.F.spot (a i)) = x := C.pool_at ha (C.pool_mem.mpr hi)
    rw [ite_eq_left ht,ite_eq_left hi,advertised,← C.tag_at ha i]
    exact ite_eq_left hi
  rw [ite_eq_right hi,advertised,← C.tag_at ha i]
  unfold marked at hi
  rw [ite_eq_right hi,ite_self]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

structure Delivery (x : Cell m) where
  available : C.Keys → Prop
  edges : C.Keys → Finset (Post m)
  root : C.Keys → Cell m
  cable : ∀ K, C.D.Cable (edges K) (home (root K))
  reaches : ∀ K, available K → C.D.Path (edges K) (home (root K)) (home x)
  stock : ∀ K, available K → C.D.Supplied C.F K (edges K)
  crowded : ∀ K, C.D.Slender (edges K)
  excludes : ∀ K, home x ∉ edges K
  free : ∀ K, available K → ¬C.D.depleted C.F K (home x)

abbrev Pay (C : City L N n m b h g β) := C.Book → Fin N → ℝ

def Owned (W : C.Pay) (x : Cell m) :=
  ∀ a i, W a i ≠ 0 → C.resident a i = x ∧ C.P.district.flags C.F home a i ≠ 0

def worth (x : Cell m) (K : C.Keys) := C.weightAt x/(C.pool K x).card

theorem worth_nn (x : Cell m) (K : C.Keys) : 0 ≤ C.worth x K :=
  div_nonneg (C.wt_pos _).le (Nat.cast_nonneg _)

theorem worth_eq (x : Cell m) (K : C.Keys) (h : ¬ C.D.depleted C.F K (home x)) :
    (C.pool K x).card*C.worth x K = C.weightAt x :=
  mul_div_cancel₀ _ (C.floor_pos.trans (C.pool_large h)).ne'

variable {C} {x : Cell m}

namespace Delivery

variable (J : C.Delivery x)

def raw (K : C.Keys) (a : C.Book) (i : Fin N) :=
  if ha : J.available K then
    if i ∈ C.pool K x then C.worth x K*
      C.table.charge K ((J.cable K).tip (J.reaches K ha)) i a else 0
  else 0

def pay (a : C.Book) (i : Fin N) :=
  if C.resident a i = x ∧ C.P.district.flags C.F home a i ≠ 0 then J.raw (C.key a) a i else 0

theorem owned : C.Owned J.pay x :=
  fun _ _ h => of_not_not fun e => h (ite_eq_right e)

theorem raw_nn (K : C.Keys) (a : C.Book) (i : Fin N) : 0 ≤ J.raw K a i := by
  unfold raw
  split
  next ha =>
    split
    next hi =>
      exact mul_nonneg (C.worth_nn _ _) (C.table.charge_nn _ (J.stock K ha)
        (J.excludes K) (C.pool_mem.mp hi) _)
    exact le_rfl
  exact le_rfl

theorem pay_nn (a : C.Book) (i : Fin N) : 0 ≤ J.pay a i :=
  ite_nonneg (J.raw_nn _ _ _) le_rfl

end Delivery

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable {C} {x : Cell m} {K : C.Keys} {a : C.Book}

namespace Delivery

variable (J : C.Delivery x)

theorem pay_eq (ha : 0 < C.D.lot C.F K a) (i : Fin N) :
    J.pay a i = J.raw K a i := by
  have he : C.key a = K := C.D.lot_stub C.F ha
  rw [pay,he]
  by_cases h : i ∈ C.pool K x
  · apply ite_eq_left
    have hl := C.pool_at ha h
    refine ⟨hl,?_⟩
    have hj : C.P.district.which (C.F.inspect a i) = x := hl
    have ht : (a i).2 = some (home x) := (C.tag_at ha i).symm.trans (C.pool_mem.mp h)
    simp [flags,hj,advertised,ht]
  unfold raw
  split_ifs <;> rfl

theorem pay_off (hk : ¬ J.available K) (ha : 0 < C.D.lot C.F K a) (i : Fin N) :
    J.pay a i = 0 := by rw [J.pay_eq ha,raw,dite_eq_right hk]

theorem pay_marked (hk : J.available K) (ha : 0 < C.D.lot C.F K a) (i : Fin N) :
    J.pay a i = if i ∈ C.pool K x then C.worth x K *
        C.table.charge K ((J.cable K).tip (J.reaches K hk)) i a else 0 := by
  rw [J.pay_eq ha,raw,dite_eq_left hk]

def result (K : C.Keys) (a : C.Book) (f : Fin N → BH.Field L N) :=
  C.weightAt x * (C.D.areaLaw (home x) C.F.pos).avg (fun y =>
    C.table.reception K (J.cable K) (C.F.inspect a) y f)

theorem one (K : C.Keys) (a : C.Book) :
    J.result K a (fun _ _ => 1) = C.weightAt x := by
  simp only [result,Table.reception_one,Law.const,mul_one]

end Delivery

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable {C} {x : Cell m} {K : C.Keys} {a : C.Book}

namespace Delivery

variable (J : C.Delivery x)

theorem audit_pay (hk : J.available K) (f : Fin N → BH.Field L N)
    (hf : ∀ i j A, f i A = f j (A ∘ Equiv.swap i j)) :
    C.audit K (fun a => ∑ i, J.pay a i * f i (C.F.inspect a)) =
      C.audit K (fun a => J.result K a f) := by
  let P := (J.cable K).tip (J.reaches K hk)
  let G (a : C.Book) := (C.D.areaLaw (home x) C.F.pos).avg fun y =>
    C.table.reception K (J.cable K) (C.F.inspect a) y f
  have he := C.audit_eq (K := K)
    (f := fun a => ∑ i, J.pay a i*f i (C.F.inspect a))
    (v := fun a => C.worth x K*(∑ i ∈ C.pool K x,
      C.table.charge K P i a * f i (C.F.inspect a))) (by
        intro a ha
        simp only [J.pay_marked hk ha,ite_mul,zero_mul,← sum_filter,mul_assoc,← mul_sum,P,filter_mem_eq_inter,univ_inter])
  apply he.trans
  change C.D.ledger C.F K _ = C.D.ledger C.F K (fun a => C.weightAt x*G a)
  rw [ledger_smul,ledger_sum,ledger_smul]
  have hh := sum_congr (s₁ := C.pool K x) rfl fun i hi =>
    C.table.charge_pay (J.cable K) (J.reaches K hk) (J.stock K hk)
      (J.excludes K) (C.pool_mem.mp hi) f hf
  unfold P
  rw [hh,sum_const,nsmul_eq_mul,← mul_assoc,mul_comm (C.worth _ _),
    C.worth_eq x K (J.free _ hk)]

theorem unused (hk : ¬J.available K) (f : Fin N → BH.Field L N) :
    C.audit K (fun a => ∑ i, J.pay a i*f i (C.F.inspect a)) = 0 := by
  rw [← C.D.ledger_zero C.F K]
  exact C.audit_eq fun a ha => by simp [J.pay_off hk ha]

theorem first (f : Fin N → BH.Field L N)
    (hf : ∀ i j A, f i A = f j (A ∘ Equiv.swap i j)) (K : C.Keys) :
    C.audit K (fun a => ∑ i, J.pay a i * f i (C.F.inspect a)) =
      C.audit K (fun a => if J.available K then J.result K a f else 0) := by
  by_cases hk : J.available K
  · simpa only [ite_eq_left hk] using J.audit_pay hk f hf
  simp only [ite_eq_right hk,J.unused hk,audit,ledger_zero]

end Delivery

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable {C} {x : Cell m} {K : C.Keys} {a : C.Book}

namespace Delivery

variable (J : C.Delivery x)

theorem mass :
    C.paid (fun a => ∑ i, J.pay a i) =
      C.paid (fun a => lit (J.available (C.key a))*C.weightAt x) := by
  have hh (K : C.Keys) :
      C.audit K (fun a => ∑ i, J.pay a i) =
        C.audit K (fun a => lit (J.available (C.key a))*C.weightAt x) := by
    have hg := J.first (fun _ _ => 1) (fun _ _ _ => rfl) K
    simp only [J.one,mul_one] at hg
    apply hg.trans
    apply C.audit_eq
    intro a ha
    have he : C.key a = K := C.D.lot_stub C.F ha
    rw [he]
    simp [lit]
  exact (C.paid_le fun K => (hh K).le).antisymm (C.paid_le fun K => (hh K).ge)

theorem first_real (t : ℝ) (M : Fock L N) (f : Fin N → BH.Field L N)
    (hf : ∀ i j A, f i A = f j (A ∘ Equiv.swap i j)) :
    ∑ a : C.Book, (∑ i, J.pay a i*f i (C.F.inspect a))*C.D.assemble C.F β t M a =
    ∑ a : C.Book, (if J.available (C.key a) then J.result (C.key a) a f else 0)*
      C.D.assemble C.F β t M a := by
  apply C.transfer_eq
  intro K
  apply (J.first f hf K).trans
  apply C.audit_eq
  intro a ha
  rw [show C.key a = K from C.D.lot_stub C.F ha]

end Delivery

end City

end

end BH

end

/-!
## Second moments for moving a marked tag with a spatial weight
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

def adjust (K : C.Keys) (a : C.Book) (i : Fin N) (θ : Site L → ℝ) :=
  (C.D.exhibit C.F K).adjustment (C.D.chamber C.F K) i a θ

def discount (θ : Site L → ℝ) (x : Cell m) (a : C.Book) :=
  (∑ i ∈ C.pool (C.key a) x, C.adjust (C.key a) a i θ) /
    (C.pool (C.key a) x).card

theorem discount_nn {θ : Site L → ℝ} (h : ∀ y, 0 ≤ θ y) (x : Cell m) (a : C.Book) :
    0 ≤ C.discount θ x a :=
  div_nonneg (sum_nonneg fun _ _ => Port.adjust_nn _ _ _ _ h) (Nat.cast_nonneg _)

theorem discount_one (x : Cell m) (a : C.Book) :
    C.discount (fun _ => 1) x a ≤ 1 := by
  let J := C.pool (C.key a) x
  have he := sum_le_sum (s := J) fun i _ => (C.D.exhibit C.F (C.key a)).adjust_all
    (C.D.chamber C.F (C.key a)) i a
  rw [sum_const,nsmul_eq_mul,mul_one] at he
  exact div_le_one_of_le₀ he (Nat.cast_nonneg _)

theorem discounts {θ φ : Site L → ℝ} (h : ∀ y, θ y + φ y = 1) (x : Cell m) (a : C.Book) :
    C.discount θ x a + C.discount φ x a ≤ 1 := by
  apply le_trans _ (C.discount_one x a)
  simp only [discount,← add_div,← sum_add_distrib,adjust,← Port.adjust_add,h,le_refl]

theorem discount_ok {θ : Site L → ℝ} (h : ∀ y, 0 ≤ θ y ∧ θ y ≤ 1) :
    C.Allow (C.discount θ) := by
  intro x a
  refine ⟨C.discount_nn (fun y => (h y).1) x a,?_⟩
  have hv := C.discounts (θ := θ) (φ := fun y => 1-θ y) (fun _ => add_sub_cancel _ _) x a
  exact (le_add_of_nonneg_right (C.discount_nn (fun y => sub_nonneg.mpr (h y).2) _ _)).trans hv

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable {C} {x : Cell m} {K : C.Keys} {a : C.Book}

namespace Delivery

variable (J : C.Delivery x)

variable (R : C.Delivery x)

def pairWeight (θ : Site L → ℝ) (a : C.Book) :=
  C.chanceTag * ∑ i, θ (C.F.inspect a i) * J.pay a i * R.pay a i

def pairQuote (θ : Site L → ℝ) (a : C.Book) :=
  if J.available (C.key a) ∧ R.available (C.key a) then
    C.discount θ x a * C.baseCost x a *
      C.table.expense (C.key a) (home x) (J.edges (C.key a)) (R.edges (C.key a)) a
  else 0

theorem twin_cost (ha : 0 < C.D.lot C.F K a) (hJ : J.available K) (hR : R.available K)
    (θ : Site L → ℝ) :
    J.pairQuote R θ a = (C.chanceTag*(C.worth x K)^2) *
      ∑ i ∈ C.pool K x, C.adjust K a i θ *
        C.table.expense K (home x) (J.edges K) (R.edges K) a := by
  have he := C.pool_large (J.free _ hJ)
  rw [pairQuote,discount,baseCost,claimCost,C.tokens_eq ha,show C.key a = K from C.D.lot_stub C.F ha,
    ite_eq_left ⟨hJ,hR⟩,max_eq_left he.le,worth,← sum_mul]
  ring

theorem twin_value (ha : 0 < C.D.lot C.F K a) (hJ : J.available K) (hR : R.available K)
    (θ : Site L → ℝ) :
    J.pairWeight R θ a = (C.chanceTag*(C.worth x K)^2) *
      ∑ i ∈ C.pool K x, θ (C.F.inspect a i) *
        C.table.charge K ((J.cable K).tip (J.reaches K hJ)) i a *
        C.table.charge K ((R.cable K).tip (R.reaches K hR)) i a := by
  rw [pairWeight,mul_assoc,← sum_subset (subset_univ (C.pool K x)) (by
    intro i _ hi
    rw [J.pay_marked hJ ha,ite_eq_right hi,mul_zero,zero_mul])]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [J.pay_marked hJ ha,R.pay_marked hR ha,ite_eq_left hi,ite_eq_left hi]
  ring

end Delivery

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable {C} {x : Cell m} {K : C.Keys} {a : C.Book}

namespace Delivery

variable (J : C.Delivery x)

variable (R : C.Delivery x)

theorem pair_payment {θ : Site L → ℝ} (ht : ∀ y, 0 ≤ θ y) :
    C.paid (J.pairWeight R θ) ≤ C.paid (J.pairQuote R θ) := by
  apply C.paid_le
  intro K
  by_cases hk : J.available K ∧ R.available K
  · obtain ⟨hJ,hR⟩ := hk
    rw [C.audit_eq fun _ ha => J.twin_value R ha hJ hR θ,
      C.audit_eq fun _ ha => J.twin_cost R ha hJ hR θ]
    simp only [audit,ledger_smul,ledger_sum]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg C.tag_pos.le (sq_nonneg _))
    exact sum_le_sum fun i hi => C.table.charge_two
      ((J.cable K).tip (J.reaches K hJ)) ((R.cable K).tip (R.reaches K hR))
      (J.stock _ hJ) (R.stock _ hR) (J.crowded _) (R.crowded _)
      (J.excludes _) (R.excludes _) (C.pool_mem.mp hi) θ ht
  apply C.supported
  intro a ha
  rw [pairQuote,show C.key a = K from C.D.lot_stub C.F ha,ite_eq_right hk]
  by_cases hJ : J.available K
  · have hR := fun hR => hk ⟨hJ,hR⟩
    simp [pairWeight,R.pay_off hR ha]
  simp [pairWeight,J.pay_off hJ ha]

theorem quote_nn {θ : Site L → ℝ} (ht : ∀ y, 0 ≤ θ y) (a : C.Book) :
    0 ≤ J.pairQuote R θ a :=
  ite_nonneg (mul_nonneg (mul_nonneg (C.discount_nn ht _ _) (C.base_nn _ _))
    (mul_nonneg (by norm_num) (Real.exp_pos _).le)) le_rfl

end Delivery

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable {ι : Type} [Fintype ι]

theorem paid_scale (r : ℝ) (f : C.Book → ℝ) :
    C.paid (fun a => r*f a) = r*C.paid f := by
  simp only [paid,mul_assoc,← mul_sum]

theorem paid_add (f k : C.Book → ℝ) :
    C.paid (fun a => f a + k a) = C.paid f + C.paid k := by
  simp only [paid,add_mul,sum_add_distrib]

theorem paid_sum {ι : Type} (I : Finset ι) (f : ι → C.Book → ℝ) :
    C.paid (fun a => ∑ i ∈ I, f i a) = ∑ i ∈ I, C.paid (f i) := by
  simp only [paid,sum_mul]
  rw [sum_comm]

theorem paid_uniform (f : ι → C.Book → ℝ) :
    C.paid (fun a => uniform fun z => f z a) = uniform (fun z => C.paid (f z)) := by
  simp only [uniform_def,div_eq_inv_mul,C.paid_scale,C.paid_sum]

theorem paid_mono {f k : C.Book → ℝ} (h : ∀ a, f a ≤ k a) :
    C.paid f ≤ C.paid k := sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h a) (C.cert.nonneg _)

def squares (θ : Site L → ℝ) (W : C.Pay) (a : C.Book) :=
  C.chanceTag * ∑ i, θ (C.F.inspect a i) * W a i ^ 2

def blend {x : Cell m} (J : ι → C.Delivery x) (c : ℝ) (a : C.Book) (i : Fin N) :=
  c * uniform (fun r => (J r).pay a i)

theorem blend_pays {x : Cell m} (J : ι → C.Delivery x) (c : ℝ) :
    C.paid (fun a => ∑ i, C.blend J c a i) =
    c * uniform (fun r => C.paid (fun a =>
      lit ((J r).available (C.key a))*C.weightAt x)) := by
  simp only [blend,← mul_sum,← uniform_sum,C.paid_scale,C.paid_uniform,Delivery.mass]

theorem blend_owned {x : Cell m} (J : ι → C.Delivery x) (c : ℝ) :
    C.Owned (C.blend J c) x := by
  intro a i hi
  by_contra h
  have hz (r) : (J r).pay a i = 0 := not_ne_iff.mp fun h' => h ((J r).owned a i h')
  exact hi (by simp [blend,hz,uniform_def])

theorem blend_nn {x : Cell m} (J : ι → C.Delivery x) {c : ℝ} (hc : 0 ≤ c)
    (a : C.Book) (i : Fin N) : 0 ≤ C.blend J c a i :=
  mul_nonneg hc (uniform_nonneg fun r => (J r).pay_nn _ _)

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable {ι : Type} [Fintype ι] {x : Cell m}

theorem blend_pair (J : ι → C.Delivery x) (c : ℝ) (θ : Site L → ℝ) (a : C.Book) :
    C.squares θ (C.blend J c) a =
    c^2 * uniform (fun r => uniform fun q => (J r).pairWeight (J q) θ a) := by
  simp only [squares,blend,Delivery.pairWeight,uniform_scale,uniform_sum]
  rw [mul_left_comm (c^2),mul_sum]
  conv_rhs => rhs;rw [mul_sum]
  rw [← mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [uniform_scale,uniform_mul]
  ring

theorem blend_bound (J : ι → C.Delivery x) (c : ℝ) {θ : Site L → ℝ}
    (ht : ∀ y, 0 ≤ θ y) :
    C.paid (C.squares θ (C.blend J c)) ≤ C.paid (fun a =>
      c^2 * uniform fun r => uniform fun q => (J r).pairQuote (J q) θ a) := by
  have he : C.squares θ (C.blend J c) = fun a =>
      c^2 * uniform fun r => uniform fun q => (J r).pairWeight (J q) θ a :=
    funext fun a => C.blend_pair J c θ a
  simp only [he,C.paid_scale,C.paid_uniform]
  exact mul_le_mul_of_nonneg_left (uniform_mono fun r => uniform_mono fun q =>
    (J r).pair_payment (J q) ht) (sq_nonneg _)

end City

end

end BH

end

/-!
## Transport between ordered endpoints with shared path data
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

open Sway Road

structure Crossing {m : ℕ} (v : Cell m) where
  σ : Equiv.Perm Axis
  d : ℕ
  p : Floor m
  atEnd : Bool → Cell m
  pos : 0 < d
  small : d ≤ m/2
  width : ∀ a, (p a).valMinAbs.natAbs ≤ d
  between : atEnd true - atEnd false = v
  oneEnd : ∀ s, atEnd s = 0 ∨ atEnd s = put σ d p

namespace Crossing

variable {m : ℕ} [NeZero m] {v : Cell m}

theorem exists_of (hv : v ≠ 0) : Nonempty (Crossing v) := by
  obtain ⟨σ,d,p,hd,hs,hp,h⟩ := direction hv
  rcases h with h|h
  · exact ⟨⟨σ,d,p,(fun s => if s then v else 0),hd,hs,hp,by simp,
      by intro s;cases s <;> simp [h]⟩⟩
  exact ⟨⟨σ,d,p,(fun s => if s then 0 else -v),hd,hs,hp,by simp,
    by intro s;cases s <;> simp [h]⟩⟩

def choose (hv : v ≠ 0) : Crossing v := Classical.choice (exists_of hv)

variable (U : Crossing v)

def path := outward U.σ U.p U.small

def turn (y : Cell m) (Y : Sway.Draw U.d) :=
  Road.slide U.σ y (U.path.R Y 0)

def levels (y : Cell m) := slideSet U.σ y (spanAt 0 U.d)

def origin (y : Cell m) := axis U.σ y

def last (y : Cell m) := U.origin y + U.d

omit [NeZero m] in
theorem form (y : Cell m) : U.levels y = spanAt (U.origin y) U.d := slide_span _ _ _

omit [NeZero m] in
theorem begins (y : Cell m) : U.origin y ∈ U.levels y := by
  rw [U.form]
  exact mem_image.mpr ⟨0,mem_range.mpr U.pos,by simp⟩

theorem speed (y : Cell m) (Y : Sway.Draw U.d) : Speed (U.turn y Y) 2 2 :=
  slide_speed _ _ (U.path.slow _ _)

omit [NeZero m] in
theorem consistent (x : Cell m) :
    x-U.atEnd false = (v+x)-U.atEnd true := by
  exact (show x-U.atEnd false = U.atEnd true-U.atEnd false + x-U.atEnd true by abel).trans
    (congrArg (fun u => u+x-U.atEnd true) U.between)

end Crossing

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable {v : Cell m} (U : Crossing v)

def gated (y : Cell m) (Y : Sway.Draw U.d) (K : C.Keys) :=
  C.openAt (C.anchors (U.origin y) (U.last y)) K U.σ (U.turn y Y)

def crossingTrack (y : Cell m) (Y : Sway.Draw U.d) (K : C.Keys) :=
  C.reroute K U.σ (U.turn y Y)

def gateTown (y : Cell m) (Y : Sway.Draw U.d) (K : C.Keys) :=
  town U.σ (C.crossingTrack U y Y K) (U.origin y)

def gateEdges (y : Cell m) (Y : Sway.Draw U.d) (K : C.Keys) :=
  C.route K U.σ (U.levels y) (U.turn y Y)

def gateCable (y : Cell m) (Y : Sway.Draw U.d) (K : C.Keys) :
    C.D.Cable (C.gateEdges U y Y K) (home (C.gateTown U y Y K)) :=
  Classical.choice (has_cable C.P U.σ (C.crossingTrack U y Y K) (U.begins y))

theorem gates_rare (y : Cell m) (Y : Sway.Draw U.d) :
    C.cert.reports.prob (fun a => ¬C.gated U y Y (C.key a)) ≤ 1/10^32 :=
  C.rarely U.σ _ (U.speed _ Y) _ (C.anchors_size _ _)

variable {U} {y : Cell m} {Y : Sway.Draw U.d} {K : C.Keys}

theorem gate_ends (he : C.gated U y Y K) :
    C.gateTown U y Y K = y ∧
      town U.σ (C.crossingTrack U y Y K) (U.last y) = put U.σ U.d U.p+y := by
  obtain ⟨hl,hr⟩ := C.endpoints (show C.openAt (C.anchors (U.origin y) (U.last y)) K
    U.σ (U.turn y Y) from he)
  obtain ⟨hx,hp⟩ := outward_ends (σ := U.σ) U.p U.small U.width Y
  have h₁ : U.turn y Y (U.origin y) = side U.σ y := by
    unfold Crossing.turn Crossing.origin Crossing.path
    rw [Road.slide,sub_self,hx,zero_add]
  have h₂ : U.turn y Y (U.last y) = U.p+side U.σ y := by
    unfold Crossing.turn Crossing.last Crossing.origin Crossing.path
    rw [add_comm,slide_eval,hp]
  rw [gateTown,crossingTrack,town,town,hl,hr,h₁,h₂,Crossing.last,Crossing.origin,
    put_side,add_comm (axis U.σ y),put_add,put_side]
  exact ⟨rfl,rfl⟩

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable {v : Cell m} (U : Crossing v)

theorem gate_at (s : Bool) (x : Cell m) {Y : Sway.Draw U.d} {K : C.Keys}
    (he : C.gated U (x-U.atEnd s) Y K) :
    C.D.Path (C.gateEdges U (x-U.atEnd s) Y K)
      (home (C.gateTown U (x-U.atEnd s) Y K)) (home x) ∧
    ¬C.D.depleted C.F K (home x) := by
  let y := x-U.atEnd s
  let R := C.crossingTrack U y Y K
  have hh : x = town U.σ R (U.origin y) ∨ x = town U.σ R (U.last y) := by
    have hv : U.atEnd s + y = x := add_sub_cancel _ _
    rcases U.oneEnd s with hs|hs
    · rw [hs,zero_add] at hv
      exact Or.inl (hv.symm.trans (C.gate_ends he).1.symm)
    rw [hs] at hv
    exact Or.inr (hv.symm.trans (C.gate_ends he).2.symm)
  have ho : C.openAt (C.anchors (U.origin y) (U.last y)) K U.σ (U.turn y Y) := he
  have hf (t) : ¬ C.D.depleted C.F K (home (town U.σ R t)) := ho.at_town t
  have ht : C.D.Path (C.gateEdges U y Y K) (home (town U.σ R (U.origin y)))
      (home (town U.σ R (U.last y))) := by
    unfold gateEdges
    rw [U.form]
    exact open_path C.P U.σ R _ _
  have hx : C.D.Path (C.gateEdges U y Y K) (home (town U.σ R (U.origin y)))
      (home (town U.σ R (U.origin y))) := fun _ _ h => h
  rcases hh with hz|hz
  · conv_rhs at hx => rw [← hz]
    exact ⟨hx,by rw [hz];exact hf _⟩
  rw [← hz] at ht
  exact ⟨ht,by rw [hz];exact hf _⟩

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable {v : Cell m} (U : Crossing v)

def parcel (s : Bool) (x : Cell m) (Y : Sway.Draw U.d) : C.Delivery x where
  available := C.gated U (x-U.atEnd s) Y
  edges := C.gateEdges U (x-U.atEnd s) Y
  root := C.gateTown U (x-U.atEnd s) Y
  cable := C.gateCable U (x-U.atEnd s) Y
  reaches _ he := (C.gate_at U s x he).1
  stock K he := openAt.supplied (C := C) (K := K) (σ := U.σ) (R := U.turn (x-U.atEnd s) Y)
    (G := C.anchors (U.origin _) (U.last _)) he (U.speed _ _) _
  crowded _ := C.slender _ _ _ (U.speed _ _)
  excludes _ := no_home _
  free _ he := (C.gate_at U s x he).2

def dispatch (s : Bool) (x : Cell m) := C.blend (C.parcel U s x) 1

theorem both_ok {x : Cell m} {s : Bool} {Y Z : Sway.Draw U.d} {a : C.Book}
    (hY : (C.parcel U s x Y).available (C.key a))
    (hZ : (C.parcel U s x Z).available (C.key a)) :
    C.ok ((U.path.dual Y Z).roll (x-U.atEnd s)) a := by
  have h₁ (W : Sway.Draw U.d) (h : (C.parcel U s x W).available (C.key a)) :
      C.openAt ∅ (C.key a) U.σ (U.turn (x-U.atEnd s) W) := ⟨h.1,by simp⟩
  intro r
  cases r
  · exact h₁ Y hY
  exact h₁ Z hZ

theorem paired_price (s : Bool) (x : Cell m) (Y Z : Sway.Draw U.d) (a : C.Book) :
    (C.parcel U s x Y).pairQuote (C.parcel U s x Z) (fun _ => 1) a ≤
    C.baseCost x a * C.wager ((U.path.dual Y Z).roll (x-U.atEnd s)) x a := by
  unfold Delivery.pairQuote
  split
  next he =>
    rw [wager,ite_eq_left (C.both_ok U he.1 he.2)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (C.base_nn x a)
      (C.discount_one x a)) (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  exact mul_nonneg (C.base_nn _ _) (C.wager_nn _ _ _)

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

theorem paid_event (E : C.Book → Prop) (w : ℝ) :
    C.paid (fun a => lit (E a)*w) = C.cert.reports.prob E * w * C.D.reportZ C.F N β := by
  rw [Law.prob,← Law.mul,C.cert.avg,div_mul_cancel₀ _ C.cert.pos.ne']
  rfl

theorem paid_lower {E : C.Book → Prop} {r : ℝ}
    (hE : r ≤ C.cert.reports.prob E) {w : ℝ} (hw : 0 ≤ w) :
    r * w * ((1-1/10^8)*sectorZ L N g β) ≤ C.paid (fun a => lit (E a)*w) := by
  rw [C.paid_event]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hE hw) C.cert.lb
    (mul_nonneg (by norm_num) (sector_pos _ _ _ _).le)
    (mul_nonneg (C.cert.reports.prob_nn _) hw)

theorem complement {E : C.Book → Prop} (h : C.cert.reports.prob (fun a => ¬ E a) ≤ 1/10^32) :
    1-1/10^32 ≤ C.cert.reports.prob E := by
  have he : C.cert.reports.prob E + C.cert.reports.prob (fun a => ¬ E a) = 1 := by
    rw [Law.prob,Law.prob,← Law.add]
    convert C.cert.reports.const 1 using 2
    ext a
    by_cases ha : E a <;> simp [ha]
  linarith only [he,h]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable {v : Cell m} (U : Crossing v)

theorem order_mass (s : Bool) (x : Cell m) :
    (1-1/10^7) * C.weightAt x * sectorZ L N g β ≤
      C.paid (fun a => ∑ i, C.dispatch U s x a i) := by
  rw [dispatch,C.blend_pays,one_mul]
  apply le_trans (uniform_const (Sway.Draw U.d) _).ge
  apply uniform_mono
  intro Y
  apply le_trans _ (C.paid_lower (C.complement (C.gates_rare U (x-U.atEnd s) Y))
    (C.wt_pos x).le)
  linarith only [mul_pos (C.wt_pos x) (sector_pos L N g β)]

theorem order_cost (s : Bool) :
    ∑ x, C.paid (C.squares (fun _ => 1) (C.dispatch U s x)) ≤ 1049/1000*C.total := by
  apply le_trans _ (C.plain_pair U.path (U.atEnd s))
  apply sum_le_sum
  intro x _
  apply (C.blend_bound (C.parcel U s x) 1 (fun _ => zero_le_one)).trans
  apply C.paid_mono
  intro a
  rw [one_pow,one_mul]
  exact uniform_mono fun Y => uniform_mono fun Z => C.paired_price U s x Y Z a

def order (v : Cell m) (s : Bool) (x : Cell m) : C.Pay :=
  if hv : v ≠ 0 then C.dispatch (Crossing.choose hv) s x else fun _ _ => 0

theorem order_owned (s : Bool) (x : Cell m) : C.Owned (C.order v s x) x := by
  unfold order
  split
  · exact C.blend_owned _ _
  exact fun _ _ h => (h rfl).elim

theorem order_spent (v : Cell m) (s : Bool) :
    ∑ x, C.paid (C.squares (fun _ => 1) (C.order v s x)) ≤ 1049/1000*C.total := by
  by_cases hv : v ≠ 0
  · simpa only [order,dite_eq_left hv] using C.order_cost (Crossing.choose hv) s
  simpa [order,hv,squares,paid] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 1049/1000)
    C.total_pos.le)

end City

end

end BH

end

/-!
## Uniform replacement-site experiment and its projected cost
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

theorem tile_partition (f : Site L → ℝ) :
    ∑ z, f z = ∑ x, ∑ z ∈ P.tiles x, f z := by
  apply (sum_fiberwise univ P.atCell f).symm.trans
  apply sum_congr rfl
  intro x _
  have ht : univ.filter (fun z => P.atCell z = x) = P.tiles x := by
    ext z; simp only [mem_filter,mem_univ,true_and,P.mem_tiles]
  rw [ht]

theorem tile_size (x : Cell m) :
    (Fintype.card (Cell m):ℝ)*(P.tiles x).card ≤ 10025/10000*volume L := by
  have he := sum_le_sum (s := univ) fun y => fun _ => P.area_ratio x y
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at he
  have hv : ∑ y, ((P.tiles y).card:ℝ) = volume L := P.district.region_sum
  rwa [hv] at he

theorem uniform_tiles (f : Cell m → ℝ) (hf : ∀ x, 0 ≤ f x) :
    uniform (fun z => f (P.atCell z)) ≤ 10025/10000 * uniform f := by
  rw [uniform_def,P.tile_partition,uniform_def,← mul_div_assoc]
  apply (div_le_div_iff₀ (volume_pos L) (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  simp only [mul_sum,sum_mul]
  apply sum_le_sum
  intro x _
  have he : (∑ z ∈ P.tiles x, f (P.atCell z)) = (P.tiles x).card * f x := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun z hz => congrArg _ (P.mem_tiles.mp hz)
  rw [← sum_mul,he]
  change _ ≤ 10025/10000*f x*volume L
  linarith only [mul_le_mul_of_nonneg_right (P.tile_size x) (hf x)]

include P in
theorem count_cells : (10:ℝ)^9 ≤ Fintype.card (Cell m) := by
  rw [Fintype.card_fun,ZMod.card,show Fintype.card Axis = 3 from rfl]
  exact_mod_cast le_trans (show (10:ℕ)^9 ≤ 3200^3 by decide) (Nat.pow_le_pow_left P.size _)

end Mesh

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

theorem weight_small (x : Cell m) : C.weightAt x ≤ (N:ℝ)/10^7 := by
  have he : (Fintype.card (Cell m):ℝ)*C.normCount ≤ N :=
    C.P.district.budget_size C.cert.scale
  linarith only [he,(C.wt_range x).2,mul_le_mul_of_nonneg_right C.P.count_cells
    C.norm_pos.le,C.norm_pos]

def together (J : Cell m → C.Pay) : C.Pay := fun a i => ∑ x, J x a i

theorem together_tag (J : Cell m → C.Pay) :
    tagAvg C.D C.F β (C.together J) = ∑ x, C.paid (fun a => ∑ i, J x a i) := by
  rw [← C.paid_sum]
  exact sum_congr rfl fun a _ => congrArg (· * C.D.archive C.F β a) sum_comm

theorem together_self {J : Cell m → C.Pay} (h : ∀ x, C.Owned (J x) x) :
    C.P.district.OnlySelf C.F home (C.together J) := by
  intro a i he
  exact sum_eq_zero fun x _ => Classical.by_contradiction fun hh => (h x a i hh).2 he

theorem together_unique {J : Cell m → C.Pay} (h : ∀ x, C.Owned (J x) x)
    (a : C.Book) (i : Fin N) :
    (C.together J a i)^2 = ∑ x, (J x a i)^2 := by
  have he (x : Cell m) (hx : x ≠ C.resident a i) : J x a i = 0 :=
    Classical.by_contradiction fun hn => hx (h x a i hn).1.symm
  rw [together,sum_eq_single_of_mem _ (mem_univ (C.resident a i)) (fun x _ => he x),
    sum_eq_single_of_mem _ (mem_univ (C.resident a i)) (fun x _ hx => by rw [he x hx];simp)]

theorem together_cost {J : Cell m → C.Pay} (h : ∀ x, C.Owned (J x) x) :
    C.chanceTag * tagAvg C.D C.F β (fun a i => (C.together J a i)^2) =
      ∑ x, C.paid (C.squares (fun _ => 1) (J x)) := by
  rw [show (fun a i => C.together J a i ^ 2) =
    C.together (fun x a i => J x a i ^ 2) by ext a i;exact C.together_unique h a i]
  rw [C.together_tag,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← C.paid_scale]
  exact congrArg C.paid (by ext a;simp only [squares,one_mul])

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

def towards (s : Bool) (x y : Cell m) := if s then x-y else y-x

omit [NeZero m] in
theorem towards_ne (s : Bool) {x y : Cell m} (h : x ≠ y) : towards s x y ≠ 0 := by
  cases s
  · exact sub_ne_zero.mpr h.symm
  exact sub_ne_zero.mpr h

theorem towards_sum (s : Bool) (x : Cell m) (f : Cell m → ℝ) :
    ∑ y, f (towards s x y) = ∑ v, f v := by
  cases s
  · exact (Equiv.subRight x).sum_comp f
  exact (Equiv.subLeft x).sum_comp f

def supply (s : Bool) (y : Cell m) : C.Pay :=
  C.together fun x => C.order (towards s x y) s x

def fresh (e : Bool × Site L) : C.Pay := C.supply e.1 (C.P.atCell e.2)

theorem fresh_self (e : Bool × Site L) :
    C.P.district.OnlySelf C.F home (C.fresh e) :=
  C.together_self fun _ => C.order_owned _ _

theorem fresh_lower (e : Bool × Site L) :
    9999/10000*C.total ≤ tagAvg C.D C.F β (C.fresh e) := by
  let y := C.P.atCell e.2
  rw [fresh,supply,C.together_tag]
  have he : ∑ x ∈ univ.erase y, C.weightAt x = N - C.weightAt y := by
    rw [sum_erase_eq_sub (mem_univ _),C.wt_sum]
  rw [← add_sum_erase _ _ (mem_univ y)]
  have ht : 0 ≤ C.paid (fun a => ∑ i, C.order (towards e.1 y y) e.1 y a i) := by
    have hh : towards e.1 y y = 0 := by simp [towards]
    simp [hh,order,paid]
  apply le_trans _ (le_add_of_nonneg_left ht)
  have hh : (∑ x ∈ univ.erase y, (1-1/10^7)*C.weightAt x*sectorZ L N g β) ≤
      ∑ x ∈ univ.erase y, C.paid (fun a => ∑ i, C.order (towards e.1 x y) e.1 x a i) := by
    apply sum_le_sum
    intro x hx
    simp only [order,dite_eq_left (towards_ne e.1 (mem_erase.mp hx).1)]
    exact C.order_mass _ _ _
  rw [← sum_mul,← mul_sum,he] at hh
  apply le_trans _ hh
  · unfold total
    linarith only [mul_le_mul_of_nonneg_right (C.weight_small y) (sector_pos L N g β).le,
      mul_pos (show (0:ℝ) < N by exact_mod_cast C.cert.scale.number) (sector_pos L N g β)]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

def costOf (W : C.Pay) := C.chanceTag*tagAvg C.D C.F β (fun a i => W a i ^ 2)

theorem costOf_nn (W : C.Pay) : 0 ≤ C.costOf W :=
  mul_nonneg C.tag_pos.le (sum_nonneg fun _ _ => mul_nonneg
    (sum_nonneg fun _ _ => sq_nonneg _) (C.cert.nonneg _))

theorem supply_bound (s : Bool) :
    uniform (fun y => C.costOf (C.supply s y)) ≤ 1049/1000*C.total := by
  let f (v x : Cell m) := C.paid (C.squares (fun _ => 1) (C.order v s x))
  have he (y : Cell m) : C.costOf (C.supply s y) =
      ∑ x, f (towards s x y) x :=
    C.together_cost fun x => C.order_owned s x
  have hh : (∑ y, C.costOf (C.supply s y)) = ∑ v, ∑ x, f v x := by
    simp only [he]
    rw [sum_comm,sum_comm (f := f)]
    exact sum_congr rfl fun x _ => towards_sum s x (fun v => f v x)
  rw [uniform_def,hh]
  exact (uniform_mono (fun v => C.order_spent v s)).trans_eq (uniform_const _ _)

theorem fresh_cost : C.chanceTag * uniform (fun e : Bool × Site L =>
    tagAvg C.D C.F β (fun a i => C.fresh e a i ^ 2)) ≤ (1+53/1000)*C.total := by
  rw [← uniform_scale,uniform_product]
  apply le_trans _ (uniform_const Bool _).le
  apply uniform_mono
  intro s
  apply (C.P.uniform_tiles (fun y => C.costOf (C.supply s y))
    (fun _ => C.costOf_nn _)).trans
  apply (mul_le_mul_of_nonneg_left (C.supply_bound s) (by norm_num : (0:ℝ) ≤ 10025/10000)).trans
  linarith only [C.total_pos]

theorem fresh_second {t : ℝ} (ht : C.D.Stable C.F N β t) :
    uniform (fun e : Bool × Site L =>
      second g β t (face C.D C.F β t (C.fresh e))) ≤ 1202/1000*C.total := by
  have h₁ := (uniform_const (Bool × Site L) _).ge.trans (uniform_mono C.fresh_lower)
  apply (C.P.principal.mean_price ht C.range_ok C.fresh C.fresh_self
    (by norm_num : (0:ℝ) ≤ 53/1000) h₁ C.fresh_cost).trans
  exact mul_le_mul_of_nonneg_right (by norm_num) C.total_pos.le

end City

end

end BH

end

/-!
## The uniform tag replacement pairs opposite endpoints exactly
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

theorem _root_.BH.Law.avg_eq_zero {Ω : Type} [Fintype Ω] {A : Law Ω} {u : Ω → ℝ}
    (h : ∀ x, 0 < A.pm x → u x = 0) : A.avg u = 0 :=
  (A.congr (k := fun _ => 0) h).trans (A.const _)

theorem _root_.BH.Law.cancel_avg {Ω : Type} [Fintype Ω] {A : Law Ω} {u v : Ω → ℝ}
    (h : ∀ x, 0 < A.pm x → u x+v x = 0) : A.avg u + A.avg v = 0 :=
  (A.add u v).symm.trans (Law.avg_eq_zero h)

def readAt {S : Finset (Post m)} {v : Cell m} (K : C.Keys)
    (P : C.D.Cable S (home v)) (a : C.Book) (x : Site L) (f : Fin N → BH.Field L N) :=
  C.table.reception K P (C.F.inspect a) x f

theorem read_swap {S : Finset (Post m)} {v : Cell m} (K : C.Keys)
    (P : C.D.Cable S (home v)) (a : C.Book) (x z : Site L)
    (f : Site L → Fin N → BH.Field L N)
    (hf : ∀ z i Y, f z i Y + f (Y i) i (Function.update Y i z) = 0) :
    C.readAt K P a x (f z) + C.readAt K P a z (f x) = 0 := by
  unfold readAt Table.reception
  refine @Law.cancel_avg (Post m → Fin N) (@Pi.instFintype _ _ (fun _ _ => propDecidable _) _ _) _ _ _ ?_
  intro p _
  unfold Cable.common seated Law.chair Law.tally
  refine @Law.cancel_avg (Labels L N) (@Pi.instFintype _ _ (fun _ _ => propDecidable _) _ _) _ _ _ ?_
  intro X _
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
  exact (show f z i (Y x) + f x i (Y z) = 0 by simpa only [he,hu] using hf z i (Y x))

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

variable {C} {x : Cell m} {K : C.Keys} {a : C.Book}

namespace Delivery

variable (J : C.Delivery x)

theorem result_eq (K : C.Keys) (a : C.Book) (f : Fin N → BH.Field L N) :
    J.result K a f = rho L N * ∑ y ∈ C.P.tiles x, C.readAt K (J.cable K) a y f := by
  rw [result,areaLaw,Law.flat_avg]
  have hn : ((C.P.tiles x).card:ℝ) ≠ 0 := by
    intro hn
    have he : 0 < ((C.P.tiles x).card:ℝ)*rho L N := C.wt_pos x
    simp [hn] at he
  change ((C.P.tiles x).card:ℝ)*rho L N *
    ((∑ y ∈ C.P.tiles x, C.readAt K (J.cable K) a y f) / (C.P.tiles x).card) = _
  field_simp

end Delivery

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

def evaluate (t : ℝ) (M : Fock L N) (W : C.Pay) (f : Fin N → BH.Field L N) :=
  ∑ a : C.Book, (∑ i, W a i*f i (C.F.inspect a))*C.D.assemble C.F β t M a

variable (t : ℝ) (M : Fock L N)

theorem evaluate_face (W : C.Pay) (f : Fin N → BH.Field L N) :
    ∑ Y, ∑ i, face C.D C.F β t W M Y i * f i Y = C.evaluate t M W f := by
  unfold face evaluate
  simp only [sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [visible,mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq,mem_univ,ite_true]
  ring

theorem evaluate_all (W : C.Pay) :
    ∑ M, ∑ Y, ∑ i, face C.D C.F β t W M Y i = tagAvg C.D C.F β W := by
  have he (M : Fock L N) := C.evaluate_face t M W (fun _ _ => 1)
  simp only [mul_one,evaluate] at he
  simp only [he]
  rw [sum_comm]
  simp only [← mul_sum,archive_eq,tagAvg]

theorem evaluate_together (J : Cell m → C.Pay) (f : Fin N → BH.Field L N) :
    C.evaluate t M (C.together J) f = ∑ x, C.evaluate t M (J x) f := by
  rw [evaluate]
  conv_rhs => unfold evaluate;rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [together,sum_mul]
  rw [sum_comm]

theorem evaluate_blend {ι : Type} [Fintype ι] {x : Cell m}
    (J : ι → C.Delivery x) (c : ℝ) (f : Fin N → BH.Field L N) :
    C.evaluate t M (C.blend J c) f =
      c * uniform (fun u => C.evaluate t M (J u).pay f) := by
  simp only [evaluate,blend,uniform_sum,uniform_mul,mul_sum,sum_mul,mul_assoc]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (t : ℝ) (M : Fock L N) (f : Site L → Fin N → BH.Field L N)
  (hf : ∀ z i j Y, f z i Y = f z j (Y ∘ Equiv.swap i j))
  (ha : ∀ z i Y, f z i Y + f (Y i) i (Function.update Y i z) = 0)

def atTile (W : C.Pay) (y : Cell m) := ∑ z ∈ C.P.tiles y, C.evaluate t M W (f z)

include hf in
theorem tilePrice {x : Cell m} (J : C.Delivery x) (y : Cell m) :
    C.atTile t M f J.pay y =
      ∑ a : C.Book, (if J.available (C.key a) then rho L N *
        ∑ z ∈ C.P.tiles y, ∑ w ∈ C.P.tiles x, C.readAt (C.key a) (J.cable (C.key a)) a w (f z)
        else 0) * C.D.assemble C.F β t M a := by
  unfold atTile evaluate
  simp only [fun z => J.first_real t M (f z) (hf z)]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases hk : J.available (C.key a)
  · simp only [ite_eq_left hk,Delivery.result_eq,← sum_mul,← mul_sum]
  simp [hk]

def gateR {v : Cell m} (U : Crossing v) (Y : Sway.Draw U.d) (r x y : Cell m)
    (a : C.Book) :=
  if C.gated U r Y (C.key a) then rho L N *
    ∑ z ∈ C.P.tiles y, ∑ w ∈ C.P.tiles x,
      C.readAt (C.key a) (C.gateCable U r Y (C.key a)) a w (f z)
  else 0

include hf ha in
theorem two_tiles {v : Cell m} (U : Crossing v) (x : Cell m) (Y : Sway.Draw U.d) :
    C.atTile t M f (C.parcel U false x Y).pay (v+x) +
    C.atTile t M f (C.parcel U true (v+x) Y).pay x = 0 := by
  rw [C.tilePrice t M f hf,C.tilePrice t M f hf,← sum_add_distrib]
  apply sum_eq_zero
  intro a _
  rw [← add_mul]
  apply mul_eq_zero_of_left
  change C.gateR f U Y (x-U.atEnd false) x (v+x) a +
    C.gateR f U Y (v+x-U.atEnd true) (v+x) x a = 0
  rw [U.consistent]
  unfold gateR
  by_cases hk : C.gated U (v+x-U.atEnd true) Y (C.key a)
  · simp only [ite_eq_left hk]
    rw [← mul_add]
    apply mul_eq_zero_of_right
    rw [sum_comm,← sum_add_distrib]
    apply sum_eq_zero
    intro w _
    rw [← sum_add_distrib]
    exact sum_eq_zero fun z _ => C.read_swap _ _ _ w z f ha
  simp [hk]

end City

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

variable (t : ℝ) (M : Fock L N) (f : Site L → Fin N → BH.Field L N)
  (hf : ∀ z i j Y, f z i Y = f z j (Y ∘ Equiv.swap i j))
  (ha : ∀ z i Y, f z i Y + f (Y i) i (Function.update Y i z) = 0)

include hf ha in
theorem order_swap (x y : Cell m) :
    C.atTile t M f (C.order (y-x) false x) y +
    C.atTile t M f (C.order (y-x) true y) x = 0 := by
  by_cases hv : y-x ≠ 0
  · let U := Crossing.choose hv
    simp only [order,dite_eq_left hv,dispatch,atTile,C.evaluate_blend,one_mul,← uniform_sum,
      ← uniform_add]
    change uniform (fun Y => C.atTile t M f (C.parcel U false x Y).pay y +
      C.atTile t M f (C.parcel U true y Y).pay x) = 0
    apply Eq.trans _ (uniform_const (Sway.Draw U.d) 0)
    apply congrArg uniform
    ext Y
    have he {v : Cell m} (A : Crossing v) (Z : Sway.Draw A.d)
        (hy : v+x = y) : C.atTile t M f (C.parcel A false x Z).pay y +
          C.atTile t M f (C.parcel A true y Z).pay x = 0 := by
      rw [← hy]
      exact C.two_tiles t M f hf ha A x Z
    exact he U Y (sub_add_cancel _ _)
  simp [hv,order,atTile,evaluate]

include hf ha in
theorem fresh_eval :
    uniform (fun e : Bool × Site L => C.evaluate t M (C.fresh e) (f e.2)) = 0 := by
  rw [uniform_product,uniform_def,Fintype.sum_bool]
  simp only [uniform_def,← add_div,fresh]
  rw [C.P.tile_partition,C.P.tile_partition (fun z => C.evaluate t M
    (C.supply false (C.P.atCell z)) (f z))]
  have he (s : Bool) (y : Cell m) :
      (∑ z ∈ C.P.tiles y, C.evaluate t M (C.supply s (C.P.atCell z)) (f z)) =
        ∑ x, C.atTile t M f (C.order (towards s x y) s x) y := by
    unfold atTile
    rw [sum_comm (s := univ)]
    exact sum_congr rfl fun z hz => by
      rw [C.P.mem_tiles.mp hz,supply,C.evaluate_together]
  simp only [he]
  rw [sum_comm,← sum_add_distrib]
  have hh (y : Cell m) : (∑ x, C.atTile t M f (C.order (towards true y x) true y) x) +
      (∑ x, C.atTile t M f (C.order (towards false x y) false x) y) = 0 := by
    rw [add_comm,← sum_add_distrib]
    exact sum_eq_zero fun x _ => C.order_swap t M f hf ha x y
  simp only [hh,sum_const_zero,zero_div]

end City

end

end BH

end

/-!
## Condensation and off-diagonal order on every periodic cube
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {g β : ℝ}

def jumpTest (g β : ℝ) (M : Fock L N) (z : Site L) (i : Fin N) (Y : Labels L N) :=
  let p := boltz g (β/2) M
  (p (Function.update Y i z) - p Y) / (p (Function.update Y i z) + p Y)

theorem jumpTest_cancel (g β : ℝ) (M : Fock L N) (z : Site L) (i : Fin N) (Y : Labels L N) :
    jumpTest g β M z i Y + jumpTest g β M (Y i) i (Function.update Y i z) = 0 := by
  simp only [jumpTest,Function.update_idem,Function.update_eq_self]
  rw [add_comm (boltz _ _ _ Y),← add_div]
  ring

theorem boltz_perm (g t : ℝ) (M : Fock L N) (Y : Labels L N) (e : Equiv.Perm (Fin N)) :
    boltz g t M (Y ∘ e) = boltz g t M Y := by
  simp only [boltz,Matrix.mul_apply,B,Matrix.of_apply,pack_perm]

theorem move_swap (z : Site L) (i j : Fin N) (Y : Labels L N) :
    Function.update (Y ∘ Equiv.swap i j) j z =
      Function.update Y i z ∘ Equiv.swap i j := by
  simpa only [Equiv.swap_apply_right] using
    (Function.update_comp_eq_of_injective Y (Equiv.swap i j).injective j z).symm

theorem jumpTest_perm (g β : ℝ) (M : Fock L N) (z : Site L) (i j : Fin N) (Y : Labels L N) :
    jumpTest g β M z i Y = jumpTest g β M z j (Y ∘ Equiv.swap i j) := by
  simp only [jumpTest,move_swap z i j Y,boltz_perm]

theorem jumpTest_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℝ) :
    8/5*(w + w*((b-a)/(b+a))) ≤ 16/25*(w^2/(a*a))+b*a := by
  have he : 8/5*(w + w*((b-a)/(b+a))) = 2*(4/5*w/a)*(a*(2*b/(b+a))) := by
    field_simp
    ring
  rw [he]
  have hs : (a*(2*b/(b+a)))^2 ≤ b*a := by
    rw [← mul_div_assoc,div_pow,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (mul_pos ha hb).le (sq_nonneg (a-b))]
  have hc := sq_nonneg (4/5*w/a-a*(2*b/(b+a)))
  have hu : 16/25*(w^2/(a*a)) = (4/5*w/a)^2 := by ring
  rw [hu]
  linarith only [hc,hs]

end

section

variable {g β : ℝ}

def jumpPair (g β : ℝ) (M : Fock L N) (z : Site L) (Y : Labels L N) (i : Fin N) :=
  boltz g (β/2) M (Function.update Y i z) * boltz g (β/2) M Y

theorem jumpPair_mean (g β : ℝ) (M : Fock L N) (Y : Labels L N) (i : Fin N) :
    uniform (fun e : Bool × Site L => jumpPair g β M e.2 Y i) =
      Real.exp (-β*(6*N)) * (refresh i (column g (β/2) M) Y * column g (β/2) M Y) := by
  simp only [uniform_product,uniform_const]
  have hh (z : Site L) :
      jumpPair g β M z Y i = Real.exp (-β*(6*N)) *
        (column g (β/2) M (Function.update Y i z) * column g (β/2) M Y) := by
    rw [jumpPair,boltz_col,boltz_col,mul_mul_mul_comm,← Real.exp_add,
      show -(β/2)*(6*N) + -(β/2)*(6*N) = -β*(6*N) by ring]
  simp only [hh,uniform_scale,uniform_mul]
  rfl

theorem jumpPair_total (g : ℝ) (hb : 0 < β) (hn : 0 < N) :
    uniform (fun e : Bool × Site L => ∑ M : Fock L N, ∑ Y, ∑ i, jumpPair g β M e.2 Y i) =
      N * sectorZ L N g β * q L N g β⁻¹ := by
  simp only [uniform_sum,jumpPair_mean,← mul_sum]
  simp_rw [sum_comm (s := (univ : Finset (Labels L N))) (t := (univ : Finset (Fin N))),
    refresh_sq,marked_q g hb hn,sectorZ,ext_total]
  ring

open District

theorem jump_lower (g : ℝ) (hb : 0 < β) (W : Fock L N → Labels L N → Fin N → ℝ)
    (z : Site L) :
    8/5*((∑ M, ∑ Y, ∑ i, W M Y i) +
      (∑ M, ∑ Y, ∑ i, W M Y i * jumpTest g β M z i Y)) ≤
      16/25*second g β (β/2) W + ∑ M : Fock L N, ∑ Y, ∑ i, jumpPair g β M z Y i := by
  simp only [second,← sum_add_distrib,mul_sum,joint,show β-β/2 = β/2 by ring]
  exact sum_le_sum fun M _ => sum_le_sum fun Y _ => sum_le_sum fun i _ =>
    jumpTest_bound (boltz_pos _ (half_pos hb) M Y) (boltz_pos _ (half_pos hb) M
      (Function.update Y i z)) _

end

section

open Roof Road Sway Board

variable {n m b : ℕ} [NeZero m] [NeZero b] {h g β : ℝ}

namespace City

variable (C : City L N n m b h g β)

open District

theorem condensate (ht : C.D.Stable C.F N β (β/2)) :
    83/100 ≤ q L N g β⁻¹ := by
  have hb : 0 < β := by linarith only [ht.left,pow_pos C.F.pos 2]
  let W (e : Bool × Site L) := face C.D C.F β (β/2) (C.fresh e)
  have he (M : Fock L N) :
      uniform (fun e : Bool × Site L => ∑ Y, ∑ i, W e M Y i * jumpTest g β M e.2 i Y) = 0 := by
    apply Eq.trans _ (C.fresh_eval (β/2) M _ (jumpTest_perm g β M) (jumpTest_cancel g β M))
    exact congrArg uniform (funext fun e =>
      C.evaluate_face _ M (C.fresh e) (jumpTest g β M e.2))
  have hg : uniform (fun e : Bool × Site L =>
      ∑ M, ∑ Y, ∑ i, W e M Y i * jumpTest g β M e.2 i Y) = 0 := by
    rw [uniform_sum]
    exact sum_eq_zero fun M _ => he M
  have hu := uniform_mono fun e : Bool × Site L => jump_lower g hb (W e) e.2
  rw [uniform_scale,uniform_add,hg,add_zero,uniform_add,uniform_scale,
    jumpPair_total g hb C.cert.scale.number] at hu
  have hl : 9999/10000*C.total ≤ uniform (fun e : Bool × Site L =>
      ∑ M, ∑ Y, ∑ i, W e M Y i) := by
    apply (uniform_const (Bool × Site L) _).ge.trans
    apply uniform_mono
    intro e
    unfold W
    rw [C.evaluate_all]
    exact C.fresh_lower _
  have hs : uniform (fun e => second g β (β/2) (W e)) ≤ 1202/1000*C.total :=
    C.fresh_second ht
  apply le_of_mul_le_mul_left _ C.total_pos
  change 8/5*_ ≤ _ + C.total*q L N g β⁻¹ at hu
  linarith only [hl,hs,hu,C.total_pos]

end City

end

section

variable {g β h : ℝ} (s : Scale L N g h)

namespace Scale

include s

theorem in_frame (hb : 2^18*h^2 ≤ β) (hl : 800*h ≤ L+3)
    {t : ℝ} (ht : 2*h^2 ≤ t) (ht' : 2*h^2 ≤ β-t) :
    ∃ n m b, ∃ (_ : NeZero m) (_ : NeZero b), ∃ C : City L N n m b h g β,
      C.D.Stable C.F N β t := by
  obtain ⟨m,⟨P⟩⟩ := mesh_exists s.size hl
  obtain ⟨b,⟨Q⟩⟩ := blocks_exist P.size
  have : NeZero m := ⟨by have := P.size;omega⟩
  have : NeZero b := ⟨by have := Q.size;omega⟩
  have hu : 512*h ≤ L+3 := by linarith only [hl,s.pos]
  obtain ⟨n,F,H,H'⟩ := ((Frame.eventually s.coupling.le s.size hu).and
    ((city_limit s hb hu P Q).and (P.board.stable_limit s ht ht'))).exists
  exact ⟨n,m,b,inferInstance,inferInstance,H F,H' F⟩

theorem tight_kinetic (hb : 2^18*h^2 ≤ β) :
    kinetic L N g β⁻¹ ≤ 4 * errorScale L N g := by
  have hp := pow_pos s.pos 2
  have hb' : 0 < β := by linarith
  have hu := (s.kinetic_thermal (show h^2 ≤ β by linarith)).1
  have hh := s.pos
  have hg := s.coupling
  have he := entropy_box L N g β⁻¹ (a := h^2/8) (w := h/3)
    (by positivity) (by nlinarith [sq_nonneg h])
  rw [s.volume_eq,entropy_thermal L N g hb'] at he
  have hm : 7/2*(g*h^2*N)/(h/3)^3 ≤ g * N / 40 := by
    have hn : (0:ℝ) < N := by exact_mod_cast s.number
    field_simp
    linarith only [s.size]
  apply le_of_mul_le_mul_left _ hb'
  linarith only [he,hm,s.rescaled,logZ_trial L N g hb',
    mul_le_mul_of_nonneg_left (s.energy_lower β⁻¹) hb'.le,
    mul_le_mul_of_nonneg_left hu hp.le,mul_le_mul_of_nonneg_right hb s.error_pos.le,
    mul_pos hp s.error_pos]

end Scale

end

section

variable {g β h : ℝ} (s : Scale L N g h)

namespace Scale

include s

theorem before_mesh (hb : 2^18*h^2 ≤ β) (hl : (L:ℝ)+3 ≤ 800*h) :
    83/100 ≤ q L N g β⁻¹ ∧ ∀ j, 161*N/100 ≤ stat L N g β⁻¹ j := by
  have hn : (0:ℝ) < N := by exact_mod_cast s.number
  have hp := pow_pos s.pos 2
  have hw : (L+3:ℝ)^2*g ≤ h^2/100 := by
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2) s.small
      s.coupling.le (by positivity)).trans
    linarith only [hp]
  have hk : (L+3:ℝ)^2*kinetic L N g β⁻¹ ≤ N/25 := by
    apply (mul_le_mul_of_nonneg_left (s.tight_kinetic hb) (sq_nonneg (L+3:ℝ))).trans
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_right hw hn.le,
      congrArg (fun a => (L+3:ℝ)^2*a) s.rescaled]
  constructor
  · apply le_of_mul_le_mul_left _ hn
    linarith only [condensate_cost L N g β⁻¹,hk,hn]
  intro j
  have hβ : 0 < β := by linarith
  apply le_of_mul_le_mul_right _ hβ
  linarith only [s.straight hb j,mul_le_mul_of_nonneg_right hw hn.le,
    mul_le_mul_of_nonneg_right hk (show 0 ≤ β-2*h^2 by linarith),
    mul_le_mul_of_nonneg_right hb hn.le,mul_pos hp hn]

theorem thermal_condensation (hb : 2^18*h^2 ≤ β) : 83/100 ≤ q L N g β⁻¹ := by
  rcases le_total (L+3:ℝ) (800*h) with hl|hl
  · exact (s.before_mesh hb hl).1
  have hh := pow_pos s.pos 2
  obtain ⟨n,m,b,hm,hb',C,ht⟩ :=
    s.in_frame hb hl (t := β/2) (by linarith) (by linarith)
  exact C.condensate ht

theorem condensation {T : ℝ} (hT : 0 ≤ T) (hT' : T ≤ g * rho L N / 2^18) :
    83/100 ≤ q L N g T := by
  rcases hT.eq_or_lt with rfl|ht
  · apply ge_of_tendsto (q_limit L N g)
    filter_upwards [eventually_ge_atTop (2^18*h^2)] with β hb
    exact s.thermal_condensation hb
  simpa using s.thermal_condensation (s.inverse_temp ht hT')

end Scale

end

section

variable {g β : ℝ}

theorem all_sides_bec {T : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2)
    (hg : 0 < g) (hs : g ≤ 1/2^26) (ht : 0 ≤ T) (hu : T ≤ g * rho L N / 2^18) :
    4/5 ≤ q L N g T ∧ ∀ x y : Site L, 3 * rho L N / 5 ≤ gamma N g T x y := by
  obtain ⟨h,s⟩ := scale_exists hn hg hs hr
  have hq := (by norm_num : (4:ℝ)/5 ≤ 83/100).trans (s.condensation ht hu)
  exact ⟨hq,gamma_three_fifths hq⟩

end

end BH

end
