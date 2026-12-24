module

public import Mott.Dial

/-! An enumeration-free product bound on the same labeled open-line clock. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Bath.Plain

open Walk Walk.Advance Kernel

variable {L n m : ℕ} {a : Costs}

/-- The bare single-site charge at each time cut. -/
def stepCost (a : Costs) (S : Done n) (i : Fin n) :=
  (if i ∈ up S then a.xp else 0) + (if i ∈ down S then a.xm else 0)

theorem step_sum (ha : a.both = 0) (x : Route L n) (S : Done n) :
    a.onCut x S = ∑ i, stepCost a S i := by
  simp only [Costs.onCut,ha,zero_mul,add_zero,stepCost,sum_add_distrib,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  ring

theorem split_rates (ha : a.both = 0) (x : Route L (m+n)) (S : Done (m+n)) :
    a.onCut (front x) (pull (fstBlock x).time S) +
      a.onCut (back x) (pull (sndBlock x).time S) = a.onCut x S := by
  rw [step_sum ha,step_sum ha,step_sum ha,Fin.sum_univ_add]
  congr 1
  · apply sum_congr rfl
    intro i _
    change _ = stepCost a S ((fstBlock x).seg i)
    simp only [stepCost,Part.up_iff,Part.down_iff]
  apply sum_congr rfl
  intro i _
  change _ = stepCost a S ((sndBlock x).seg i)
  simp only [stepCost,Part.up_iff,Part.down_iff]

/-- Same join and event factors as for the full return comparison.
Here the two block rates simply add. -/
def glue (ha : a.both = 0) (x : Route L (m+n)) :
    Join (a.clock x fullHeight) (a.clock (front x) fullHeight) (a.clock (back x) fullHeight) where
  l := (fstBlock x).time
  r := (sndBlock x).time
  p := seam m n
  a := Fin.last _
  b := 0
  la := rfl
  rb := rfl
  cover := cover_time x
  disjoint := joint_only x
  super S := (split_rates ha x S).le
  left := (combine x fullHeight).left
  right := (combine x fullHeight).right
  root := (combine x fullHeight).root

theorem end_le (r : Rates) (k : ℕ) (b : Bool) : endFactor r k b ≤ 1 := by
  have h : leg r k ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [load]
    exact (load_anti r le_rfl hk).trans (by norm_num [load])
  exact (mul_le_of_le_one_right (leg_nn _ _) (rebate_bounds _ _ _).2).trans h

theorem edge (x : Route L n) (S : Done n) (i : Event n) :
    splitFactor fullHeight x (insert i S) i ≤ arise S i := by
  let T := insert i S
  by_cases hs : allowed x T
  · rw [splitFactor,ite_eq_left hs]
    have h1 := prod_le_prod₀ (s := departure T i) (fun j _ => launch_nn fullHeight x T j)
      (fun j _ => show launch fullHeight x T j ≤ 2 from
        mul_le_of_le_one_right (by norm_num) (end_le _ _ _))
    have h2 : (∏ j ∈ arrival T i, land fullHeight x T j) ≤ 1 :=
      by simpa only [prod_const_one] using prod_le_prod₀ (s := arrival T i)
          (fun j _ => land_nn fullHeight x T j) (fun j _ => show land fullHeight x T j ≤ 1 from end_le _ _ _)
    have he : departure T i = departure S i := by
      ext j
      rw [mem_departure,mem_departure]
      by_cases hj : j.castSucc = i
      · subst i; simp [T,show j.succ ≠ j.castSucc by intro e; have := congrArg Fin.val e; simp at this]
      simp [hj]
    rw [prod_const,he,← arise_power,← he] at h1
    exact (mul_le_of_le_one_right (prod_nonneg fun _ _ => launch_nn _ _ _ _) h2).trans h1
  rw [splitFactor,ite_eq_right hs]
  exact arise_nn _ _

def unmarked (a : Costs) (x : Route L n) : Clock (Event n) :=
  { a.clock x fullHeight with edge := arise, nonneg := arise_nn }

theorem two_orders (C : Clock (Event 1)) :
    C.value = C.edge {1} 0 * (C.edge ∅ 1 / C.rate {1}) +
      C.edge {0} 1 * (C.edge ∅ 0 / C.rate {0}) := by
  have h (i : Event 1) : C.past {i} = C.edge ∅ i / C.rate {i} := by
    have hn : ({i} : Done 1) ≠ univ := by
      intro he
      have hc := congrArg Finset.card he
      simp [Event] at hc
    rw [Clock.past_step _ (singleton_nonempty _),Clock.next,Clock.price,ite_eq_right hn,
      Clock.incoming,sum_singleton,erase_singleton,Clock.past_empty,mul_one]
  rw [Clock.value,Clock.past_step _ univ_nonempty,Clock.next,Clock.price,ite_eq_left rfl,
    div_one,Clock.incoming,Fin.sum_univ_two,
    show (univ : Done 1).erase 0 = {1} by decide,show (univ : Done 1).erase 1 = {0} by decide,
    h,h]

def unit (a : Costs) : ℝ := 2/a.xp + 1/a.xm

theorem unit_pos (a : Costs) : 0 < unit a :=
  add_pos (div_pos (by norm_num) a.hp) (div_pos one_pos a.hm)

theorem one (ha : a.both = 0) (x : Route L 1) :
    (a.clock x fullHeight).value ≤ unit a := by
  refine (Clock.value_le (A := a.clock x fullHeight) (B := unmarked a x) (fun _ => le_rfl) (fun _ _ _ => edge _ _ _)).trans_eq ?_
  rw [two_orders]
  have h0 : (unmarked a x).rate {0} = a.xp := by
    change a.onCut x {0} = _
    rw [step_sum ha,Fin.sum_univ_one,stepCost,ite_eq_left (by decide),ite_eq_right (by decide),add_zero]
  have h1 : (unmarked a x).rate {1} = a.xm := by
    change a.onCut x {1} = _
    rw [step_sum ha,Fin.sum_univ_one,stepCost,ite_eq_right (by decide),ite_eq_left (by decide),zero_add]
  rw [h0,h1,unit]
  change arise {1} (0 : Event 1) * (arise ∅ (1 : Event 1) / _) +
    arise {0} (1 : Event 1) * (arise ∅ (0 : Event 1) / _) = _
  rw [show (1 : Event 1) = Fin.last 1 by rfl,arise_last,arise_last,
    show (0 : Event 1) = (0 : Fin 1).castSucc by rfl,arise_step,arise_step,
    ite_eq_left (by decide),ite_eq_right (by decide),one_mul,one_mul,add_comm]

theorem product_bound (ha : a.both = 0) (x : Route L (n+1)) :
    (a.clock x fullHeight).value ≤ unit a^(n+1) := by
  induction n with
  | zero => rw [pow_one]; exact one ha x
  | succ n ih =>
    rw [pow_succ]
    exact (glue (m := n+1) (n := 1) ha x).value_bound.trans
      (mul_le_mul (ih (front x)) (one ha (back x)) (Clock.value_nn _) (pow_nonneg (unit_pos a).le _))

theorem bare_dial_le (a : Costs) (x : Route L n) :
    (dial false a x).value ≤ (a.clock x fullHeight).value := by
  apply Clock.value_le (A := dial false a x) (B := a.clock x fullHeight) (fun _ => le_rfl)
  intro S j _
  rw [dial_edge,realEdge]
  split
  · exact le_rfl
  exact splitFactor_nn _ _ _ _

theorem at_length (ha : a.both = 0) (x y : Site L) (n : ℕ) :
    series false a x y n ≤ (6*unit a)^n * unit a := by
  have h (w : Steps n) : (if route x w (Fin.last n) = y then
      (dial false a (route x w)).value else 0) ≤ unit a^(n+1) := by
    split
    · exact (bare_dial_le _ _).trans (product_bound ha _)
    exact pow_nonneg (unit_pos a).le _
  apply le_trans (sum_le_sum (s := univ) fun w _ => h w)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_pow,pow_succ]
  simp [Steps,Dir,mul_assoc]

theorem support (a : Costs) (x y : Site L) (hne : n < distance x y) : series false a x y n = 0 := by
  refine sum_eq_zero fun w _ => ?_
  apply ite_eq_right
  intro he
  have hn := route_distance x w (Fin.last n)
  rw [he,Fin.val_last] at hn
  exact not_le.mpr hne hn

theorem full_sum (ha : a.both = 0) (hr : 6*unit a < 1) (x y : Site L) :
    Summable (series false a x y) ∧
    boundAll false a x y ≤ (6*unit a)^distance x y * (unit a/(1-6*unit a)) := by
  let r := 6*unit a
  have hu := unit_pos a
  have hp : 0 < r := by unfold r; positivity
  have hs := hasSum_geometric_of_lt_one hp.le hr
  have ht := Summable.of_nonneg_of_le (series_nn false a x y) (at_length ha x y)
    (hs.summable.mul_right (unit a))
  refine ⟨ht,?_⟩
  let d := distance x y
  rw [boundAll,← ht.sum_add_tsum_nat_add d,sum_eq_zero
    (fun _ hn => support a x y (mem_range.mp hn)),zero_add]
  have hb := hs.mul_left (r^d * unit a)
  refine le_trans (Summable.tsum_le_tsum (fun n => (at_length ha x y (n+d)).trans_eq ?_)
    ((summable_nat_add_iff d).mpr ht) hb.summable) ?_
  · change r^(n+d)*unit a = r^d*unit a * r^n
    rw [pow_add]; ring
  rw [hb.tsum_eq]
  exact le_of_eq (by unfold r d; ring)

end Mott.Bath.Plain
