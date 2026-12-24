module

public import Mott.Leg

/-! Count the two ends of each upward line without rounding. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

variable {C : Type} [DecidableEq C] {n : ℕ}

theorem start_product (r : Rates) (x : Fin n → C) (S : Done n) (j : Event n) (hj : j ∈ S) :
    timesR 1 (beginCost r x S j) =
    ∏ i ∈ departure S j, launch r x S i * leg r (group x S i).card := by
  rcases (departure S j).eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [h,prod_empty,beginCost]
    split
    · next hl =>
      dsimp only
      have hh : (⟨j.val,hl⟩ : Fin n).succ ∈ S := by
        by_contra hne
        have hc : (⟨j.val,hl⟩ : Fin n) ∈ departure S j := (mem_departure _ _ _).mpr ⟨rfl,hne⟩
        simp [h] at hc
      rw [ite_eq_right (not_not.mpr hh)]; norm_num [timesR]
    norm_num [timesR]
  rw [dep_one hi,prod_singleton]
  obtain ⟨rfl,hs⟩ := (mem_departure _ _ _).mp hi
  have hu := (mem_up _ _).mpr ⟨hj,hs⟩
  simpa [beginCost,i.isLt,hs] using rise_eq r x S i hu

theorem end_product (r : Rates) (x : Fin n → C) (S : Done n) (j : Event n) :
    timesR 1 (endCost r x S j,10000) * (∏ i ∈ arrival S j, leg r ((group x S i).card+1)) =
    ∏ i ∈ arrival S j, land r x S i := by
  rcases (arrival S j).eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [h,prod_empty,prod_empty,endCost]
    split
    · next hl =>
      dsimp only
      have hh : (⟨j.val-1,by omega⟩ : Fin n).castSucc ∉ S := by
        intro hn
        have hc : (⟨j.val-1,by omega⟩ : Fin n) ∈ arrival S j :=
          (mem_arrival _ _ _).mpr ⟨Fin.ext (by simp;omega),hn⟩
        simp [h] at hc
      rw [ite_eq_right hh]; norm_num [timesR]
    norm_num [timesR]
  rw [arr_one hi,prod_singleton,prod_singleton]
  obtain ⟨rfl,hs⟩ := (mem_arrival _ _ _).mp hi
  simp [endCost,timesR,land,endFactor,rebate,endMark,endFlag,hs,mul_comm]

theorem splitFactor_eq (r : Rates) (x : Fin n → C) (S : Done n) (j : Event n) (hj : j ∈ S) :
    factor r x S j * (∏ i ∈ arrival S j, leg r ((group x S i).card+1)) =
    splitFactor r x S j * (∏ i ∈ departure S j, leg r (group x S i).card) := by
  rw [factor,splitFactor]
  split
  · have hm (s t : ℕ × ℕ) : timesR (timesR 1 s) t = timesR 1 s * timesR 1 t := by
      unfold timesR; ring
    rw [hm,start_product r x S j hj,prod_mul_distrib,← end_product]; ring
  simp

/-- Adjacent sites of a spatial word differ. No condition on later revisits. -/
def Proper (x : Fin n → C) : Prop :=
  ∀ i j : Fin n, i.succ = j.castSucc → x i ≠ x j

def blockHeight (x : Fin n → C) (A : Finset (Fin n)) (a : C) :=
  (A.filter fun i => x i = a).card

def levels (r : Rates) (x : Fin n → C) (A : Finset (Fin n)) :=
  ∏ a ∈ univ.image x, ∏ m ∈ range (blockHeight x A a), leg r (m+1)

@[simp] theorem levels_empty (r : Rates) (x : Fin n → C) : levels r x ∅ = 1 := by
  simp [levels,blockHeight]

theorem levels_pos {r : Rates} (h : 0 < r.β) (x : Fin n → C) (A : Finset (Fin n)) :
    0 < levels r x A := prod_pos fun _ _ => prod_pos fun _ _ => leg_pos h _

theorem levels_insert (r : Rates) (x : Fin n → C) (A : Finset (Fin n))
    (i : Fin n) (hi : i ∉ A) :
    levels r x (insert i A) = levels r x A * leg r (blockHeight x A (x i) + 1) := by
  have hm : x i ∈ univ.image x := mem_image_of_mem _ (mem_univ i)
  have h1 : blockHeight x (insert i A) (x i) = blockHeight x A (x i) + 1 := by
    simp [blockHeight,filter_insert,hi]
  have h2 (a : C) (ha : a ∈ (univ.image x).erase (x i)) :
      blockHeight x (insert i A) a = blockHeight x A a := by
    simp [blockHeight,filter_insert,(mem_erase.mp ha).1.symm]
  unfold levels
  rw [← prod_erase_mul _ _ hm,← prod_erase_mul (univ.image x)
    (fun a => ∏ m ∈ range (blockHeight x A a), leg r (m+1)) hm,h1,prod_range_succ,mul_assoc]
  congr 1
  exact prod_congr rfl fun a ha => by rw [h2 a ha]

theorem change_up {S : Done n} {j : Event n} (hj : j ∈ S) :
    up (S.erase j) ∪ departure S j = up S ∪ arrival S j := by
  ext i
  have hi : i.castSucc ≠ i.succ := by intro e; have := congrArg Fin.val e; simp at this
  simp only [mem_union,mem_up,mem_departure,mem_arrival,mem_erase]
  grind

theorem level_flow (r : Rates) {x : Fin n → C} (hx : Proper x) (S : Done n) (j : Event n)
    (hj : j ∈ S) :
    levels r x (up (S.erase j)) * (∏ i ∈ departure S j, leg r (group x S i).card) =
      levels r x (up S) * ∏ i ∈ arrival S j, leg r ((group x S i).card+1) := by
  trans levels r x (up (S.erase j) ∪ departure S j)
  · rcases (departure S j).eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [h]
    have hu : i ∉ up (S.erase j) := fun h =>
      (mem_erase.mp ((mem_up _ _).mp h).1).1 ((mem_departure _ _ _).mp hi).1
    have he : (group x S i).card = blockHeight x (up (S.erase j)) (x i) + 1 := by
      have e : (up (S.erase j) ∪ departure S j).filter (fun a => x a = x i) = group x S i := by
        rw [change_up hj,group]
        ext k
        have hn : k ∈ arrival S j → x k ≠ x i := fun h =>
          hx k i (((mem_arrival _ _ _).mp h).1.trans ((mem_departure _ _ _).mp hi).1.symm)
        simp only [mem_filter,mem_union]
        tauto
      rw [← e,dep_one hi,union_singleton,filter_insert,ite_eq_left rfl,
        card_insert_of_notMem (fun h => hu (mem_filter.mp h).1)]
      rfl
    rw [dep_one hi,union_singleton,prod_singleton,levels_insert _ _ _ _ hu,he]
  rw [change_up hj]
  rcases (arrival S j).eq_empty_or_nonempty with h|⟨i,hi⟩
  · simp [h]
  have hu : i ∉ up S := fun h =>
    ((mem_up _ _).mp h).2 (((mem_arrival _ _ _).mp hi).1.symm ▸ hj)
  rw [arr_one hi,union_singleton,prod_singleton,levels_insert _ _ _ _ hu]
  rfl

theorem balance_event {r : Rates} (hr : 0 < r.β) {x : Fin n → C} (hx : Proper x)
    (S : Done n) (j : Event n) (hj : j ∈ S) :
    factor r x S j * levels r x (up (S.erase j)) = levels r x (up S) * splitFactor r x S j := by
  have h := splitFactor_eq r x S j hj
  have e := level_flow r hx S j hj
  let d := ∏ i ∈ arrival S j, leg r ((group x S i).card+1)
  have hd : 0 < d := prod_pos fun _ _ => leg_pos hr _
  apply mul_right_cancel₀ hd.ne'
  unfold d
  linear_combination levels r x (up (S.erase j)) * h + splitFactor r x S j * e

theorem past_balance {r : Rates} (hr : 0 < r.β) {x : Fin n → C} (hx : Proper x)
    (S : Done n) :
    (events r x).past S = levels r x (up S) * (balancedEvents r x).past S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · simp [he]
    rw [Kernel.Clock.past_step _ hs,Kernel.Clock.past_step _ hs,Kernel.Clock.next,
      Kernel.Clock.next,← mul_div_assoc]
    congr 1
    rw [incoming_events,Kernel.Clock.incoming,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [ih _ (erase_ssubset hi),← mul_assoc,balance_event hr hx S i hi,mul_assoc]
    simp only [balancedEvents,insert_erase hi]

theorem balanced_integral {r : Rates} (hr : 0 < r.β) {x : Fin n → C} (hx : Proper x) :
    (balancedEvents r x).value = integral r x := by
  rw [← events_value,Kernel.Clock.value,Kernel.Clock.value,past_balance hr hx,up_full,
    levels_empty,one_mul]

end Mott.Walk
