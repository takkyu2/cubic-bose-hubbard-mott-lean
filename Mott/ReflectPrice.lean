module

public import Mott.Mirror
public import Mott.Ledger

/-! Local reversal exchanges the two marks and preserves the time denominators. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Plan

variable {a b c : Dir} {u v w : Word} {n m : ℕ}

open Kernel

variable {C : Type} [DecidableEq C] {x : Fin n → C} {S : Done n}
  {j : Event n} {i : Fin n}

omit [DecidableEq C] in
theorem turn_proper (h : Proper x) : Proper (turn x) := by
  intro i k e
  exact (h k.rev i.rev (by rw [← Fin.rev_castSucc,← Fin.rev_succ,e])).symm

theorem overlap_pairs (x : Fin n → C) (S : Done n) :
    overlap x S = ∑ i ∈ up S, ∑ j ∈ up S, if x j = x i ∧ j < i then 1 else 0 := by
  simp only [overlap,group,filter_filter,← sum_filter,sum_const,smul_eq_mul,mul_one]

theorem turn_overlap (x : Fin n → C) (S : Done n) :
    overlap (turn x) (mirror S) = overlap x S := by
  simp only [overlap_pairs,up_mirror,turnSet,sum_map,Equiv.toEmbedding_apply,
    Fin.revPerm_apply,turn,Fin.rev_rev,Fin.rev_lt_rev]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  split_ifs <;> grind

theorem turn_rate (r : Rates) (x : Fin n → C) (S : Done n) :
    cutRate r (turn x) (mirror S) = cutRate r x S := by
  simp only [cutRate,rate,turn_overlap,up_mirror,down_mirror,turnSet,card_map]

theorem turn_group (x : Fin n → C) (S : Done n) (i : Fin n) :
    group (turn x) (mirror S) i.rev = turnSet (group x S i) := by
  ext a; simp only [group,mem_filter,up_mirror,mem_turnSet,turn,Fin.rev_rev]

theorem turn_mark (x : Fin n → C) (S : Done n) (i : Fin n) :
    endFlag (turn x) (mirror S) i.rev = startFlag x S i := by
  rw [endFlag,startFlag,turn_group,decide_eq_decide]
  simp only [turnSet,mem_map,Equiv.toEmbedding_apply,Fin.revPerm_apply]
  constructor
  · rintro ⟨d,⟨k,hk,rfl⟩,hd⟩
    exact ⟨k,hk,Fin.rev_lt_rev.mp hd⟩
  exact fun ⟨k,hk,hd⟩ => ⟨k.rev,⟨k,hk,rfl⟩,Fin.rev_lt_rev.mpr hd⟩

theorem dep_group (hx : Proper x) (hj : j ∉ S) (hi : i ∈ departure (insert j S) j) :
    group x (insert j S) i = insert i (group x S i) := by
  have hu : up S ∪ departure (insert j S) j = up (insert j S) ∪ arrival (insert j S) j := by
    simpa only [erase_insert hj] using change_up (mem_insert_self j S)
  have he : (up S ∪ departure (insert j S) j).filter (fun a => x a = x i) =
      group x (insert j S) i := by
    rw [hu,group]
    ext k
    have hn : k ∈ arrival (insert j S) j → x k ≠ x i := fun h =>
      hx k i (((mem_arrival _ _ _).mp h).1.trans ((mem_departure _ _ _).mp hi).1.symm)
    simp only [mem_filter,mem_union]; tauto
  rw [← he,dep_one hi,union_singleton,filter_insert,ite_eq_left rfl]
  rfl

theorem dep_land (hx : Proper x) (r : Rates) (hj : j ∉ S)
    (hi : i ∈ departure (insert j S) j) :
    launch r x (insert j S) i = 2 * land r (turn x) (mirror S) i.rev := by
  have hn : i ∉ group x S i := fun h =>
    hj (((mem_departure _ _ _).mp hi).1 ▸ ((mem_up _ _).mp (mem_filter.mp h).1).1)
  rw [launch,land,turn_mark,turn_group,turnSet,card_map,startFlag,startFlag,
    dep_group hx hj hi,card_insert_of_notMem hn]
  simp

theorem distinct_ends (i : Fin n) : i.castSucc ≠ i.succ := by
  intro e
  have he := congrArg Fin.val e
  simp at he

theorem dep_early (S : Done n) (j : Event n) :
    departure (insert j S) j = departure S j := by
  ext i
  have := distinct_ends i
  simp only [mem_departure,mem_insert]
  grind

theorem arr_early (S : Done n) (j : Event n) :
    arrival (insert j S) j = arrival S j := by
  ext i
  have := distinct_ends i
  simp only [mem_arrival,mem_insert]
  grind

theorem dep_turn (S : Done n) (j : Event n) (hj : j ∉ S) :
    departure (insert j S) j = turnSet (arrival (mirror S) j.rev) := by
  have he := departure_mirror (mirror (insert j S)) j.rev
  rw [← arr_early (mirror (insert j S)) j.rev,mirror_before S j hj,mirror_twice,Fin.rev_rev] at he
  rw [dep_early,he]

open Advance

theorem mirror_prod (hx : Proper x) (r : Rates) (S : Done n) (j : Event n) (hj : j ∉ S) :
    (∏ i ∈ departure (insert j S) j, launch r x (insert j S) i) =
      arise S j * ∏ i ∈ arrival (mirror S) j.rev, land r (turn x) (mirror S) i := by
  rw [prod_congr (s₂ := departure (insert j S) j) (g := fun i =>
    2 * land r (turn x) (mirror S) i.rev) rfl (fun _ hi => dep_land hx r hj hi),
    prod_mul_distrib,prod_const,arise_power]
  congr 1
  · rw [dep_early]
  rw [dep_turn _ _ hj,turnSet,prod_map]
  simp

theorem turn_launch (hx : Proper x) (r : Rates) (S : Done n) (j : Event n) (hj : j ∉ S) :
    (∏ i ∈ departure (mirror S) j.rev, launch r (turn x) (mirror S) i) =
      arise (mirror (insert j S)) j.rev *
      ∏ i ∈ arrival (insert j S) j, land r x (insert j S) i := by
  have he := mirror_prod (turn_proper hx) r (mirror (insert j S)) j.rev (by simp)
  rwa [mirror_before S j hj,mirror_twice,turn_twice,Fin.rev_rev] at he

def gauge (x : Fin n → C) (S : Done n) :=
  if allowed x S then level S else 0

theorem turn_integral {r : Rates} (hr : 0 < r.β) (hx : Proper x) :
    integral r x = integral r (turn x) := by
  rw [← balanced_integral hr hx,← balanced_integral hr (turn_proper hx),← Clock.reverse_value
    (balancedEvents r (turn x))]
  apply Clock.transport Fin.revPerm (gauge x) (by simp [gauge,allowed,level])
    (by simp [gauge,allowed,level]) (fun S => (turn_rate r x S).symm)
  intro S j hj
  change splitFactor r x (insert j S) j * _ =
    splitFactor r (turn x) (insert j.rev (insert j.rev (turnSet S))ᶜ) j.rev * _
  rw [← mirror_insert,mirror_before _ _ hj,splitFactor,splitFactor,allowed_mirror,gauge,gauge]
  by_cases h : allowed x S
  · by_cases hi : allowed x (insert j S)
    · rw [ite_eq_left h,ite_eq_left hi,ite_eq_left h,ite_eq_left hi,
        mirror_prod hx r S j hj,turn_launch hx r S j hj]
      linear_combination
        (∏ i ∈ arrival (mirror S) j.rev, land r (turn x) (mirror S) i) *
        (∏ i ∈ arrival (insert j S) j, land r x (insert j S) i) *
        (arise_change S j hj)
    simp [hi]
  simp [h]

end Mott.Walk.Plan
