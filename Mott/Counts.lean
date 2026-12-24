module

public import Mott.Choices

/-! Exact matching counts for nested neighborhoods, including arbitrary fixed partial assignments. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {i j k p : V} {w z : Wiring V} {F : Board V C} {T : Finset V}

/-- Head sets are nested within classes and disjoint across classes. -/
structure Queue (F : Board V C) where
  stamp : V → ℤ
  unique : Function.Injective stamp
  same : V → V → Prop
  group : ∀ i j k, F.allowed i j → F.allowed i k → same j k
  nested : ∀ i j k, stamp j < stamp k → same j k → F.allowed i j → F.allowed i k

namespace Queue

variable {q : Queue F}

def ahead (q : Queue F) (T : Finset V) (k : V) :=
  T.filter fun j => q.stamp j < q.stamp k ∧ q.same j k

def count (q : Queue F) (T : Finset V) (w : Wiring V) (k : V) :=
  (options F T w k).card - (q.ahead T k).card

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_ahead :
    j ∈ q.ahead T k ↔ j ∈ T ∧ q.stamp j < q.stamp k ∧ q.same j k := by simp [ahead]

theorem first_count (hmin : ∀ x ∈ T, q.stamp j ≤ q.stamp x) (w : Wiring V) :
    q.count T w j = (options F T w j).card := by
  have he : q.ahead T j = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨h,h',_⟩ := mem_ahead.mp hx
    exact (hmin _ h).not_gt h'
  rw [count,he,card_empty,Nat.sub_zero]

theorem later_count (hj : j ∈ T) (hi : i ∈ options F T w j)
    (hjk : q.stamp j < q.stamp k) :
    q.count (T.erase j) (fixOne w j i) k = q.count T w k := by
  obtain ⟨hwi,hij⟩ := mem_options.mp hi
  have ho : options F (T.erase j) (fixOne w j i) k = (options F T w k).erase i := by
    rw [options,available_fix hj hwi,filter_erase]; rfl
  have ha : q.ahead (T.erase j) k = (q.ahead T k).erase j := filter_erase _ _ _
  rw [count,count,ho,ha]
  by_cases h : q.same j k
  · have hm := mem_options.mpr ⟨hwi,q.nested i j k hjk h hij⟩
    have hn := mem_ahead.mpr ⟨hj,hjk,h⟩
    have := card_pos.mpr (show (q.ahead T k).Nonempty from ⟨j,hn⟩)
    rw [card_erase_of_mem hm,card_erase_of_mem hn]
    omega
  have hm : i ∉ options F T w k := fun he => h (q.group _ _ _ hij (mem_options.mp he).2)
  have hn : j ∉ q.ahead T k := fun he => h (mem_ahead.mp he).2.2
  rw [erase_eq_of_notMem hm,erase_eq_of_notMem hn]

theorem extensions_card (q : Queue F) (T : Finset V) (w : Wiring V) :
    (extensions F T w).card = ∏ k ∈ T, q.count T w k := by
  induction T using Finset.strongInductionOn generalizing w with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|h
    · simp [h,no_options]
    obtain ⟨j,hj,hmin⟩ := exists_min_image T q.stamp h
    have hm : Set.MapsTo (fun z : Wiring V => z.symm j) ↑(extensions F T w) ↑(options F T w j) :=
      fun _ hz => extension_maps hj hz
    rw [card_eq_sum_card_fiberwise hm,← prod_erase_mul _ _ hj,first_count hmin,mul_comm,
      ← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun i hi => ?_
    rw [fixed_fibre hj hi,ih _ (erase_ssubset hj)]
    refine prod_congr rfl fun k hk => later_count hj hi ?_
    obtain ⟨hk,hk'⟩ := mem_erase.mp hk
    exact lt_of_le_of_ne (hmin k hk') fun e => hk (q.unique e.symm)

end Queue

end Mott.Switching
