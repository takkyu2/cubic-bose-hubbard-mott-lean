module

public import Mott.Route
public import Mott.Relabel

/-! Simultaneous reversal in space order and imaginary time preserves vertical orientations. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

open Kernel

variable {C : Type} [DecidableEq C] {n : ℕ}

def turn (x : Fin n → C) := fun i : Fin n => x i.rev

def turnSet (A : Finset (Fin n)) := A.map Fin.revPerm.toEmbedding

def mirror (S : Done n) := (turnSet S)ᶜ

@[simp] theorem mem_turnSet (S : Finset (Fin n)) (i : Fin n) :
    i ∈ turnSet S ↔ i.rev ∈ S := by
  simp only [turnSet,mem_map,Equiv.toEmbedding_apply,Fin.revPerm_apply]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rwa [Fin.rev_rev]
  exact fun h => ⟨i.rev,h,Fin.rev_rev _⟩

@[simp] theorem mem_mirror (S : Done n) (i : Event n) :
    i ∈ mirror S ↔ i.rev ∉ S := by simp [mirror]

@[simp] theorem mirror_twice (S : Done n) : mirror (mirror S) = S := by ext; simp

omit [DecidableEq C] in
@[simp] theorem turn_twice (x : Fin n → C) : turn (turn x) = x := by funext; simp [turn]

theorem up_mirror (S : Done n) : up (mirror S) = turnSet (up S) := by
  ext i
  simp [Fin.rev_succ,Fin.rev_castSucc,and_comm]

theorem down_mirror (S : Done n) : down (mirror S) = turnSet (down S) := by
  ext i
  simp [Fin.rev_succ,Fin.rev_castSucc,and_comm]

theorem allowed_mirror_imp (x : Fin n → C) (S : Done n) (h : allowed x S) :
    allowed (turn x) (mirror S) := by
  rw [allowed,decide_eq_true_eq] at h ⊢
  intro i hi j hj he
  have hi' := (mem_turnSet _ _).mp (down_mirror S ▸ hi)
  have hj' : j.rev ∈ up S ∪ down S := by
    simpa only [mem_union,up_mirror,down_mirror,mem_turnSet] using hj
  exact Fin.rev_injective (h i.rev hi' j.rev hj' he)

theorem allowed_mirror (x : Fin n → C) (S : Done n) :
    allowed (turn x) (mirror S) = allowed x S := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    simpa only [turn_twice,mirror_twice] using allowed_mirror_imp _ _ h
  exact allowed_mirror_imp x S

theorem mirror_insert (S : Done n) (i : Event n) :
    mirror (insert i S) = (insert i.rev (turnSet S))ᶜ := by
  rw [mirror,turnSet,map_insert]; rfl

theorem mirror_before (S : Done n) (i : Event n) (hi : i ∉ S) :
    insert i.rev (mirror (insert i S)) = mirror S := by
  ext j
  simp only [mem_insert,mem_mirror,not_or]
  by_cases h : j.rev = i
  · have e : j = i.rev := by rw [← h,Fin.rev_rev]
    simp [e,hi]
  have ne : j ≠ i.rev := by intro e; rw [e,Fin.rev_rev] at h; contradiction
  simp [ne,h]

theorem departure_mirror (S : Done n) (i : Event n) :
    departure (mirror (insert i S)) i.rev = turnSet (arrival S i) := by
  ext j
  simp only [mem_departure,mem_turnSet,mem_arrival,mem_mirror,mem_insert,not_not,
    Fin.rev_succ]
  have e : j.castSucc = i.rev ↔ j.rev.succ = i := by
    rw [← Fin.rev_castSucc]
    exact ⟨fun h => by rw [h,Fin.rev_rev], fun h => by rw [← h,Fin.rev_rev]⟩
  rw [e]
  constructor
  · rintro ⟨rfl,h|h⟩
    · have hn := congrArg Fin.val h
      simp at hn
    exact ⟨rfl,h⟩
  exact fun ⟨hi,h⟩ => ⟨hi,Or.inr h⟩

theorem rise_count (S : Done n) (i : Event n) (hi : i ∉ S) :
    (up (insert i S)).card + (arrival S i).card = (up S).card + (departure S i).card := by
  have de : Disjoint (up S) (departure S i) := by
    refine disjoint_left.mpr ?_
    intro j hj hk
    have h := ((mem_up _ _).mp hj).1
    rw [((mem_departure _ _ _).mp hk).1] at h
    exact hi h
  have ar : Disjoint (up (insert i S)) (arrival S i) := by
    refine disjoint_left.mpr ?_
    intro j hj hk
    have h := ((mem_up _ _).mp hj).2
    rw [((mem_arrival _ _ _).mp hk).1] at h
    exact h (mem_insert_self _ _)
  have he : up (insert i S) ∪ arrival S i = up S ∪ departure S i := by
    ext j
    simp only [mem_union,mem_up,mem_insert,not_or,mem_departure,mem_arrival]
    have hj : j.castSucc ≠ j.succ := fun e => by
      have h := congrArg Fin.val e; simp at h
    grind
  rw [← card_union_of_disjoint de,← card_union_of_disjoint ar,he]

open Advance

theorem arise_power (S : Done n) (i : Event n) :
    arise S i = (2:ℝ)^(departure S i).card := by
  rcases (departure S i).eq_empty_or_nonempty with h|⟨j,h⟩
  · simp [arise,h]
  simp [arise,dep_one h]

def level (S : Done n) := (2:ℝ)^(up S).card

theorem arise_change (S : Done n) (i : Event n) (hi : i ∉ S) :
    arise S i * level S = arise (mirror (insert i S)) i.rev * level (insert i S) := by
  rw [arise_power,arise_power,departure_mirror,turnSet,card_map,level,level,← pow_add,← pow_add]
  exact congrArg (fun k : ℕ => (2:ℝ)^k) (by have := rise_count S i hi; omega)

variable {L : ℕ}

def reverseWalk (x : Route L n) : Clock (Event n) where
  rate S := holding (turn x) (mirror S)
  edge := raw x
  empty := by simp [mirror,turnSet,holding,single]
  full := by simp [mirror,turnSet,holding,single]
  positive S hs hu := by
    apply holding_pos
    · apply nonempty_iff_ne_empty.mpr
      intro h
      have hk := congrArg mirror h
      simp [show mirror (∅ : Done n) = univ by simp [mirror,turnSet],hu] at hk
    intro h
    have hk := congrArg mirror h
    simp [show mirror (univ : Done n) = ∅ by simp [mirror,turnSet],hs.ne_empty] at hk
  nonneg := raw_nn _

theorem reverseWalk_value (x : Route L n) :
    (reverseWalk x).value = (Advance.free (turn x)).value := by
  rw [← Clock.reverse_value (Advance.free (turn x))]
  apply Clock.transport Fin.revPerm level (by simp [level,up]) (by simp [level,up]) (fun _ => rfl)
  intro S i hi
  change raw x S i * _ = raw (turn x) (insert i.rev (turnSet S))ᶜ i.rev * _
  rw [← mirror_insert,raw,raw,mirror_before _ _ hi,allowed_mirror,allowed_mirror]
  by_cases h : allowed x S ∧ allowed x (insert i S)
  · rw [ite_eq_left h,ite_eq_left h.symm,arise_change S i hi]
  rw [ite_eq_right h,ite_eq_right (mt And.symm h),zero_mul,zero_mul]

end Mott.Walk
