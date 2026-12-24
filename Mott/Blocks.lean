module

public import Mott.Restrict

/-! Glue consecutive blocks at a shared event. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

open Kernel

variable {C : Type} [DecidableEq C] {m n : ℕ}

def front (x : Fin (m+n) → C) : Fin m → C := fun i => x (Fin.castAdd n i)
def back (x : Fin (m+n) → C) : Fin n → C := fun i => x (Fin.natAdd m i)

def fstBlock (x : Fin (m+n) → C) : Part x (front x) where
  seg := ⟨Fin.castAdd n,by intro i j h; have e := congrArg Fin.val h; exact Fin.ext e⟩
  time := ⟨fun i => ⟨i.val,by omega⟩,by intro i j h; have e := congrArg Fin.val h; exact Fin.ext e⟩
  mono := fun _ _ h => h
  left _ := rfl
  right _ := rfl
  same _ _ h := h

def sndBlock (x : Fin (m+n) → C) : Part x (back x) where
  seg := ⟨Fin.natAdd m,by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (show m+i.val=m+j.val from congrArg Fin.val h))⟩
  time := ⟨fun i => ⟨m+i.val,by omega⟩,by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (show m+i.val=m+j.val from congrArg Fin.val h))⟩
  mono := fun _ _ h => Nat.add_lt_add_left (Fin.mk_lt_mk.mpr h) m
  left _ := rfl
  right _ := rfl
  same _ _ h := h

def seam (m n : ℕ) : Event (m+n) := ⟨m,by omega⟩

variable (x : Fin (m+n) → C)

theorem blocks_rate (r : Rates) (S : Done (m+n)) :
    cutRate r (front x) (pull (fstBlock x).time S) +
      cutRate r (back x) (pull (sndBlock x).time S) ≤ cutRate r x S := by
  have h : rate r (front x) (pull (fstBlock x).time S) +
      rate r (back x) (pull (sndBlock x).time S) ≤ rate r x S := by
    simp only [sum_localRate]
    conv_rhs => rw [Fin.sum_univ_add]
    exact Nat.add_le_add (sum_le_sum fun _ _ => (fstBlock x).localRate_le _ _ _)
      (sum_le_sum fun _ _ => (sndBlock x).localRate_le _ _ _)
  rw [cutRate,cutRate,cutRate,← add_div,← mul_add,← Nat.cast_add]
  gcongr

theorem blocks_factor (r : Rates) (S : Done (m+n)) (j : Event (m+n)) (hs : allowed x S) :
    splitFactor r x S j =
      (∏ i, localFactor r x S j ((fstBlock x).seg i)) *
      (∏ i, localFactor r x S j ((sndBlock x).seg i)) := by
  rw [prod_localFactor _ _ _ _ hs,Fin.prod_univ_add]; rfl

omit [DecidableEq C] in
theorem front_time (i : Event m) : ((fstBlock x).time i).val = i.val := rfl
omit [DecidableEq C] in
theorem back_time (i : Event n) : ((sndBlock x).time i).val = m + i.val := rfl

omit [DecidableEq C] in
theorem joint_only (i : Event m) (j : Event n) (he : (fstBlock x).time i = (sndBlock x).time j) :
    (fstBlock x).time i = seam m n := by
  have he' := congrArg Fin.val he
  rw [front_time,back_time] at he'
  apply Fin.ext; rw [front_time]; change _ = m; omega

omit [DecidableEq C] in
theorem cover_time (i : Event (m+n)) :
    (∃ j, (fstBlock x).time j = i) ∨ (∃ j, (sndBlock x).time j = i) := by
  by_cases h : i.val ≤ m
  · exact Or.inl ⟨⟨i,by omega⟩,rfl⟩
  refine Or.inr ⟨⟨i.val-m,by omega⟩, Fin.ext ?_⟩
  rw [back_time]
  dsimp only
  omega

def combine (r : Rates) :
    Join (balancedEvents r x) (balancedEvents r (front x)) (balancedEvents r (back x)) where
  l := (fstBlock x).time
  r := (sndBlock x).time
  p := seam m n
  a := Fin.last _
  b := 0
  la := rfl
  rb := rfl
  cover := cover_time x
  disjoint := joint_only x
  super := blocks_rate x r
  left S j hj _ := by
    change splitFactor r x (insert _ S) _ ≤ splitFactor r (front x) (insert j _) _
    let T := insert ((fstBlock x).time j) S
    have hn (k : Event n) : (sndBlock x).time k ≠ (fstBlock x).time j :=
      fun e => hj (joint_only x j k e.symm)
    rw [← pull_insert]
    by_cases hs : allowed x T
    · rw [blocks_factor x r T _ hs]
      have he := (sndBlock x).outside r T _ hn
      simp only [he,prod_const_one,mul_one]
      exact (fstBlock x).product r T j (mem_insert_self _ _) hs
    change splitFactor r x T _ ≤ _
    rw [splitFactor,ite_eq_right hs]
    exact splitFactor_nn _ _ _ _
  right S k hk _ := by
    change splitFactor r x (insert _ S) _ ≤ splitFactor r (back x) (insert k _) _
    let T := insert ((sndBlock x).time k) S
    have hn (j : Event m) : (fstBlock x).time j ≠ (sndBlock x).time k :=
      fun e => hk (e.symm.trans (joint_only x j k e))
    rw [← pull_insert]
    by_cases hs : allowed x T
    · rw [blocks_factor x r T _ hs]
      have he := (fstBlock x).outside r T _ hn
      simp only [he,prod_const_one,one_mul]
      exact (sndBlock x).product r T k (mem_insert_self _ _) hs
    change splitFactor r x T _ ≤ _
    rw [splitFactor,ite_eq_right hs]
    exact splitFactor_nn _ _ _ _
  root S _ := by
    let T := insert (seam m n) S
    have hl : (fstBlock x).time (Fin.last m) = seam m n := rfl
    have hr : (sndBlock x).time 0 = seam m n := rfl
    simp only [balancedEvents,← pull_insert,hl,hr]
    by_cases hs : allowed x T
    · rw [blocks_factor x r T _ hs]
      have h1 := (fstBlock x).product r T (Fin.last m) (mem_insert_self _ _) hs
      have h2 := (sndBlock x).product r T 0 (mem_insert_self _ _) hs
      exact mul_le_mul h1 h2 (prod_nonneg fun _ _ => localFactor_nn _ _ _ _ _)
        (splitFactor_nn _ _ _ _)
    change splitFactor r x T _ ≤ _
    rw [splitFactor,ite_eq_right hs]
    exact mul_nonneg (splitFactor_nn _ _ _ _) (splitFactor_nn _ _ _ _)

omit [DecidableEq C] in
theorem Part.proper {D : Type} {y : Fin m → C} {z : Fin n → D} (h : Part y z) (hy : Proper y) : Proper z := by
  intro i j hij he
  exact hy (h.seg i) (h.seg j) (by rw [h.right,h.left,hij]) (h.same _ _ he)

theorem integral_sub {r : Rates} (hr : 0 < r.β) (hx : Proper x) :
    integral r x ≤ integral r (front x) * integral r (back x) := by
  rw [← balanced_integral hr hx,← balanced_integral hr ((fstBlock x).proper hx),
    ← balanced_integral hr ((sndBlock x).proper hx)]
  exact (combine x r).value_bound

end Mott.Walk
