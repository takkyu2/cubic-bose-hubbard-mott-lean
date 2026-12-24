module

public import Mott.Blocks

/-! The time-ordered return integral defines a submultiplicative weight on labeled walks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

open Kernel

theorem step_ne (d : Dir) : step d ≠ 0 := by
  intro h
  have h' := congrFun h (axis d)
  simp [step,sign] at h'
  split at h' <;> omega

theorem path_next {w : Word} {n : ℕ} (hn : n ≤ w.length+1) (i j : Fin n)
    (h : i.succ = j.castSucc) : path n w j = path n w i + step (w.get ⟨i.val,by
      have e : i.val+1 = j.val := congrArg Fin.val h
      omega⟩) := by
  have e : i.val+1 = j.val := congrArg Fin.val h
  unfold path
  rw [← e,List.take_succ_eq_append_getElem (by omega : i.val < w.length),finish_append]
  simp [finish]

theorem path_proper {w : Word} {n : ℕ} (hn : n ≤ w.length+1) : Proper (path n w) := by
  intro i j h e
  rw [path_next hn i j h] at e
  exact step_ne _ ((add_left_cancel ((add_zero _).trans e)).symm)

theorem path_front (u v : Word) :
    front (m := u.length) (n := v.length) (path _ (u++v)) = path u.length u := by
  funext i
  exact congrArg finish (List.take_append_of_le_length i.isLt.le)

theorem path_back (u v : Word) :
    back (m := u.length) (n := v.length) (path _ (u++v)) =
      fun i => finish u + path v.length v i := by
  funext i
  change finish ((u++v).take (u.length + i.val)) = _
  rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,finish_append]
  rfl

theorem path_sub {r : Rates} (hr : 0 < r.β) (u v : Word) :
    integral r (path (u.length + v.length) (u++v)) ≤
      integral r (path u.length u) * integral r (path v.length v) := by
  have h := integral_sub (m := u.length) (n := v.length) (path _ (u++v)) hr
    (path_proper (by simp))
  rw [path_front,path_back] at h
  have he : Pattern (fun i => finish u + path v.length v i) (path v.length v) :=
    fun _ _ => add_right_inj _
  rwa [he.same_integral] at h

def scaled (r : Rates) (G : ℝ) (n : ℕ) (w : Word) :=
  (36/G)^n * integral r (path n w)

def mass (r : Rates) (G : ℝ) (w : Word) := scaled r G w.length w

theorem integral_nn {C : Type} [DecidableEq C] {n : ℕ} (r : Rates) (x : Fin n → C) :
    0 ≤ integral r x := by
  rw [← events_value]
  exact Clock.past_nn _ _

theorem mass_last (r : Rates) (G : ℝ) (u : Word) (a b : Dir) :
    mass r G (u++[a]) = mass r G (u++[b]) := by
  have e : path (u.length+1) (u++[a]) = path (u.length+1) (u++[b]) := by
    funext i
    simp only [path,List.take_append_of_le_length (by omega : i.val ≤ u.length)]
  rw [mass,mass,List.length_append,List.length_append,List.length_singleton,List.length_singleton,
    scaled,scaled,e]

theorem mass_weight {r : Rates} (hr : 0 < r.β) {G : ℝ} (hg : 0 < G) :
    Weight (mass r G) (mass r G [0]) where
  empty := by
    simp [mass,scaled,integral,Event]
    rfl
  nonneg _ := mul_nonneg (pow_nonneg (by positivity) _) (integral_nn _ _)
  step a := (mass_last r G [] a 0).le
  last := mass_last r G
  sub u v := by
    rw [mass,List.length_append,scaled,mass,mass,scaled,scaled,pow_add,mul_mul_mul_comm
      ((36/G)^u.length) (integral _ _)]
    exact mul_le_mul_of_nonneg_left (path_sub hr u v) (by positivity)

/-- A successful finite return policy controls the time-ordered return integral on every word length. -/
theorem return_bound {r : Rates} (hr : 0 < r.β) {G : ℝ} (hg : 0 < G) {P : Policy}
    {k : ℕ} {lo hi : ℝ} (h : P.Valid (mass r G) k lo hi) (n : ℕ) :
    meanAt n (mass r G) [] ≤ (max (mass r G [0]) 1)^(k+1+1)/lo * hi :=
  (h.window (mass_weight hr hg)).all_lengths (mass_weight hr hg) n



end Mott.Walk
