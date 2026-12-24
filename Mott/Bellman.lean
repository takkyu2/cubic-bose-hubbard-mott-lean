module

public import Mott.Price

/-! Monotone integral-valued Bellman iteration and signed-axis symmetry. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Plan.Envelope

variable {a b : Dir} {u v w : Word} {n m i x y k q g s : ℕ} {r : Rates} {G : ℝ}

/-- All words through level n+1. The final decision has one more
observed letter than the averaging level n. -/
def Fits (r : Rates) (G : ℝ) (n : ℕ) (F : Word → ℕ) (w : Word) (x : ℕ) : Prop :=
  0 < x ∧ if w.length ≤ n then
    ∑ a : Dir, F (w++[a]) ≤ 6*x
  else
    ∃ k, 1 ≤ k ∧ k ≤ n+2 ∧ max 0 (cap (mass r G) w k) * F (w.drop k) ≤ x

theorem possible (r : Rates) (G : ℝ) (n : ℕ) (F : Word → ℕ) (w : Word) :
    ∃ x, Fits r G n F w x := by
  by_cases hw : w.length ≤ n
  · refine ⟨(∑ a : Dir, F (w++[a])) + 1, Nat.succ_pos _, ?_⟩
    rw [ite_eq_left hw]
    omega
  obtain ⟨x,hx⟩ := exists_nat_gt (max 0 (cap (mass r G) w 1) * F (w.drop 1))
  refine ⟨x+1,Nat.succ_pos _,?_⟩
  rw [ite_eq_right hw]
  refine ⟨1,le_rfl,by omega,?_⟩
  push_cast
  linarith

def step (r : Rates) (G : ℝ) (n : ℕ) (F : Word → ℕ) (w : Word) : ℕ :=
  Nat.find (possible r G n F w)

variable {F H : Word → ℕ}

theorem fits (r : Rates) (G : ℝ) (n : ℕ) (F : Word → ℕ) (w : Word) :
    Fits r G n F w (step r G n F w) := Nat.find_spec (possible r G n F w)

theorem least (h : Fits r G n F w x) : step r G n F w ≤ x :=
  Nat.find_min' (possible r G n F w) h

theorem mono (r : Rates) (G : ℝ) (n : ℕ) (h : F ≤ H) : step r G n F ≤ step r G n H := by
  intro w
  obtain ⟨hp,hc⟩ := fits r G n H w
  apply least
  refine ⟨hp,?_⟩
  by_cases hw : w.length ≤ n <;> simp only [hw,ite_true,ite_false] at hc ⊢
  · exact le_trans (sum_le_sum fun _ _ => h _) hc
  · obtain ⟨k,hk,hk',hc⟩ := hc
    refine ⟨k,hk,hk',le_trans ?_ hc⟩
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h _)) (le_max_left _ _)

/-- Iteration starts at the positive unit. -/
def run (r : Rates) (G : ℝ) (n : ℕ) :=
  Nat.rec (motive := fun _ => Word → ℕ) (fun _ => 1) (fun _ => step r G n)

@[simp] theorem zero (r : Rates) (G : ℝ) (n : ℕ) (w : Word) : run r G n 0 w = 1 := rfl

theorem succ (r : Rates) (G : ℝ) (n i : ℕ) :
    run r G n (i+1) = step r G n (run r G n i) := rfl

theorem inc (r : Rates) (G : ℝ) (n : ℕ) : Monotone (run r G n) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => exact fun w => (fits r G n _ w).1
  | succ i ih => exact mono r G n ih

theorem pos (r : Rates) (G : ℝ) (n i : ℕ) (w : Word) : 0 < run r G n i w :=
  inc r G n (Nat.zero_le i) w

theorem symmetric (r : Rates) (G : ℝ) (n i : ℕ) (f : Frame) (w : Word) :
    run r G n i (f.act w) = run r G n i w := by
  induction i generalizing w with
  | zero => rfl
  | succ i ih =>
    have he (x : ℕ) : Fits r G n (run r G n i) (f.act w) x ↔ Fits r G n (run r G n i) w x := by
      rw [Fits,Fits,f.length]
      split
      · have ha := Equiv.sum_comp f.letter (fun d => run r G n i (f.act w++[d]))
        have hb (a : Dir) : run r G n i (f.act w++[f.letter a]) = run r G n i (w++[a]) := by
          rw [← Frame.act_one,← Frame.act_append,ih]
        rw [← ha]
        simp only [hb]
      have hd (k : ℕ) : (f.act w).drop k = f.act (w.drop k) := List.map_drop.symm
      simp only [hd,ih,f.cap_eq]
    exact le_antisymm (least ((he _).mpr (fits _ _ _ _ _)))
      (least ((he _).mp (fits _ _ _ _ _)))

theorem average (hw : w.length ≤ n) (h : ∑ a : Dir, run r G n i (w++[a]) ≤ 6*x) :
    run r G n (i+1) w ≤ x := by
  apply least
  constructor
  · have hl := single_le_sum (f := fun d : Dir => run r G n i (w++[d]))
      (fun _ _ => Nat.zero_le _) (mem_univ 0)
    have hp := pos r G n i (w++[0])
    omega
  rw [ite_eq_left hw]
  exact h

theorem row (hw : w.length = n+1) (hk : 1 ≤ k) (hk' : k ≤ n+2)
    (hs : 0 < s) (hx : 0 < x)
    (hp : cap (mass r G) w k * s ≤ q)
    (hy : run r G n i (w.drop k) ≤ y) (hb : q*y ≤ s*x) : run r G n i w ≤ x := by
  apply (inc r G n (Nat.le_succ i) w).trans
  apply least
  refine ⟨hx,?_⟩
  rw [ite_eq_right (by omega : ¬ w.length ≤ n)]
  refine ⟨k,hk,hk',?_⟩
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have he : max 0 (cap (mass r G) w k) * s ≤ q := by
    rw [max_mul_of_nonneg _ _ hs'.le,zero_mul]
    exact max_le (Nat.cast_nonneg _) hp
  apply (mul_le_mul_iff_right₀ hs').mp
  rw [← mul_assoc,mul_comm (s:ℝ)]
  refine (mul_le_mul he (Nat.cast_le.mpr hy) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast hb

end Mott.Walk.Plan.Envelope
