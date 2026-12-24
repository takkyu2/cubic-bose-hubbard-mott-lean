module

public import Mott.Words

/-! A certificate on a fixed window controls the weighted walk at all lengths. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

structure Weight (A : Val) (Q : ℝ) : Prop where
  empty : A [] = 1
  nonneg : ∀ w, 0 ≤ A w
  step : ∀ a, A [a] ≤ Q
  sub : ∀ u v, A (u++v) ≤ A u * A v
  last : ∀ u a b, A (u++[a]) = A (u++[b])

variable {A : Val} {Q : ℝ}

theorem Weight.le_pow (h : Weight A Q) (w : Word) : A w ≤ Q^w.length := by
  induction w with
  | nil => simp [h.empty]
  | cons a w ih =>
    rw [List.length_cons,pow_succ']
    exact (h.sub [a] w).trans (mul_le_mul (h.step a) ih (h.nonneg w)
      ((h.nonneg [a]).trans (h.step a)))

theorem Weight.peel (h : Weight A Q) (n : ℕ) (u v : Word) :
    fill n A (u++v) ≤ A u * fill n A v := by
  induction n generalizing v with
  | zero => exact h.sub u v
  | succ n ih =>
    rw [fill_step,fill_step,← avg_const_mul]
    exact avg_le fun _ => by rw [List.append_assoc]; exact ih _

def cap (A : Val) (w : Word) (k : ℕ) : ℝ := A ((w.take (k-1))++[0])

theorem Weight.prefix_cap (h : Weight A Q) {w : Word} {k : ℕ} (hk : 1 ≤ k)
    (hw : k ≤ w.length) : cap A w k = A (w.take k) := by
  rcases k with _|k
  · omega
  have he := List.take_succ_eq_append_getElem (l := w) (i := k) (by omega)
  rw [he,cap,Nat.add_sub_cancel]
  exact h.last _ _ _

theorem Weight.drop (h : Weight A Q) {n k : ℕ} {w : Word}
    (hn : w.length < n) (hk : 1 ≤ k) (hw : k ≤ w.length+1) :
    meanAt n A w ≤ cap A w k * meanAt (n-k) A (w.drop k) := by
  by_cases he : k ≤ w.length
  · rw [h.prefix_cap hk he,meanAt,meanAt,List.length_drop,
      show n-k-(w.length-k) = n-w.length by omega]
    have hp := h.peel (n-w.length) (w.take k) (w.drop k)
    rwa [List.take_append_drop] at hp
  rw [show k = w.length+1 by omega,List.drop_eq_nil_of_le (by omega),meanAt_step A hn,cap,
    Nat.add_sub_cancel,List.take_length]
  rw [← avg_const (A (w++[0]) * meanAt (n-(w.length+1)) A [])]
  apply avg_le
  intro a
  rw [← h.last w a 0,meanAt,List.length_append,List.length_singleton,meanAt,List.length_nil,
    Nat.sub_zero]
  simpa only [List.append_nil] using h.peel (n-(w.length+1)) (w++[a]) []

structure Window (A f cost : Val) (r : ℕ) (lo hi : ℝ) : Prop where
  pos : 0 < lo
  bounds : ∀ w : Word, w.length = r → lo ≤ f w ∧ f w ≤ hi
  pay : ∀ w : Word, w.length = r+1 →
    ∃ k, 1 ≤ k ∧ k ≤ r+2 ∧ cap A w k * meanAt r f (w.drop k) ≤ cost w
  average : ∀ w : Word, w.length = r → avg (fun a => cost (w++[a])) ≤ f w

variable {f cost : Val} {r : ℕ} {lo hi : ℝ}

theorem Window.lower (h : Window A f cost r lo hi) {w : Word} (hw : w.length ≤ r) :
    lo ≤ meanAt r f w :=
  (meanAt_const r lo w).symm.le.trans (meanAt_le (fun _ h' => (h.bounds _ h').1) hw)

theorem Window.upper (h : Window A f cost r lo hi) {w : Word} (hw : w.length ≤ r) :
    meanAt r f w ≤ hi :=
  (meanAt_le (h := fun _ => hi) (fun _ h' => (h.bounds _ h').2) hw).trans_eq (meanAt_const _ _ _)

theorem Window.conditioned (h : Window A f cost r lo hi) (ha : Weight A Q)
    (n : ℕ) (w : Word) (hw : w.length ≤ r) (hn : w.length ≤ n) :
    meanAt n A w ≤ ((max Q 1)^(r+1)/lo) * meanAt r f w := by
  let b := (max Q 1)^(r+1)/lo
  have hb : 0 ≤ b := div_nonneg (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _) h.pos.le
  change meanAt n A w ≤ b * meanAt r f w
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hsmall : n ≤ r+1
    · have hl : meanAt n A w ≤ (max Q 1)^(r+1) := by
        rw [← meanAt_const n ((max Q 1)^(r+1)) w]
        apply meanAt_le _ hn
        intro t ht
        refine (ha.le_pow t).trans ?_
        rw [ht]
        exact (pow_le_pow_left₀ ((ha.nonneg [0]).trans (ha.step 0)) (le_max_left _ _) n).trans
          (pow_le_pow_right₀ (le_max_right _ _) hsmall)
      exact hl.trans (calc
        _ = b * lo := (div_mul_cancel₀ _ h.pos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (h.lower hw) hb)
    have hstep (v : Word) (hv : v.length = r+1) : meanAt n A v ≤ b * cost v := by
      obtain ⟨k,hk,hk',hc⟩ := h.pay v hv
      refine (ha.drop (n := n) (w := v) (by omega) hk (by omega)).trans ?_
      have hi := ih (n-k) (by omega) (v.drop k) (by rw [List.length_drop]; omega)
        (by rw [List.length_drop]; omega)
      refine (mul_le_mul_of_nonneg_left hi (ha.nonneg _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hc hb
    have hroot (v : Word) (hv : v.length = r) : meanAt n A v ≤ b * meanAt r f v := by
      rw [meanAt_step _ (by omega),meanAt_self f hv]
      refine le_trans (b := avg (fun a => b * cost (v++[a]))) ?_ ?_
      · exact avg_le fun a => hstep _ (by simp [hv])
      rw [avg_const_mul]
      exact mul_le_mul_of_nonneg_left (h.average _ hv) hb
    suffices ∀ j, ∀ u : Word, u.length+j = r → meanAt n A u ≤ b * meanAt r f u from
      this (r-w.length) w (by omega)
    intro j
    induction j with
    | zero => intro u hu; exact hroot _ (by omega)
    | succ j hj =>
      intro u hu
      rw [meanAt_step _ (by omega),meanAt_step f (by omega),← avg_const_mul]
      exact avg_le fun a => hj _ (by simp; omega)

/-- A finite-window inequality implies the uniform walk bound for all lengths, including lengths shorter than the look-ahead. -/
theorem Window.all_lengths (h : Window A f cost r lo hi) (ha : Weight A Q) (n : ℕ) :
    meanAt n A [] ≤ ((max Q 1)^(r+1)/lo) * hi :=
  (h.conditioned ha n [] (Nat.zero_le _) (Nat.zero_le _)).trans
    (mul_le_mul_of_nonneg_left (h.upper (Nat.zero_le _))
      (div_nonneg (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _) h.pos.le))

end Mott.Walk
