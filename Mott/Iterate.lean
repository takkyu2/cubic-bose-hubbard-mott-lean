module

public import Mott.Bellman

/-! Empty-word boundedness yields a positive finite-window certificate. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Plan.Envelope

variable {a b : Dir} {u v w : Word} {n m i x y k q g s : ℕ} {r : Rates} {G : ℝ}

theorem propagate (hx : ∀ i, run r G n i [] ≤ x) (hw : w.length ≤ n+1) (i : ℕ) :
    run r G n i w ≤ 6^w.length * x := by
  induction w using List.reverseRecOn generalizing i with
  | nil => simpa using hx i
  | append_singleton w a ih =>
    rw [List.length_append,List.length_singleton] at hw ⊢
    have h := (fits r G n (run r G n i) w).2
    rw [ite_eq_left (by omega : w.length ≤ n)] at h
    have hl := single_le_sum (f := fun d : Dir => run r G n i (w++[d]))
      (fun _ _ => Nat.zero_le _) (mem_univ a)
    rw [pow_succ',mul_assoc]
    exact (hl.trans h).trans (Nat.mul_le_mul_left _ (ih (by omega) (i+1)))

theorem tree (n : ℕ) : ∃ t : Finset Word, ∀ w : Word, w ∈ t ↔ w.length ≤ n := by
  induction n with
  | zero => exact ⟨{[]},by simp⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨insert [] (univ.biUnion fun d : Dir => t.image (d :: ·)),?_⟩
    rintro (_|⟨d,w⟩) <;> simp [ht]

theorem steady (hx : ∀ i, run r G n i [] ≤ x) :
    ∃ i, ∀ w : Word, w.length ≤ n+1 → Fits r G n (run r G n i) w (run r G n i w) := by
  obtain ⟨t,ht⟩ := tree (n+1)
  let S (i : ℕ) := ∑ w ∈ t, run r G n i w
  have hm (i : ℕ) : S i ≤ ∑ w ∈ t, 6^w.length * x :=
    sum_le_sum (fun w hw => propagate hx ((ht w).mp hw) i)
  obtain ⟨i,hi⟩ : ∃ i, S (i+1) ≤ S i := by
    by_contra! hn
    have ha (i : ℕ) : i ≤ S i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (hn i))
    exact Nat.not_succ_le_self _ ((ha _).trans (hm _))
  refine ⟨i,fun w hw => ?_⟩
  have he : run r G n (i+1) w = run r G n i w := by
    have hl := inc r G n (Nat.le_succ i)
    refine le_antisymm (le_of_not_gt fun hg => ?_) (hl w)
    exact (not_lt.mpr hi) (sum_lt_sum (fun z _ => hl z) ⟨w,(ht w).mpr hw,hg⟩)
  conv => rhs; rw [← he]
  exact fits _ _ _ _ _

variable {F : Word → ℕ}

theorem cost_avg (h : ∀ w : Word, w.length ≤ n+1 → Fits r G n F w (F w)) (hw : w.length ≤ n) :
    avg (fun d => F (w++[d])) ≤ (F w:ℝ) := by
  have hs := (h w (by omega)).2
  rw [ite_eq_left hw] at hs
  rw [avg,div_le_iff₀ (by norm_num),mul_comm]
  exact_mod_cast hs

theorem project (h : ∀ w : Word, w.length ≤ n+1 → Fits r G n F w (F w)) (hw : w.length ≤ n) :
    meanAt n (fun v => F v) w ≤ F w := by
  suffices ∀ j, ∀ u : Word, u.length + j = n →
      meanAt n (fun v => F v) u ≤ F u from this _ w (Nat.add_sub_cancel' hw)
  intro j
  induction j with
  | zero =>
    intro u hu
    rw [meanAt_self _ (by omega)]
  | succ j ih =>
    intro u hu
    rw [meanAt_step _ (by omega)]
    exact (avg_le fun d => ih (u++[d]) (by simp; omega)).trans (cost_avg h (by omega))

/-- Uniform boundedness at the empty word is enough for an exact real window.
There is no appeal to convergence of numerical iterates or to a tolerance. -/
theorem certified (hx : ∀ i, run r G n i [] ≤ x) : Certified r G := by
  obtain ⟨i,hi⟩ := steady hx
  let F : Val := fun w => run r G n i w
  refine ⟨F,F,n,1,((6^n*x : ℕ) : ℝ),by norm_num,?_,?_,?_⟩
  · intro w hw
    have he := propagate hx (w := w) (by omega) i
    rw [hw] at he
    have hp : 1 ≤ run r G n i w := pos _ _ _ _ _
    unfold F
    exact ⟨by exact_mod_cast hp, by exact_mod_cast he⟩
  · intro w hw
    have he := (hi w hw.le).2
    rw [ite_eq_right (by omega : ¬ w.length ≤ n)] at he
    obtain ⟨k,hk,hk',he⟩ := he
    refine ⟨k,hk,hk',le_trans ?_ he⟩
    rw [mul_comm]
    have hm := project (w := w.drop k) hi (by rw [List.length_drop]; omega)
    have hp : 0 ≤ meanAt n F (w.drop k) := by
      rw [← meanAt_const n 0 (w.drop k)]
      exact meanAt_le (fun u _ => by unfold F; positivity) (by rw [List.length_drop]; omega)
    rw [mul_comm]
    exact mul_le_mul (le_max_right _ _) hm hp (le_max_left _ _)
  · exact fun _ hw => cost_avg hi hw.le

end Mott.Walk.Plan.Envelope
