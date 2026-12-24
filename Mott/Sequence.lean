module

public import Mott.BackHop

/-! Stepwise comparison on reachable states and the exact charge identity on each chronological cut. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

/-- Compare a concrete list to the abstract recursion, only along its
reachable states. In particular no intermediate Fock configuration has
to be chosen for a forbidden history. -/
theorem lower_score {α σ : Type} (A : Stream.Rules α σ)
    (v : ℕ → σ → Prop) (w : Fin n → α) (amp : Fin n → ℝ) (d : ℕ → ℝ)
    (hs : ∀ i : Fin n, ∀ s, v i s → (0 ≤ amp i / d i ∧ amp i / d i ≤ A.pay s (w i)) ∧
      v (i.val+1) (A.move s (w i)))
    (hf : ∀ s, v n s → (d n)⁻¹ ≤ A.finish s) {z : σ} (hz : v 0 z) :
    (∏ i, amp i) * (∏ t ∈ range (n+1), (d t)⁻¹) ≤ A.score (List.ofFn w) z := by
  induction n generalizing v d z with
  | zero => simpa using hf z hz
  | succ n ih =>
    have h0 := hs 0 z hz
    have h := ih (fun t => v (t+1)) (fun i => w i.succ) (fun i => amp i.succ)
      (fun t => d (t+1)) (fun i => hs i.succ) hf h0.2
    rw [Fin.prod_univ_succ,prod_range_succ',List.ofFn_succ,Stream.Rules.cons]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h h0.1.1).trans
      (mul_le_mul_of_nonneg_right h0.1.2 (A.score_nn _ _)))
    simp only [Fin.val_zero,div_eq_mul_inv]
    ring

theorem occ_injective : Function.Injective (occ (L := L) (N := N)) := by
  intro u v he
  apply Sym.ext
  exact Multiset.ext.mpr fun x => congrFun he x

def surplus (N : ℕ) (f : Site L → ℕ) : ℝ := (↑(∑ c, f c):ℝ) - N

@[simp] theorem surplus_occ (m : Fock L N) :
    surplus n (occ m) = (N:ℝ) - n := by simp [surplus,occupation_sum]

def bill (g μ ε τ : ℝ) (N : ℕ) (f : Site L → ℕ) :=
  physicalCut g μ (E L N g) ε τ (surplus N f) f

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ} {w : Wiring V} {p : V} {x : Route L n}

namespace Ribbon

variable (R : Ribbon D p w x)

theorem charge (r : D.Runs h) (t : ℕ) {m : Fock L N} (hm : occ m = D.back p w t) :
    surplus N (h t) = imbalance (R.cut t) := by
  have he := sum_congr (s₁ := univ) rfl (fun c _ => R.recombine r t c)
  simp only [sum_add_distrib,← hm,occupation_sum,pile_sum,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one,holes_card _ _ (R.ok r t)] at he
  have hh := congrArg (Nat.cast : ℕ → ℝ) he
  simp only [Nat.cast_add] at hh
  unfold surplus imbalance
  linarith

end Ribbon

end Mott.Bath
