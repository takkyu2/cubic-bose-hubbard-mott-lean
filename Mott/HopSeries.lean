module

public import Mott.Contact

/-! Positive hopping expansion with a regulator. Weighted contraction uses the physical ground state. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

def transfers (L N : ℕ) := ∑ j, dia L N j
def denom (g b ε : ℝ) (m : Fock L N) := g * pairs m - b + ε

theorem transfers_nn (m n : Fock L N) : 0 ≤ transfers L N m n := by
  rw [transfers,Matrix.sum_apply]
  exact sum_nonneg fun j _ => add_nonneg (forward_nonneg _ _ _) (forward_nonneg _ _ _)

theorem denom_pos {g b ε : ℝ} (hb : b ≤ E L N g) (hε : 0 < ε) (m : Fock L N) :
    0 < denom g b ε m :=
  add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hb.trans (E_trial _ _))) hε

theorem transfer_ψ (g : ℝ) (m : Fock L N) :
    (∑ n, transfers L N m n * ψ L N g n) = (g*pairs m - E L N g)*ψ L N g m := by
  have hh := congrFun (ψ_eig L N g) m
  rw [H,sub_mulVec,Pi.sub_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at hh
  change ((∑ j, dia L N j) *ᵥ ψ L N g) m = _
  linarith only [hh]

def transferStep (g b ε : ℝ) (A : Op L N) : Op L N :=
  Matrix.of fun m k =>
    ((1 : Op L N) m k + ∑ n, transfers L N m n * A n k) / denom g b ε m

def partialGreen (L N : ℕ) (g b ε : ℝ) : ℕ → Op L N :=
  Nat.rec (motive := fun _ => Op L N) 0 (fun _ v => transferStep g b ε v)

theorem pg_zero (L N : ℕ) (g b ε : ℝ) : partialGreen L N g b ε 0 = 0 := rfl
theorem pg_succ (L N : ℕ) (g b ε : ℝ) (j : ℕ) :
    partialGreen L N g b ε (j+1) = transferStep g b ε (partialGreen L N g b ε j) := rfl

theorem resolvent_eq {g b ε : ℝ} (hb : b ≤ E L N g) (hε : 0 < ε) :
    resolvent L N g b ε = transferStep g b ε (resolvent L N g b ε) := by
  ext m k
  have h := congrArg (fun A : Op L N => A m k) (resolvent_pair hb hε).1
  simp only [shift,H,Matrix.sub_mul,Matrix.smul_mul,one_mul,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,diagonal_mul] at h
  rw [transferStep,of_apply,eq_div_iff (denom_pos hb hε m).ne',denom]
  rw [← Matrix.mul_apply,transfers]
  linarith only [h]

theorem transfer_contract {g b ε : ℝ} (hb : b ≤ E L N g) (hε : 0 < ε) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ m : Fock L N, g * pairs m - E L N g ≤ r * denom g b ε m := by
  let f := fun m : Fock L N => (g*pairs m - E L N g)/denom g b ε m
  obtain ⟨i,_,hi⟩ := exists_max_image univ f univ_nonempty
  refine ⟨f i,div_nonneg (sub_nonneg.mpr (E_trial g _)) (denom_pos hb hε _).le,?_,
    fun m => (div_le_iff₀ (denom_pos hb hε m)).mp (hi _ (mem_univ _))⟩
  unfold f
  rw [div_lt_iff₀ (denom_pos hb hε i),denom]
  linarith only [hb,hε]

theorem transfer_error {g b ε r M : ℝ} (hb : b ≤ E L N g) (hε : 0 < ε)
    (hr : ∀ m : Fock L N, g * pairs m - E L N g ≤ r * denom g b ε m)
    (hM : 0 ≤ M) {A C : Op L N} {k : Fock L N}
    (h : ∀ n, |A n k - C n k| ≤ M * ψ L N g n) (m : Fock L N) :
    |transferStep g b ε A m k - transferStep g b ε C m k| ≤ r * M * ψ L N g m := by
  rw [transferStep,transferStep,of_apply,of_apply,← sub_div,add_sub_add_left_eq_sub,
    ← sum_sub_distrib,abs_div,abs_of_pos (denom_pos hb hε m),div_le_iff₀ (denom_pos hb hε m)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n, M * (transfers L N m n * ψ L N g n) := by
      refine sum_le_sum fun n _ => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (transfers_nn _ _),mul_left_comm M]
      exact mul_le_mul_of_nonneg_left (h _) (transfers_nn _ _)
    _ ≤ _ := by
      rw [← mul_sum,transfer_ψ]
      have hh := mul_le_mul_of_nonneg_right (hr m) (mul_nonneg hM (ψ_pos g m).le)
      linarith only [hh]

theorem partial_limit {g b ε : ℝ} (hb : b ≤ E L N g) (hε : 0 < ε) (m k : Fock L N) :
    Tendsto (fun j => partialGreen L N g b ε j m k) atTop (𝓝 (resolvent L N g b ε m k)) := by
  obtain ⟨r,hr0,hr1,hr⟩ := transfer_contract hb hε
  let F := fun i => |resolvent L N g b ε i k| / ψ L N g i
  obtain ⟨i,_,hi⟩ := exists_max_image univ F univ_nonempty
  have hF : 0 ≤ F i := div_nonneg (abs_nonneg _) (ψ_pos g i).le
  have bound (j : ℕ) (x : Fock L N) :
      |partialGreen L N g b ε j x k - resolvent L N g b ε x k| ≤ (r^j*F i)*ψ L N g x := by
    induction j generalizing x with
    | zero =>
      simp only [pg_zero,Matrix.zero_apply,zero_sub,abs_neg,pow_zero,one_mul]
      exact (div_le_iff₀ (ψ_pos g x)).mp (hi _ (mem_univ _))
    | succ j ih =>
      rw [pg_succ,resolvent_eq hb hε,pow_succ',mul_assoc r (r^j)]
      exact transfer_error hb hε hr (by positivity) ih _
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun j => bound j m)
    (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (F i)).mul_const (ψ L N g m))

theorem partial_nonneg {g b ε : ℝ} (hb : b ≤ E L N g) (hε : 0 < ε)
    (j : ℕ) (m k : Fock L N) : 0 ≤ partialGreen L N g b ε j m k := by
  induction j generalizing m with
  | zero => exact le_rfl
  | succ j ih =>
    rw [pg_succ,transferStep,of_apply,Matrix.one_apply]
    refine div_nonneg (add_nonneg ?_ (sum_nonneg fun n _ =>
      mul_nonneg (transfers_nn _ _) (ih n))) (denom_pos hb hε _).le
    split <;> norm_num

theorem resolvent_nonneg {g b ε : ℝ} (hb : b ≤ E L N g) (hε : 0 < ε)
    (m k : Fock L N) : 0 ≤ resolvent L N g b ε m k :=
  ge_of_tendsto (partial_limit hb hε m k) (Eventually.of_forall fun j => partial_nonneg hb hε j m k)

end Mott
