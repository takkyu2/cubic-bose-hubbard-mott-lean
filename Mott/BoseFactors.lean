module

public import Mott.Balance
public import Mott.EndShare

/-! Distribution of all matching multiplicities as square roots and the local background-jump bosonic factor bound. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

open Walk

/-- The physical endpoint and its share per matching. Level zero is a
crossing of a vacancy. -/
def bose (k : ℕ) := Real.sqrt ((k:ℝ)+1)
def ways (k : ℕ) := Real.sqrt ((max 1 k : ℕ) : ℝ)
def bare (k : ℕ) := if 0 < k then Real.sqrt 2 * Real.sqrt (height k) else 1

def changed (b m : ℕ) : ℝ :=
  if m = 0 then bose b else Real.sqrt (3/2*b)

theorem bare_nn (k : ℕ) : 0 ≤ bare k := by
  unfold bare; split <;> positivity

theorem bose_nn (k : ℕ) : 0 ≤ bose k := Real.sqrt_nonneg _
theorem ways_nn (k : ℕ) : 0 ≤ ways k := Real.sqrt_nonneg _

theorem ways_sq (k : ℕ) : ways k * ways k = (max 1 k : ℕ) := by
  rw [ways,Real.mul_self_sqrt]; positivity

theorem bare_sq {k : ℕ} (hk : 0 < k) :
    bare k ^ 2 = ((k:ℝ)+1)/k := by
  rw [bare,ite_eq_left hk,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (height_pos hk).le,
    height]
  field_simp

theorem redistribute_bose (k : ℕ) : bose k = bare k * ways k := by
  by_cases h : 0 < k
  · apply le_antisymm
    all_goals
      apply le_of_sq_le_sq _ (by first | exact bose_nn _ | exact mul_nonneg (bare_nn _) (ways_nn _))
      rw [mul_pow,bare_sq h,sq (ways _),ways_sq,max_eq_right h,bose,Real.sq_sqrt (by positivity),
        div_mul_cancel₀ _ (by positivity)]
  simp [show k = 0 by omega,bose,bare,ways]

/-- Local background-jump bound: in a background jump the full height includes `m` open particles
and b background particles. At least one of the latter is present. -/
theorem L3 {b m : ℕ} (hb : 0 < b ∨ m = 0) :
    bare (m+b) * ways b ≤ changed b m := by
  by_cases hm : m = 0
  · simp [changed,hm,redistribute_bose]
  have hb := hb.resolve_right hm
  rw [changed,ite_eq_right hm]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,bare_sq (by omega : 0 < m+b),sq (ways b),ways_sq,max_eq_right hb,
    Real.sq_sqrt (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have h' : 2 ≤ (↑(m+b:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ m+b by omega)
  linarith

variable {C : Type} {p : V} {w : Wiring V} {D : Film V C} {h : ℕ → C → ℕ}

namespace Film

theorem Runs.normalize (r : D.Runs h) :
    (∏ e, bose (D.level e)) =
      (assignments D.board).card * ∏ e, bare (D.level e) := by
  simp only [redistribute_bose,prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [Fintype.prod_sum_type,r.paired ways,← prod_mul_distrib,r.matchings,Nat.cast_prod]
  exact prod_congr rfl fun j _ => ways_sq _

def inPath (p : V) (w : Wiring V) : Port V → Prop := Sum.elim (live p w) (live p w)

omit [DecidableEq V] in
theorem inPath_iff (p : V) (w : Wiring V) (e : Port V) :
    inPath p w e ↔ live p w (owner w e) := by
  cases e with
  | inl _ => rfl
  | inr j =>
    obtain ⟨i,rfl⟩ := w.surjective j
    rw [owner_sink']
    exact live_step _ _ _

def residualShare (D : Film V C) (p : V) (w : Wiring V) (e : Port V) :=
  if inPath p w e then 1 else ways (spare D.board p w e).card

theorem Runs.residual_factor (r : D.Runs h) (hw : Good D.board w) (p : V) :
    ((extensions D.board (closed p w) w).card : ℝ) = ∏ e, D.residualShare p w e := by
  have he (a : V → Port V) (ha : ∀ i, inPath p w (a i) ↔ live p w i) :
      (∏ i, D.residualShare p w (a i)) =
        ∏ i ∈ closed p w, ways (spare D.board p w (a i)).card := by
    simp [residualShare,closed,prod_filter,ha]
  rw [Fintype.prod_sum_type,he Sum.inl (fun _ => Iff.rfl),he Sum.inr (fun _ => Iff.rfl),
    r.paired_closed hw p ways,← prod_mul_distrib,r.back_card hw,Nat.cast_prod]
  exact prod_congr rfl fun j _ => (ways_sq _).symm

end Film

end Mott.Switching
