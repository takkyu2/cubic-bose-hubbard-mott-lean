module

public import Mott.BoseFactors

/-! Finite erasure inequality at all occupations combining wiring switching, marked endpoint factors, and the wall-retaining background-jump bound with exact multiplicities. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

open Walk Walk.Advance

namespace Film

variable {C : Type} {p : V} {w : Wiring V} {D : Film V C} {h : ℕ → C → ℕ} {e : Port V}

def tagged (D : Film V C) (p : V) (w : Wiring V) (e : Port V) : ℝ :=
  if D.high e then Real.sqrt 2 * endShare D.board p w e else 1

/-- With the ordinary background, the decreasing height factor pays
for every closed endpoint; when the unit-occupation wall is retained, the wall-retaining bound applies instead. -/
theorem ordinary_endpoint {b m : ℕ} (hb : 0 < b ∨ m = 0) :
    bare (m+b) * ways b ≤ bose b := by
  rw [redistribute_bose]
  rcases hb with hb | rfl
  · rw [bare,ite_eq_left (by omega : 0 < m+b),bare,ite_eq_left hb]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (height_anti hb (Nat.le_add_left b m))) (Real.sqrt_nonneg _)) (ways_nn _)
  simp

theorem endpoint {b m : ℕ} (z : Bool) (hb : 0 < b ∨ m = 0) :
    bare (m+b) * ways b ≤ changed b (if z then m else 0) := by
  cases z
  · simpa only [Bool.false_eq_true,ite_false,changed,ite_true] using ordinary_endpoint hb
  exact L3 hb

def combined (D : Film V C) (z : Bool) (p : V) (w : Wiring V) (e : Port V) : ℝ :=
  if inPath p w e then D.tagged p w e
  else changed (spare D.board p w e).card (if z then (line D.board p w e).card else 0)

def fee (D : Film V C) (p : V) (w : Wiring V) (e : Port V) :=
  if relevant D.board p w e then chargeAt D.board p w e else 1

omit [DecidableEq V] in
theorem fee_nn (D : Film V C) (p : V) (w : Wiring V) (e : Port V) : 0 ≤ D.fee p w e := by
  unfold fee
  split
  · exact charge_nn _ _ _ _
  exact zero_le_one

omit [DecidableEq V] in
theorem residualShare_nn (D : Film V C) (p : V) (w : Wiring V) (e : Port V) :
    0 ≤ D.residualShare p w e := by
  unfold residualShare
  split
  · exact zero_le_one
  exact ways_nn _

omit [DecidableEq V] in
theorem Runs.combined_bound (r : D.Runs h) (z : Bool) (hw : Good D.board w) (p : V) (e : Port V) :
    D.residualShare p w e * (bare (D.level e) * D.fee p w e) ≤ D.combined z p w e := by
  have hc := balance D.board p w e
  rw [r.active_card hw] at hc
  rw [residualShare,combined,fee]
  by_cases hl : inPath p w e
  · rw [ite_eq_left hl,one_mul,ite_eq_left hl,tagged]
    by_cases hh : D.high e
    · have he : relevant D.board p w e := ⟨hh,(inPath_iff _ _ _).mp hl⟩
      rw [ite_eq_left he,ite_eq_left hh,bare,ite_eq_left (show 0 < D.level e from hh),mul_assoc,← r.active_card hw e]
      exact mul_le_mul_of_nonneg_left (endShare_bound hw he) (Real.sqrt_nonneg _)
    have he : ¬relevant D.board p w e := fun h => hh h.1
    rw [ite_eq_right he,ite_eq_right hh,bare,ite_eq_right (show ¬ 0 < D.level e from hh),mul_one]
  have hn := mt (inPath_iff p w e).mpr hl
  have he : ¬relevant D.board p w e := fun h => hn h.2
  rw [ite_eq_right hl,ite_eq_right hl,ite_eq_right he,mul_one,mul_comm,← hc]
  apply endpoint
  by_cases hh : D.high e
  · exact Or.inl (card_pos.mpr ⟨_,mem_spare.mpr ⟨hw.owner_hit hh,hn⟩⟩)
  exact Or.inr (by simp [line,r.vanish hw hh])

omit [DecidableEq V] in
theorem full_fee (D : Film V C) (p : V) (w : Wiring V) :
    (∏ e, D.fee p w e) = totalWeight D.board p w := by
  rw [totalWeight,slots,prod_filter]; rfl

theorem self_extension (hw : Good D.board w) (p : V) :
    w ∈ extensions D.board (closed p w) w := (fix_live hw).mpr ⟨hw,fun _ _ => rfl⟩

theorem Runs.erase_bound (r : D.Runs h) (z : Bool) (hw : Good D.board w) (p : V) :
    (∏ e, bare (D.level e)) * totalWeight D.board p w ≤
      (∏ e, D.combined z p w e) / (extensions D.board (closed p w) w).card := by
  have hp : 0 < (extensions D.board (closed p w) w).card := card_pos.mpr ⟨_,self_extension hw p⟩
  rw [le_div_iff₀ (by exact_mod_cast hp),mul_comm (_ * totalWeight _ _ _),
    r.residual_factor hw,← full_fee,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod₀ (fun e _ => mul_nonneg (D.residualShare_nn _ _ _)
    (mul_nonneg (bare_nn _) (D.fee_nn _ _ _))) (fun e _ => r.combined_bound z hw p e)

/-- The physical amplitude of an arbitrary history is bounded by the
sum of open and background factors, giving each open orbit total
multiplicity one regardless of the number of residual matchings. -/
theorem Runs.erase (r : D.Runs h) (z : Bool) (p : V) :
    (∏ e, bose (D.level e)) ≤ ∑ w ∈ assignments D.board,
      (∏ e, D.combined z p w e) / (extensions D.board (closed p w) w).card := by
  rw [r.normalize,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (R1 D.board p) (prod_nonneg fun _ _ => bare_nn _)) ?_
  rw [mul_sum]
  exact sum_le_sum fun w hw => r.erase_bound z (mem_assignments.mp hw) p

end Film

end Mott.Switching
