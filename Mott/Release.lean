module

public import Mott.Mild

/-! Quantitative one-site release at every degree, including zero and parallel edges. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def scale (S : Finset (Site L)) := (Real.sqrt (S.card:ℝ))⁻¹
def coupling (S : Finset (Site L)) (ν r : ℝ) := ν * Real.sqrt (S.card:ℝ) * r

def spring (p : Bool) (r j : ℝ) := if p then lowerSlope r j else 1-padRate
def oldDrive (p : Bool) (j ξ : ℝ) :=
  if p = true ∧ j ≠ 0 then Real.sqrt (3/2) * ξ else 0

variable {S P : Finset (Site L)} {r j g : ℝ}

theorem spring_pos (p : Bool) (hr : r ≤ edgeMax) (hj : 0 ≤ j) (hj' : j ≤ 6) :
    0 < spring p r j := by
  unfold spring padRate
  split
  · linarith only [slope_bound hr hj hj']
  linarith only [u_range.1]

theorem oldDrive_sq (p : Bool) (hr : r ≤ edgeMax) (hj : 0 ≤ j) (hj' : j ≤ 6) (ξ : ℝ) :
    (oldDrive p j ξ)^2 = spring p r j * (fee p r j * ξ^2) := by
  unfold oldDrive fee
  split
  · next h =>
    rw [spring,ite_eq_left h.1,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2),
      ← mul_assoc,mul_div_cancel₀ _ (by linarith only [slope_bound hr hj hj'] :
        lowerSlope r j ≠ 0)]
  ring

theorem coupling_sq (S : Finset (Site L)) (ν : ℕ) (r : ℝ) :
    (coupling S ν r)^2 = (ν:ℝ) * ↑(ν*S.card) * r^2 := by
  simp only [coupling,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_mul]
  ring

theorem scale_sq (h : 0 < S.card) : scale S ^ 2 * S.card = 1 := by
  rw [scale,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),inv_mul_cancel₀ (by positivity)]

variable {T : Rates L} {x : Site L}

theorem Mild.compare (h : Mild T S) (hi : Isolated T x) (hx : x ∉ S) (hp : P ⊆ S)
    (p : Bool) (hr : 0 ≤ r) (hr' : r ≤ edgeMax)
    (ν : ℕ) (hn : ν = 1 ∨ ν = 2) (hk : ν*S.card ≤ 6)
    (hg : Lower (freed T x S (scale S) Refined.u (coupling S ν r)) g) :
    Lower (locked T x P (scale S) (spring p r ↑(ν*P.card))
        (oldDrive p ↑(ν*P.card) (coupling S ν r)))
      (g + earn p ↑(ν*S.card) ↑(ν*P.card)*r^2) := by
  have hn0 : 0 < ν := by omega
  have hn' : (ν:ℝ) = 1 ∨ (ν:ℝ) = 2 := by exact_mod_cast hn
  have hjk := Nat.mul_le_mul_left ν (card_le_card hp)
  have hj : (0:ℝ) ≤ ↑(ν*P.card) := by positivity
  have hj' : (↑(ν*P.card):ℝ) ≤ 6 := by exact_mod_cast hjk.trans hk
  have hs := spring_pos p hr' hj hj'
  rcases eq_empty_or_nonempty S with rfl|hnS
  · have : P = ∅ := subset_empty.mp hp
    subst P
    simp only [card_empty,mul_zero,Nat.cast_zero] at hs
    simp only [card_empty,mul_zero,Nat.cast_zero,coupling,Real.sqrt_zero,zero_mul,oldDrive,
      ne_eq,not_true_eq_false,and_false,ite_false] at hg ⊢
    refine isolated_release hi h.sym h.regular hs (mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg r)) hg
    cases p <;> norm_num [earn,face,Refined.tax]
  have hsn := card_pos.mpr hnS
  have hk1 := Nat.mul_pos hn0 hsn
  have hcal := calibration p _ _ hk1 hjk hk hr hr' hn'
  have he : scale S^2 * P.card = (↑(ν*P.card):ℝ)/↑(ν*S.card) := by
    rw [eq_div_iff (by positivity)]
    push_cast
    linear_combination ((ν:ℝ)*P.card) * scale_sq hsn
  rw [← he] at hcal
  have hf := (fee_bounds p hr' hj hj').1
  have ha : 0 ≤ fee p r ↑(ν*P.card) * ν * ↑(ν*S.card) * r^2 := by positivity
  have hl : fee p r ↑(ν*P.card) * ν * ↑(ν*S.card) * r^2 * scale S^2 * P.card ≤
      12/1000 := by
    refine le_trans (le_of_eq ?_) (correction_bound p hr hr' hj hj' (Nat.cast_nonneg ν)
      (by exact_mod_cast (show ν ≤ 2 by omega)))
    rw [mul_assoc _ (scale S^2),he]
    field_simp
  refine release_step hi hx hp h.sym h.nn h.active (h.bump_regular hp ha hl)
    ?_ (by exact le_trans (Nat.le_mul_of_pos_left _ hn0) hk) (by unfold scale; positivity)
    (scale_sq hsn) ?_ ?_ hs ?_ hcal hg
  · rw [h.weights hp ha]; exact h.localRow
  · rw [coupling_sq]; ring
  · rw [coupling_sq]; field_simp
  rw [oldDrive_sq p hr' hj hj',coupling_sq]
  ring

end Mott.Gas
