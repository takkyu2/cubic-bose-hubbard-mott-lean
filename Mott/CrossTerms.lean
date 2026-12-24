module

public import Mott.Correction

/-! Separate diagonal mass and positive coherences and compare the initially ordinary neighbor subset `O`. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

variable {S P : Finset (Site L)} {T : Rates L} {t η q μ e f lam : ℝ} {v : Vec L}

def weighted (S : Finset (Site L)) (t : ℝ) (a : Site L → ℝ) := t^2 * ∑ i ∈ S, a i
def cross (v : Vec L) (S : Finset (Site L)) (t : ℝ) :=
  weighted S t fun i => ∑ j ∈ S.erase i, corr v i j
def localMass (v : Vec L) (S : Finset (Site L)) (t : ℝ) :=
  weighted S t fun i => corr v i i
def excess (v : Vec L) (S : Finset (Site L)) (t : ℝ) := weighted S t (surplus v)

theorem weighted_mono {a d : Site L → ℝ} (h : ∀ x ∈ S, a x ≤ d x) :
    weighted S t a ≤ weighted S t d := mul_le_mul_of_nonneg_left (sum_le_sum h) (sq_nonneg _)

theorem weighted_const (S : Finset (Site L)) (t k : ℝ) :
    weighted S t (fun _ => k) = t^2 * S.card * k := by
  rw [weighted,sum_const,nsmul_eq_mul,mul_assoc]

theorem weighted_add (S : Finset (Site L)) (t : ℝ) (a d : Site L → ℝ) :
    weighted S t (fun i => a i + d i) = weighted S t a + weighted S t d := by
  rw [weighted,sum_add_distrib,mul_add]; rfl

theorem weighted_scale (S : Finset (Site L)) (t k : ℝ) (a : Site L → ℝ) :
    weighted S t (fun i => k*a i) = k * weighted S t a := by
  rw [weighted,← mul_sum,mul_left_comm,weighted]

theorem weighted_sub (S : Finset (Site L)) (t : ℝ) (a d : Site L → ℝ) :
    weighted S t (fun i => a i - d i) = weighted S t a - weighted S t d := by
  rw [weighted,sum_sub_distrib,mul_sub]; rfl

theorem total_lower {g : Site L → Site L → ℝ} {a : Site L → ℝ} {k : ℝ}
    (hd : ∀ i ∈ S, a i ≤ g i i)
    (ho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → k*corr v i j ≤ g i j) (t : ℝ) :
    weighted S t a + k*cross v S t ≤ total S t g := by
  rw [weighted,cross,weighted,mul_left_comm k,← mul_add,total,mul_sum,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (sq_nonneg _)
  rw [← add_sum_erase _ _ hi,mul_sum]
  exact add_le_add (hd i hi) (sum_le_sum fun j hj =>
    ho _ hi _ (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)

theorem cross_nn (hv : 0 ≤ v) (S : Finset (Site L)) (t : ℝ) : 0 ≤ cross v S t :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => corr_pos hv _ _)

theorem excess_nn (hu : ip v v = 1) (S : Finset (Site L)) (t : ℝ) : 0 ≤ excess v S t :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => surplus_nn hu _)

theorem pair_split (hP : P ⊆ S) (v : Vec L) (t : ℝ) :
    pair v t S P = localMass v P t + weighted P t (fun i => ∑ j ∈ S.erase i, corr v i j) := by
  rw [pair_swap,pair_eq,localMass,weighted,weighted,← mul_add,← sum_add_distrib]
  exact congrArg (t^2*·) (sum_congr rfl fun i hi => (add_sum_erase _ _ (hP hi)).symm)

theorem mass_cross (v : Vec L) (S : Finset (Site L)) (t : ℝ) :
    pair v t S S = localMass v S t + cross v S t := pair_split (Subset.refl _) _ _

theorem old_cross (hP : P ⊆ S) (hv : 0 ≤ v) (t : ℝ) :
    pair v t S P ≤ localMass v P t + cross v S t := by
  rw [pair_split hP,cross,weighted,weighted]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hP fun _ _ _ => sum_nonneg fun _ _ => corr_pos hv _ _)
    (sq_nonneg _))

theorem mass_cap (hc : ∀ i, corr v i i ≤ 4/3) (P : Finset (Site L)) (t : ℝ) :
    localMass v P t ≤ t^2*P.card*(4/3) := by
  rw [← weighted_const]; exact weighted_mono fun _ _ => hc _

theorem mass_excess (hP : P ⊆ S) (hu : ip v v = 1) (t : ℝ) :
    localMass v P t ≤ t^2*P.card + excess v S t := by
  have he : excess v P t ≤ excess v S t :=
    mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hP
      (fun _ _ _ => surplus_nn hu _)) (sq_nonneg _)
  have hm (i : Site L) : corr v i i ≤ 1 + surplus v i := by
    unfold surplus; linarith only [prob_nn v i 0]
  refine le_trans (weighted_mono (d := fun i => 1 + surplus v i) fun _ _ => hm _) ?_
  rw [weighted_add,weighted_const,mul_one]
  exact add_le_add le_rfl he

theorem weighted_mark (hP : P ⊆ S) (t : ℝ) (a : Site L → ℝ) :
    weighted S t (fun i => if i ∈ P then a i else 0) = weighted P t a := by
  rw [weighted,weighted,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hP]

end Mott.Gas
