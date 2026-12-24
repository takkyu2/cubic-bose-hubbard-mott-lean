module

public import Mott.Density

/-! Collective modes and their bilinear forms with a common normalization. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

/-- The same prefactor is used for both the full ordinary neighbor set and the initially ordinary subset `O`. -/
def gather (S : Finset (Site L)) (t : ℝ) (a : Site L → Ops L) : Ops L :=
  t • ∑ i ∈ S, a i

variable {S P : Finset (Site L)} {t : ℝ} {u : Vec L}

theorem gather_on (S : Finset (Site L)) (t : ℝ) (a : Site L → Ops L) (u : Vec L) :
    gather S t a u = t • ∑ i ∈ S, a i u := by
  rw [gather,LinearMap.smul_apply,LinearMap.sum_apply]

theorem gather_dual (S : Finset (Site L)) (t : ℝ) {a d : Site L → Ops L}
    (h : ∀ i, Dual (a i) (d i)) : Dual (gather S t a) (gather S t d) :=
  (Dual.sum S (fun i _ => h i)).scale _

theorem gather_pos (S : Finset (Site L)) (ht : 0 ≤ t) {a : Site L → Ops L}
    (h : ∀ i, 0 ≤ a i u) : 0 ≤ gather S t a u := by
  rw [gather_on]; exact smul_nonneg ht (sum_nonneg fun i _ => h i)

theorem gather_ip (S P : Finset (Site L)) (t : ℝ)
    (a d : Site L → Ops L) (u v : Vec L) :
    ip (gather S t a u) (gather P t d v) =
      t^2 * ∑ i ∈ S, ∑ j ∈ P, ip (a i u) (d j v) := by
  rw [gather_on,gather_on,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,map_sum ip,LinearMap.sum_apply]
  simp only [map_sum]

theorem gather_left (S : Finset (Site L)) (t : ℝ)
    (a : Site L → Ops L) (u v : Vec L) :
    ip (gather S t a u) v = t * ∑ i ∈ S, ip (a i u) v := by
  rw [gather_on,map_smul,LinearMap.smul_apply,smul_eq_mul,map_sum,LinearMap.sum_apply]

theorem gather_right (S : Finset (Site L)) (t : ℝ)
    (a : Site L → Ops L) (u v : Vec L) :
    ip u (gather S t a v) = t * ∑ i ∈ S, ip u (a i v) := by
  rw [gather_on,map_smul,smul_eq_mul,map_sum]

theorem bilinear (S P : Finset (Site L)) (t : ℝ)
    (a d : Site L → Ops L) (u v : Vec L) :
    ip u (gather S t a (gather P t d v)) =
      t^2 * ∑ i ∈ S, ∑ j ∈ P, ip u (a i (d j v)) := by
  rw [gather_right,gather_on]
  simp only [map_smul,smul_eq_mul,map_sum,← mul_sum,← mul_assoc,← sq]

theorem product_ip (S P : Finset (Site L)) (t : ℝ)
    (A B : Ops L) (a d : Site L → Ops L) (u v : Vec L) :
    ip (A (gather S t a u)) (B (gather P t d v)) =
      t^2 * ∑ i ∈ S, ∑ j ∈ P, ip (A (a i u)) (B (d j v)) := by
  rw [gather_on,gather_on,map_smul,map_smul,map_sum,map_sum,map_smul,
    LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
    map_sum,LinearMap.sum_apply]
  simp only [map_sum]

theorem gathered_delta (h : P ⊆ S) :
    ∑ i ∈ S, ∑ j ∈ P, sameSite i j = (P.card:ℝ) := by
  rw [sum_comm]
  have he (j : Site L) (hj : j ∈ P) : ∑ i ∈ S, sameSite i j = 1 := by simp [sameSite,h hj]
  rw [sum_congr rfl he]
  simp

def pair (u : Vec L) (t : ℝ) (S P : Finset (Site L)) : ℝ :=
  ip (gather S t b u) (gather P t b u)

theorem pair_eq (u : Vec L) (t : ℝ) (S P : Finset (Site L)) :
    pair u t S P = t^2 * ∑ i ∈ S, ∑ j ∈ P, corr u i j := gather_ip _ _ _ _ _ _ _

theorem corr_comm (u : Vec L) (i j : Site L) : corr u i j = corr u j i := ip_comm _ _
theorem corr_pos (hu : 0 ≤ u) (i j : Site L) : 0 ≤ corr u i j :=
  ip_nn (b_pos _ hu) (b_pos _ hu)

theorem pair_nonneg (hu : 0 ≤ u) (t : ℝ) (S P : Finset (Site L)) : 0 ≤ pair u t S P := by
  rw [pair_eq]
  exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => corr_pos hu _ _)

theorem pair_le (hu : 0 ≤ u) (t : ℝ) (h : P ⊆ S) (U : Finset (Site L)) :
    pair u t P U ≤ pair u t S U := by
  rw [pair_eq,pair_eq]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg h
    fun _ _ _ => sum_nonneg fun _ _ => corr_pos hu _ _) (sq_nonneg _)

theorem pair_swap (u : Vec L) (t : ℝ) (S P : Finset (Site L)) :
    pair u t S P = pair u t P S := ip_comm _ _

theorem pair_upper (hu : ∀ i, corr u i i ≤ 4/3) (t : ℝ) (S : Finset (Site L))
    (ht : t^2*S.card = 1) : pair u t S S ≤ S.card * (4/3:ℝ) := by
  rw [pair_eq]
  refine le_trans (b := t^2 * ∑ _i ∈ S, ∑ _j ∈ S, (4/3:ℝ)) ?_ ?_
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
      (sq_nonneg _)
    have hh := pos (b i u - b j u)
    simp only [map_sub,LinearMap.sub_apply,ip_comm (b j u) (b i u)] at hh
    unfold corr at *
    linarith [hu i,hu j]
  simp only [sum_const,nsmul_eq_mul,← mul_assoc,ht,one_mul,le_refl]

end Mott.Gas
