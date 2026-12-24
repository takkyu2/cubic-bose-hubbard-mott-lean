module

public import Mott.Adjustment

/-! Quadratic lower bound with all displaced particle hops restored. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {x i j : Site L} {O C A P : Finset (Site L)} {r g : ℝ}

def localSum (O P : Finset (Site L)) : Ops L :=
  ∑ i, onSite i (base O P i)

def bond (O P : Finset (Site L)) (v : Vec L) (e : Edge L) :=
  stepScale O P (src e) * stepScale O P (dst e) * corr v (src e) (dst e)

def wall (r : ℝ) (O P : Finset (Site L)) (v : Vec L) :=
  ip v (localSum O P v) - r * ∑ e, bond O P v e

theorem gas_eval (T : Rates L) (v : Vec L) :
    ip v (gas T v) = ip v (repulse L v) - ∑ i, ∑ j, T i j * corr v i j := by
  simp only [gas,LinearMap.sub_apply,map_sub,LinearMap.sum_apply,map_sum,
    LinearMap.smul_apply,map_smul,smul_eq_mul,mul_apply_eq_comp,cb_ev]

theorem local_eval (O P : Finset (Site L)) (v : Vec L) :
    ip v (localSum O P v) = ip v (repulse L v) - ∑ i, base O P i * corr v i i := by
  simp only [localSum,repulse,onSite,LinearMap.sum_apply,map_sum,LinearMap.sub_apply,
    map_sub,LinearMap.smul_apply,map_smul,smul_eq_mul,corr_at,sum_sub_distrib]

theorem adjust_sum (hd : Disjoint O P) (v : Vec L) :
    0 ≤ ∑ i, ∑ j, ((if i = j ∧ i ∈ P then 6-arc i O else 0) -
        (if i ∈ P ∧ j ∈ P then edge i j else 0))*corr v i j := by
  simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul,ite_and,sum_ite_eq,mem_univ,ite_true]
  have he (i : Site L) :
      (∑ j, if i ∈ P then (if j ∈ P then edge i j*corr v i j else 0) else 0) =
      if i ∈ P then ∑ j ∈ P, edge i j*corr v i j else 0 := by
    by_cases hi : i ∈ P <;> simp [hi]
  simp only [he,← sum_filter,filter_mem_eq_inter,univ_inter,← sub_mul]
  exact sub_nonneg.mpr (inside hd v)

theorem restore_edges (hd : Disjoint O P) (hr : 0 ≤ r) (v : Vec L) :
    ip v (gas (grid r O O P) v) ≤ wall r O P v := by
  have hb : ∑ e, bond O P v e =
      ∑ i, ∑ j, edge i j * (stepScale O P i * stepScale O P j * corr v i j) :=
    sum_bonds (fun i j => stepScale O P i * stepScale O P j * corr v i j)
  rw [gas_eval,wall,hb,local_eval]
  have h := mul_nonneg (show 0 ≤ 3/2*r by positivity) (adjust_sum hd v)
  simp only [grid_adjust hd,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  simp only [mul_sum] at h ⊢
  simp only [mul_assoc] at h ⊢
  linarith only [h]

theorem wall_lower (hg : Refined.gm ≤ g) (hh : 0 ≤ corridor L g)
    (hd : Disjoint A P) (v : Vec L) :
    (g⁻¹*(E L (sites L) g + Bath.bonus g A P) - Refined.u*(((A ∪ P)ᶜ).card:ℝ)) *
      ip v v ≤ wall g⁻¹ (A ∪ P)ᶜ P v := by
  have he : Disjoint (A ∪ P)ᶜ P :=
    disjoint_left.mpr fun _ hI hp => (mem_compl.mp hI) (mem_union_right _ hp)
  exact (start_gas hg hh hd v).trans (restore_edges he (edge_bound hg).1.le v)

end Mott.Gas
