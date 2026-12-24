module

public import Mott.Stages

/-! Reassemble the homogeneous Bose Hamiltonian exactly in every particle sector and apply first contact. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {x i j : Site L} {O C A P : Finset (Site L)} {r g : ℝ}

open Refined

theorem grid_univ (r : ℝ) (O : Finset (Site L)) (i j : Site L) :
    grid r O univ ∅ i j = (if i = j then u else 0) + r * edge i j := by
  by_cases he : i = j
  · subst j; simp [grid]
  simp [grid,wire,he]

theorem transfer_matrix (L N : ℕ) :
    ∑ i : Site L, ∑ j, edge i j • hop N i j = transfers L N := by
  ext m k
  rw [transfers_eq]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact (sum_bonds (fun i j => hop N i j m k)).symm

theorem canon_full (O : Finset (Site L)) (N : ℕ) (hg : 0 < g) :
    canon (grid g⁻¹ O univ ∅) N =
      g⁻¹ • H L N g - (u*N) • (1 : Op L N) := by
  have hv : g⁻¹ • diagonal (fun m : Fock L N => g*pairs m) = diagonal pairs := by
    ext m k
    by_cases h : m = k
    · subst k; simp [inv_mul_cancel_left₀ hg.ne']
    simp [h]
  have hk : ∑ i, ∑ j, grid g⁻¹ O univ ∅ i j • hop N i j =
      (u*N) • (1 : Op L N) + g⁻¹ • transfers L N := by
    simp only [grid_univ,add_smul,ite_smul,zero_smul,sum_add_distrib,
      sum_ite_eq,mem_univ,ite_true,mul_smul,← smul_sum,number_total,transfer_matrix]
  rw [canon,hk,H,smul_sub,hv,← show transfers L N = ∑ j, dia L N j from rfl]
  abel

theorem complete_gas (hg : gm ≤ g) (hh : 0 ≤ corridor L g) (O : Finset (Site L)) :
    stage g⁻¹ O univ ∅ (g⁻¹ * E L (sites L) g) := by
  have hp := gm_pos.trans_le hg
  rw [stage,card_univ,card_site,show (L+2)^3 = sites L from rfl,sectors]
  intro N v
  rw [canon_full O N hp,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  have he : g⁻¹*E L (sites L) g - u*sites L ≤ g⁻¹*E L N g - u*N := by
    have h := background_lower hg hh N
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_right he (show 0 ≤ v ⬝ᵥ v from sum_nonneg fun i _ => mul_self_nonneg _)).trans ?_
  rw [sub_mul,mul_assoc]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (rayleigh g v) (by positivity)) le_rfl

theorem start_gas (hg : gm ≤ g) (hh : 0 ≤ corridor L g) (hd : Disjoint A P) :
    stage g⁻¹ (A ∪ P)ᶜ (A ∪ P)ᶜ P
      (g⁻¹*(E L (sites L) g + Bath.bonus g A P)) := by
  obtain ⟨hr,hr'⟩ := edge_bound hg
  have h := all_sites hr.le hr' hd (complete_gas hg hh _)
  rw [show g⁻¹*(E L (sites L) g + Bath.bonus g A P) =
    g⁻¹*E L (sites L) g + (ah*A.card+ap*P.card-loss A P)*(g⁻¹)^2 by
    unfold Bath.bonus; rw [div_eq_mul_inv]; ring]
  exact h

end Mott.Gas
