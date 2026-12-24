module

public import Mott.Resolvent
public import Mott.Replica

/-! The inverse on the orthogonal complement of the ground state in the current response. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Response

variable {L N : ℕ}

def red (L N : ℕ) (g : ℝ) := resolvent L N g (E L N g) 0

theorem ground_mode (L N : ℕ) (g : ℝ) :
    ∃ r : ℝ, mode g (ground L N g) = r • ψ L N g ∧ r^2 = 1 := by
  obtain ⟨r,hr⟩ := (ψ_properties L N g).2.2.2.1 _ (by rw [mode_eigen,E_ground])
  refine ⟨r,hr,?_⟩
  have hm := mode_unit g (ground L N g)
  rw [hr,smul_dotProduct,dotProduct_smul,ψ_unit] at hm
  simpa only [smul_eq_mul,mul_one,sq] using hm

theorem ground_index {g : ℝ} {i : Fock L N} (hi : energies L N g i = E L N g) :
    i = ground L N g := min_unique (fun k => hi.trans_le (E_le _ _ _ k)) (ground_le _ _ _)

theorem perp_coord {g : ℝ} {v : Fock L N → ℝ} (hv : ψ L N g ⬝ᵥ v = 0)
    {i : Fock L N} (hi : energies L N g i = E L N g) :
    ((modes L N g)ᵀ *ᵥ v) i = 0 := by
  rw [ground_index hi]
  obtain ⟨r,hr,_⟩ := ground_mode L N g
  change mode g (ground L N g) ⬝ᵥ v = _
  rw [hr,smul_dotProduct,hv,smul_zero]

theorem red_eq {g : ℝ} {v : Fock L N → ℝ} (hv : ψ L N g ⬝ᵥ v = 0) :
    H L N g *ᵥ red L N g *ᵥ v - E L N g • (red L N g *ᵥ v) = v := by
  have h : shift L N g (E L N g) 0 *ᵥ red L N g *ᵥ v = v := by
    rw [mulVec_mulVec,shift_frame,red,resolvent,frame_mul,diagonal_mul_diagonal,frame,
      ← mulVec_mulVec,← mulVec_mulVec]
    have he : (diagonal (fun i => (energies L N g i - E L N g + 0) *
          (energies L N g i - E L N g + 0)⁻¹)) *ᵥ (modes L N g)ᵀ *ᵥ v =
        (modes L N g)ᵀ *ᵥ v := by
      funext i
      rw [mulVec_diagonal,add_zero]
      by_cases hi : energies L N g i = E L N g
      · rw [perp_coord hv hi,mul_zero]
      rw [mul_inv_cancel₀ (sub_ne_zero.mpr hi),one_mul]
    rw [he,mulVec_mulVec,modes_right,one_mulVec]
  rwa [shift,sub_zero,sub_mulVec,smul_mulVec,one_mulVec] at h

theorem red_form (g : ℝ) (v w : Fock L N → ℝ) :
    v ⬝ᵥ red L N g *ᵥ w = ∑ i, (((modes L N g)ᵀ *ᵥ v) i * ((modes L N g)ᵀ *ᵥ w) i)
      / (energies L N g i - E L N g) := by
  rw [red,resolvent,frame,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal,add_zero,div_eq_mul_inv]; ring

theorem red_symm (g : ℝ) (u v : Fock L N → ℝ) :
    u ⬝ᵥ red L N g *ᵥ v = v ⬝ᵥ red L N g *ᵥ u := by
  rw [red,dotProduct_mulVec,← mulVec_transpose,resolvent_symm,dotProduct_comm]

theorem drude_form (L N : ℕ) (g : ℝ) (j : Axis) :
    drude L N g 0 j =
      (avg g 0 (dia L N j) - 2 * ((skew L N j *ᵥ ψ L N g) ⬝ᵥ
        red L N g *ᵥ skew L N j *ᵥ ψ L N g)) / volume L := by
  have hs (k : Fock L N) (hk : energies L N g k = energies L N g (ground L N g)) :
      k = ground L N g := ground_index (hk.trans (E_ground _ _ _).symm)
  have hz := zero_loss _ (ground_le L N g) hs (rotate_skew L N g j)
  simp only [staticLine,div_zero,zero_mul,ite_self,add_zero,← E_ground] at hz
  change (avg g 0 _ - ∑ i, ∑ k, line (energies L N g) 0 (rotate g (skew L N j)) i k) / _ = _
  rw [hz,red_form]
  congr 3
  obtain ⟨r,hr,hr'⟩ := ground_mode L N g
  refine sum_congr rfl fun i _ => ?_
  rw [rotate,sandwich_entry]
  change (mode g (ground L N g) ⬝ᵥ skew L N j *ᵥ mode g i)^2 / _ =
    ((mode g i ⬝ᵥ skew L N j *ᵥ ψ L N g) * (mode g i ⬝ᵥ skew L N j *ᵥ ψ L N g)) / _
  rw [skew_pair,hr,mulVec_smul,dotProduct_smul,smul_eq_mul,neg_sq,mul_pow,hr',one_mul,sq]

theorem red_relief (g : ℝ) (u v : Fock L N → ℝ) (hv : ψ L N g ⬝ᵥ v = 0) :
    (H L N g *ᵥ u - E L N g • u) ⬝ᵥ red L N g *ᵥ v = u ⬝ᵥ v := by
  conv_rhs => rw [← red_eq hv]
  rw [sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct]
  congr 1
  rw [dotProduct_mulVec u,← mulVec_transpose,H_symm]

end Mott.Response
