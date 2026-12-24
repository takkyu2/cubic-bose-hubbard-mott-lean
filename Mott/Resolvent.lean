module

public import Mott.Heat
public import Mott.Neutral

/-! Regulated Green matrix in an exact canonical sector and the residue of its lowest pole. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

def shift (L N : ℕ) (g b ε : ℝ) : Op L N :=
  H L N g - (b-ε) • (1 : Op L N)
def resolvent (L N : ℕ) (g b ε : ℝ) : Op L N :=
  frame g (diagonal fun i => (energies L N g i - b + ε)⁻¹)

theorem shift_frame (L N : ℕ) (g b ε : ℝ) :
    shift L N g b ε = frame g (diagonal fun i => energies L N g i - b + ε) := by
  have he : diagonal (fun i => energies L N g i - b + ε) =
      diagonal (energies L N g) - (b-ε) • (1 : Op L N) := by
    ext i j
    by_cases h : i = j
    · subst j; simp; ring
    simp [h]
  rw [he,frame,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,modes_right,shift,← spectral]

theorem resolvent_pair {g b ε : ℝ} (hb : b ≤ E L N g) (hε : 0 < ε) :
    shift L N g b ε * resolvent L N g b ε = 1 ∧
    resolvent L N g b ε * shift L N g b ε = 1 := by
  have hd (i : Fock L N) : energies L N g i - b + ε ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hb.trans (E_le _ _ _ _))) hε).ne'
  simp only [shift_frame,resolvent,frame_mul,diagonal_mul_diagonal,mul_inv_cancel₀ (hd _),
    inv_mul_cancel₀ (hd _),diagonal_one,and_self]
  simp [frame,modes_right]

theorem resolvent_symm (L N : ℕ) (g b ε : ℝ) :
    (resolvent L N g b ε)ᵀ = resolvent L N g b ε := by
  simp only [resolvent,frame,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

theorem resolvent_apply (g b ε : ℝ) (m k : Fock L N) :
    resolvent L N g b ε m k =
      ∑ i, (modes L N g m i * modes L N g k i) / (energies L N g i - b + ε) := by
  rw [resolvent,frame,Matrix.mul_apply]
  simp only [mul_diagonal,transpose_apply]
  exact sum_congr rfl fun _ _ => by rw [div_eq_mul_inv]; ring

/-- Every diagonal entry diverges at least as the ground-state pole.
The residue can depend on the finite box. -/
theorem resolvent_lower {g ε : ℝ} (hε : 0 < ε) (m : Fock L N) :
    (ψ L N g m)^2 / ε ≤ resolvent L N g (E L N g) ε m m := by
  have he : ψ L N g m * ψ L N g m = mode g (ground L N g) m * mode g (ground L N g) m :=
    ((ψ_properties L N g).2.2.2.2 m m).symm.trans (state_ground (ground_le _ _ _) _ _)
  rw [resolvent_apply,sq,he]
  have h (i : Fock L N) (_ : i ∈ univ) :
      0 ≤ (modes L N g m i * modes L N g m i) / (energies L N g i - E L N g + ε) :=
    div_nonneg (mul_self_nonneg _) (add_nonneg (sub_nonneg.mpr (E_le _ _ _ _)) hε.le)
  have hh := single_le_sum h (mem_univ (ground L N g))
  rw [← E_ground,sub_self,zero_add] at hh
  exact hh

/-- A uniform-in-regulator bound at one occupation vector rules out a pole. -/
theorem exclude_pole {g b : ℝ} {m : Fock L N} (hb : b ≤ E L N g)
    (h : ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → resolvent L N g b ε m m ≤ C) : b < E L N g := by
  refine hb.lt_of_ne fun he => ?_
  obtain ⟨C,hC⟩ := h
  subst b
  have hp := ψ_pos g m
  let ε := (ψ L N g m)^2 / (|C|+1)
  have hε : 0 < ε := by unfold ε; positivity
  have hh := (resolvent_lower hε (g := g) m).trans (hC ε hε)
  rw [show (ψ L N g m)^2/ε = |C|+1 by unfold ε; field_simp] at hh
  linarith only [hh,le_abs_self C]

end Mott
