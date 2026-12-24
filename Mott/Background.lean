module

public import Mott.PackJump

/-! Close the canonical background lower bound (`B1_actual`) and the physical line comparison; finite windows enter only afterwards. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {x i j : Site L} {O C A P : Finset (Site L)} {r g : ℝ}

open Bath

variable {m a : Fock L N} {v : Fock L N → ℝ} {e : Edge L}

/-- Canonical background lower bound (`B1_actual`) from the actual homogeneous Hamiltonian at first contact.
The chemical potential comparison over all sectors follows from the
corridor and the replica inequality, including the two endpoints. -/
theorem B1_actual : Bath.Background := by
  intro L g hg hh A P hd v hv
  have hp := Refined.gm_pos.trans_le hg
  have he := wall_lower hg hh hd (pack A P v)
  have ht := pull_back hp hd rfl hv
  exact nonneg_of_mul_nonneg_right ((sub_nonneg.mpr he).trans ht) (inv_pos.mpr hp)

/-- The full open-line bound has no numerical window hypothesis. -/
theorem physical_lines : LineComparison := B1_actual.compare

theorem of_windows (hw : Refined.Windows) :
    ∃ K : ℝ, 0 < K ∧ StripBound K := physical_lines.strip hw

theorem gaps_of_windows (hw : Refined.Windows) (hg : Refined.gm ≤ g) (L : ℕ) :
    123181/10^6 < charge L g ∧ charge L g < neutral L g ∧
      plateau L g ((Refined.left g + Refined.right g)/2)
        (Refined.right g-Refined.left g) := by
  obtain ⟨_,_,h⟩ := of_windows hw
  exact h.gaps hg L

end Mott.Gas
