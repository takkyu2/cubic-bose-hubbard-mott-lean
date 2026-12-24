module

public import Mott.Optical

/-! The full occupation space and its ground-state projection in the exact sector decomposition. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

namespace Full

/-- Every occupation vector occurs exactly once in the disjoint union of sectors. -/
theorem labels (L : ℕ) :
    Function.Bijective (fun m : (Σ n, Fock L n) => occ m.2) := by
  constructor
  · rintro ⟨n,m⟩ ⟨k,p⟩ h
    change occ m = occ p at h
    have hn : n = k := by simpa only [occupation_sum] using congrArg (fun v => ∑ x, v x) h
    subst k
    have he : m = p := by
      apply Sym.ext
      exact Multiset.ext.mpr fun i => congrFun h i
    cases he; rfl
  intro f
  obtain ⟨u,hu⟩ := (exact_sector f (∑ i, f i)).mpr rfl
  exact ⟨⟨_,u⟩,hu⟩

/-- The occupation basis and the countable Hilbert sum use exactly the same norm. -/
theorem norm_decomposition (z : (Site L → ℕ) → ℂ) (r : ℝ) :
    HasSum (fun a => ‖z a‖^2) r ↔
      HasSum (fun k => ∑ i : Fock L k, ‖z (occ i)‖^2) r := by
  let e := Equiv.ofBijective _ (labels L)
  let f := fun p : (Σ k, Fock L k) => ‖z (occ p.2)‖^2
  rw [← e.hasSum_iff]
  change HasSum f r ↔ HasSum (fun k => ∑ i : Fock L k, f ⟨k,i⟩) r
  constructor
  · intro h
    exact h.sigma (fun k => hasSum_fintype _)
  intro h
  have hs : Summable f := by
    refine (summable_sigma_of_nonneg (f := f) (fun _ => sq_nonneg _)).mpr ⟨fun _ =>
      (hasSum_fintype _).summable,?_⟩
    simpa only [tsum_fintype] using h.summable
  have he := hs.tsum_sigma
  convert hs.hasSum using 1
  simpa only [tsum_fintype,h.tsum_eq] using he.symm

def weight (v : Fock L N → ℂ) := (star v ⬝ᵥ v).re
def form (g m : ℝ) (v : Fock L N → ℂ) :=
  (star v ⬝ᵥ (H L N g).map Complex.ofReal *ᵥ v).re - m*N*weight v
def proj (g : ℝ) (v : Fock L N → ℂ) :=
  (star v ⬝ᵥ (state L N g 0).map Complex.ofReal *ᵥ v).re

theorem weight_nn (v : Fock L N → ℂ) : 0 ≤ weight v := by
  rw [weight,BH.real_size]
  exact add_nonneg (norm_sq_nonneg _) (norm_sq_nonneg _)

/-- The form of the complex Hamiltonian is bounded below on every block. -/
theorem sector (g m : ℝ) (v : Fock L N → ℂ) :
    (E L N g-m*N)*weight v ≤ form g m v := by
  rw [form,weight,BH.real_rayleigh,BH.real_size,sub_mul,mul_add]
  exact sub_le_sub (add_le_add (min_energy (E_le L N g) _) (min_energy (E_le L N g) _)) le_rfl

theorem unit_real {g d : ℝ} (hd : d ≤ neutral L g) (v : Fock L (sites L) → ℝ) :
    (E L (sites L) g+d) * (v ⬝ᵥ v) - d*(v ⬝ᵥ state L (sites L) g 0 *ᵥ v) ≤
      v ⬝ᵥ H L (sites L) g *ᵥ v := by
  have hh (i : Fock L (sites L)) :
      E L (sites L) g+d - d*prob (energies L (sites L) g) 0 i ≤ energies L (sites L) g i := by
    rw [prob_ground (ground_le L (sites L) g)]
    split
    · rename_i hi
      rw [hi,← E_ground]
      linarith
    rename_i hi
    obtain ⟨j,_,hj,hmin⟩ := neutral_attained L g
    linarith only [hd,hj,hmin i (mode_gt g hi)]
  rw [spectral,state,diagonal_form,diagonal_form,← parseval g v,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc,← sub_mul]
  exact mul_le_mul_of_nonneg_right (hh i) (sq_nonneg _)

theorem unit_complex {g d : ℝ} (hd : d ≤ neutral L g) (m : ℝ) (v : Fock L (sites L) → ℂ) :
    (E L (sites L) g - m*sites L + d) * weight v - d*proj g v ≤ form g m v := by
  rw [form,proj,weight,BH.real_rayleigh,BH.real_size,BH.real_rayleigh]
  linarith only [unit_real hd (Complex.re ∘ v),unit_real hd (Complex.im ∘ v)]

/-- A normalized ground state in the full domain of the quadratic form. -/
theorem minimum_attained (L n : ℕ) (g m : ℝ) :
    ∃ z : (k : ℕ) → Fock L k → ℂ, HasSum (fun k => weight (z k)) 1 ∧
      HasSum (fun k => form g m (z k)) (E L n g - m*n) := by
  let z := fun (k : ℕ) (i : Fock L k) => if k = n then (ψ L k g i : ℂ) else 0
  have hw (k : ℕ) : weight (z k) = if k = n then 1 else 0 := by
    rw [weight,BH.real_size]
    by_cases h : k = n
    · subst k
      simp [z,Function.comp_def,ψ_unit]
    simp [z,h,Function.comp_def]
  refine ⟨z,(hasSum_ite_eq n 1).congr_fun hw,(hasSum_ite_eq n _).congr_fun ?_⟩
  intro k
  rw [form,hw,BH.real_rayleigh]
  by_cases h : k = n
  · subst k
    simp [z,Function.comp_def,ψ_eig,dotProduct_smul,ψ_unit]
  simp [h,z,Function.comp_def]

end Full

end Mott
