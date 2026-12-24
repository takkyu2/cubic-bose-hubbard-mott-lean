module

public import Mott.Optical

/-! Maximality of the constant mode. Adapted at zero temperature from BH.Observables, allowing side two. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

theorem gamma_positive (hN : 0 < N) (g : ℝ)
    (x y : Site L) : 0 < gamma N g 0 x y := by
  have he (m k : Fock L N) : 0 < state L N g 0 m k := by
    rw [(ψ_properties L N g).2.2.2.2]
    exact mul_pos (ψ_pos _ _) (ψ_pos _ _)
  cases N
  · omega
  next n =>
    let v : Fock L n := pack (fun _ => x)
    have hp (m k : Fock L (n+1)) :
        0 ≤ state L (n+1) g 0 m k * hop (n+1) x y k m :=
      mul_nonneg (he m k).le (hop_nonneg _ _ _ _)
    simp only [gamma,avg,Matrix.trace,diag_apply,Matrix.mul_apply]
    refine sum_pos' (fun m _ => sum_nonneg (fun k _ => hp m k)) ⟨y ::ₛ v,mem_univ _,?_⟩
    refine sum_pos' (fun k _ => hp _ k) ⟨x ::ₛ v,mem_univ _,?_⟩
    rw [ladder_entry]
    exact mul_pos (he _ _) (by positivity)

theorem gamma_psd (L N : ℕ) (g T : ℝ) :
    (Matrix.of (gamma (L := L) N g T)).PosSemidef := by
  let V : Matrix (Site L) (Tag L N) ℝ := Matrix.of (vector N g T)
  have he : Matrix.of (gamma (L := L) N g T) = V * Vᴴ := by
    ext x y
    rw [of_apply,gamma_gram,conjTranspose_eq_transpose_of_trivial];rfl
  exact he ▸ Matrix.posSemidef_self_mul_conjTranspose V


theorem one_body_max (hN : 0 < N) (g : ℝ) (u : Site L → ℝ) :
    u ⬝ᵥ (Matrix.of (gamma N g 0)) *ᵥ u ≤ q L N g 0 * N * (u ⬝ᵥ u) := by
  let Γ := gamma (L := L) N g 0
  let a := q L N g 0 * N
  have he : (∑ x, ∑ y, Γ x y * (u x * u x)) = a * (u ⬝ᵥ u) := by
    simp only [Γ,← sum_mul,gamma_rowsum,← mul_sum,dotProduct,a]
  have hh : (∑ x, ∑ y, Γ x y * (u y * u y)) = a * (u ⬝ᵥ u) := by
    rw [sum_comm,← he]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
      congrArg (· * (u y*u y)) (gamma_symm _ _ _ x y)
  have hs (x y) : 2 * (u x * (Γ x y * u y)) ≤
      Γ x y * (u x * u x) + Γ x y * (u y * u y) := by
    have hp : 0 < Γ x y := gamma_positive hN _ x y
    linarith only [mul_nonneg hp.le (sq_nonneg (u x-u y))]
  have ht := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => hs x y
  rw [show u ⬝ᵥ (Matrix.of (gamma N g 0)) *ᵥ u =
    ∑ x, ∑ y, u x * (Γ x y * u y) by simp only [Matrix.mulVec,dotProduct,of_apply,mul_sum,Γ]]
  simp only [sum_add_distrib,← mul_sum,he,hh] at ht
  change _ ≤ a * (u ⬝ᵥ u)
  simp only [← mul_sum]
  linarith only [ht]



theorem one_body_complex (hn : 0 < N) (g : ℝ) (w : Site L → ℂ) :
    (star w ⬝ᵥ (Matrix.of (gamma N g 0)).map Complex.ofReal *ᵥ w).re ≤
      q L N g 0 * N * (star w ⬝ᵥ w).re := by
  rw [BH.real_rayleigh,BH.real_size,mul_add]
  exact add_le_add (one_body_max hn g _) (one_body_max hn g _)

theorem constant_eigenvector (L N : ℕ) (g : ℝ) :
    let u : Site L → ℝ := fun _ => (Real.sqrt (volume L))⁻¹
    Matrix.of (gamma N g 0) *ᵥ u = (q L N g 0 * N) • u := by
  intro u
  funext x
  simp only [u,mulVec,dotProduct,of_apply,← sum_mul,gamma_rowsum,Pi.smul_apply,smul_eq_mul]

end Mott
