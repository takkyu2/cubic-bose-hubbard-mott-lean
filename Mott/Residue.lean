module

public import Mott.HopSeries

/-! The regulated double-pole gives the normalized ground-state expectation. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

open Filter

theorem regulator_limit (g : ℝ) (m k : Fock L N) :
    Tendsto (fun ε : ℝ => ε * resolvent L N g (E L N g) ε m k) (𝓝[>] 0)
      (𝓝 (ψ L N g m * ψ L N g k)) := by
  let i := ground L N g
  have hh (j : Fock L N) :
      Tendsto (fun ε : ℝ => ε * (modes L N g m j * modes L N g k j /
          (energies L N g j - E L N g + ε))) (𝓝[>] 0)
        (𝓝 (if j = i then modes L N g m j * modes L N g k j else 0)) := by
    by_cases he : j = i
    · subst j
      rw [ite_eq_left (rfl : i = i)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hp : 0 < ε := hε
      rw [show energies L N g i = E L N g from (E_ground _ _ _).symm,sub_self,zero_add]
      field_simp
    rw [ite_eq_right he]
    have hd := (sub_pos.mpr (mode_gt g he)).ne'
    have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ht.mul ((tendsto_const_nhds
      (x := modes L N g m j * modes L N g k j)).div (ht.const_add (energies L N g j - E L N g))
        (by simpa using hd))
  have ht := tendsto_finsetSum univ (fun j _ => hh j)
  simp only [sum_ite_eq',mem_univ,ite_true] at ht
  simp only [resolvent_apply,mul_sum,← (ψ_properties L N g).2.2.2.2 m k,
    state_ground (ground_le _ _ _)]
  exact ht

theorem residue_pair (g : ℝ) (m : Fock L N) (A : Op L N) :
    Tendsto (fun ε : ℝ =>
      let R := ε • resolvent L N g (E L N g) ε
      (R * A * R) m m) (𝓝[>] 0) (𝓝 ((ψ L N g m)^2 * avg g 0 A)) := by
  have ht (i j : Fock L N) :
      Tendsto (fun ε : ℝ => (ε • resolvent L N g (E L N g) ε) i j) (𝓝[>] 0)
        (𝓝 (ψ L N g i * ψ L N g j)) := regulator_limit g i j
  have hp (j : Fock L N) := (tendsto_finsetSum univ (fun i _ =>
    (ht m i).mul_const (A i j))).mul (ht j m)
  convert tendsto_finsetSum univ (fun j _ => hp j) using 2
  · rfl
  rw [avg_ψ,dotProduct,mul_sum]
  simp only [mulVec,dotProduct,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem residue_norm (g : ℝ) (m : Fock L N) :
    Tendsto (fun ε : ℝ =>
      let R := ε • resolvent L N g (E L N g) ε
      (R * R) m m) (𝓝[>] 0) (𝓝 ((ψ L N g m)^2)) := by
  have he : avg g 0 (1 : Op L N) = 1 := by rw [avg_ψ,one_mulVec,ψ_unit]
  simpa only [Matrix.mul_one,he,mul_one] using residue_pair g m 1

/-- The exterior resolvents cancel against the squared norm, without a
volume-dependent inverse overlap with the unit-occupation configuration. -/
theorem residue_comparison (g : ℝ) (m : Fock L N) (A : Op L N) {C : ℝ}
    (h : ∀ ε : ℝ, 0 < ε →
      let R := resolvent L N g (E L N g) ε
      (R * A * R) m m ≤ C * (R * R) m m) : avg g 0 A ≤ C := by
  have he := residue_pair g m A
  have hn := (residue_norm g m).const_mul C
  have hh : (ψ L N g m)^2 * avg g 0 A ≤ C * (ψ L N g m)^2 := by
    apply le_of_tendsto_of_tendsto he hn
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hp : 0 < ε := hε
    have hb := mul_le_mul_of_nonneg_left (h ε hp) (sq_nonneg ε)
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
    linarith only [hb]
  rw [mul_comm C] at hh
  exact (mul_le_mul_iff_right₀ (pow_pos (ψ_pos _ _) _)).mp hh

end Mott
