module

public import Mott.FockSum

/-! The exact grand-canonical excitation threshold for a finite box, on the domain of its quadratic form. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

namespace Full

def margin (L : ℕ) (g m : ℝ) := charge L g/2 - |m - middle L g|

theorem weight_gap {g m : ℝ} (hg : 0 < g) (hd : 0 ≤ margin L g m)
    (hn : N ≠ sites L) :
    E L (sites L) g - m*sites L + margin L g m ≤ E L N g - m*N := by
  have hw : 1 ≤ |(N : ℝ)-sites L| := by
    rcases lt_or_gt_of_ne hn with h|h
    · have he : (N : ℝ)+1 ≤ sites L := by exact_mod_cast Nat.succ_le_of_lt h
      linarith only [he,neg_le_abs ((N:ℝ)-sites L)]
    have he : (sites L:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [he,le_abs_self ((N:ℝ)-sites L)]
  have hw' := mul_le_mul_of_nonneg_left hw hd
  have hm := (le_abs_self ((m-middle L g)*((N:ℝ)-sites L))).trans_eq (abs_mul _ _)
  unfold margin at hw' ⊢
  linarith only [hw',hm,full_plateau L hg N]

theorem margin_le {g : ℝ} (hg : 0 < g) (m : ℝ) : margin L g m ≤ neutral L g := by
  unfold margin
  linarith only [abs_nonneg (m-middle L g),charge_pos L hg,neutral_strict L hg]

/-- The first excitation in the grand-canonical problem is realized in an adjacent sector. -/
theorem margin_exact (L : ℕ) (g m : ℝ) :
    ∃ k : ℕ, (k + 1 = sites L ∨ k = sites L + 1) ∧
      E L k g - m*k = E L (sites L) g - m*sites L + margin L g m := by
  have hp := sites_pos L
  unfold margin
  rcases le_total (middle L g) m with h|h
  · refine ⟨sites L+1,Or.inr rfl,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h),middle,charge,addCost,addCost,
      Nat.sub_add_cancel hp,Nat.cast_add,Nat.cast_one]
    ring
  refine ⟨sites L-1,Or.inl (Nat.sub_add_cancel hp),?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h),middle,charge,addCost,addCost,
    Nat.sub_add_cancel hp,Nat.cast_sub hp,Nat.cast_one]
  ring

/-- Form inequality for arbitrary infinite superpositions. Only a norm and
a finite form value are required. -/
theorem lower {g m b : ℝ} (hg : 0 < g) (hd : 0 ≤ margin L g m)
    (z : (k : ℕ) → Fock L k → ℂ) (hn : HasSum (fun k => weight (z k)) 1)
    (he : HasSum (fun k => form g m (z k)) b) :
    E L (sites L) g - m*sites L + margin L g m*(1-proj g (z (sites L))) ≤ b := by
  let d := margin L g m
  let B := E L (sites L) g - m*sites L
  have hw := (hn.mul_left (B+d)).sub (hasSum_ite_eq (sites L) (d*proj g (z (sites L))))
  have h : (B+d)*1-d*proj g (z (sites L)) ≤ b := by
    refine hasSum_le ?_ hw he
    intro k
    by_cases hk : k = sites L
    · subst k
      rw [ite_eq_left rfl]
      exact unit_complex (margin_le hg m) m _
    rw [ite_eq_right hk,sub_zero]
    exact (mul_le_mul_of_nonneg_right (weight_gap hg hd hk) (weight_nn (z k))).trans
      (sector g m (z k))
  change B+d*(1-proj g (z (sites L))) ≤ b
  linarith only [h]

theorem proj_real (g : ℝ) (v : Fock L N → ℝ) :
    0 ≤ v ⬝ᵥ state L N g 0 *ᵥ v ∧ v ⬝ᵥ state L N g 0 *ᵥ v ≤ v ⬝ᵥ v := by
  rw [state,diagonal_form,← parseval g v]
  constructor
  · refine sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)
    rw [prob_ground (ground_le L N g)]
    split <;> norm_num
  refine sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) ?_
  rw [prob_ground (ground_le L N g)]
  split <;> norm_num

theorem proj_bounds (g : ℝ) {z : (k : ℕ) → Fock L k → ℂ}
    (hn : HasSum (fun k => weight (z k)) 1) :
    proj g (z (sites L)) ∈ Set.Icc 0 1 := by
  have hw : weight (z (sites L)) ≤ 1 := le_hasSum hn _ (fun _ _ => weight_nn _)
  refine ⟨?_,le_trans ?_ hw⟩
  · rw [proj,BH.real_rayleigh]
    exact add_nonneg (proj_real _ _).1 (proj_real _ _).1
  rw [proj,BH.real_rayleigh,weight,BH.real_size]
  exact add_le_add (proj_real _ _).2 (proj_real _ _).2

theorem margin_eq (L : ℕ) (g m : ℝ) :
    margin L g m = min (m-addCost L (sites L-1) g) (addCost L (sites L) g-m) := by
  have hp := sites_pos L
  rw [margin,middle,charge,addCost,addCost,Nat.sub_add_cancel hp]
  rw [abs_eq_max_neg]
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem plateau_iff {g : ℝ} (hg : 0 < g) (m : ℝ) :
    0 ≤ margin L g m ↔ ∀ (z : (k : ℕ) → Fock L k → ℂ) (b : ℝ),
      HasSum (fun k => weight (z k)) 1 → HasSum (fun k => form g m (z k)) b →
        E L (sites L) g - m*sites L ≤ b := by
  constructor
  · intro hd z b hn he
    exact (le_add_of_nonneg_right (mul_nonneg hd (sub_nonneg.mpr (proj_bounds g hn).2))).trans
      (lower hg hd z hn he)
  intro h
  obtain ⟨k,_,he⟩ := margin_exact L g m
  obtain ⟨z,hn,hb⟩ := minimum_attained L k g m
  linarith only [he,h z _ hn hb]

end Full

/-- Full Fock-space grand-canonical gap theorem over all unbounded site occupations and all
normalized complex superpositions of finite grand energy: the unit-filling ground state minimizes
the grand energy if and only if the chemical potential lies in the finite-box plateau, and on
that plateau achieves optimal spectral margin equal to the distance to the nearer endpoint. -/
theorem grand_gap (L : ℕ) {g : ℝ} (hg : 0 < g) (m : ℝ) :
    let n := sites L
    let e := E L n g - m*n
    let d := min (m - addCost L (n-1) g) (addCost L n g - m)
    let W := fun (z : (k : ℕ) → Fock L k → ℂ) k => (star (z k) ⬝ᵥ z k).re
    let F := fun (z : (k : ℕ) → Fock L k → ℂ) k => (star (z k) ⬝ᵥ (H L k g).map Complex.ofReal *ᵥ z k).re - m*k*W z k
    let P := fun (z : (k : ℕ) → Fock L k → ℂ) =>
      (star (z n) ⬝ᵥ (state L n g 0).map Complex.ofReal *ᵥ z n).re
    Function.Bijective (fun s : (Σ k, Fock L k) => occ s.2) ∧
    (∀ (v : (Site L → ℕ) → ℂ) r, HasSum (fun a => ‖v a‖^2) r ↔
      HasSum (fun k => ∑ i : Fock L k, ‖v (occ i)‖^2) r) ∧
    (∃ z, HasSum (W z) 1 ∧ HasSum (F z) e) ∧
    (∃ k, (k+1 = n ∨ k = n+1) ∧ E L k g - m*k = e+d) ∧
    (0 ≤ d ↔ ∀ z b, HasSum (W z) 1 → HasSum (F z) b → e ≤ b) ∧
    (0 ≤ d → ∀ z b, HasSum (W z) 1 → HasSum (F z) b →
      P z ∈ Set.Icc 0 1 ∧ e+d*(1-P z) ≤ b) := by
  dsimp only
  rw [← Full.margin_eq]
  exact ⟨Full.labels L,Full.norm_decomposition,Full.minimum_attained _ _ _ _,
    Full.margin_exact L g m,Full.plateau_iff hg m,
    fun h z b hn he => ⟨Full.proj_bounds g hn, Full.lower hg h z hn he⟩⟩

end Mott
