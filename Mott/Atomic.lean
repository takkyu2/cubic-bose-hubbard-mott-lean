module

public import Mott.Exclusion

/-! Sector continuity and branch selection estimates, with no thermodynamic limit. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

theorem ψ_energy (L N : ℕ) (g : ℝ) : ψ L N g ⬝ᵥ H L N g *ᵥ ψ L N g = E L N g := by
  rw [ψ_eig,dotProduct_smul,ψ_unit,smul_eq_mul,mul_one]

theorem ψ_mass (L N : ℕ) (g : ℝ) : ∑ m, (ψ L N g m)^2 = 1 := by
  simpa only [dotProduct,sq] using ψ_unit L N g

theorem unit_avg_le {a M : ℝ} (g : ℝ) (f : Fock L N → ℝ)
    (h : ∀ m, a * f m ≤ M) : ∑ m, a * f m * (ψ L N g m)^2 ≤ M :=
  (sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (h m) (sq_nonneg _)).trans_eq
    (by rw [← mul_sum,ψ_mass,mul_one])

theorem E_variation (L N : ℕ) (x y : ℝ) :
    E L N x - E L N y ≤ (∑ m : Fock L N, pairs m) * |x-y| := by
  have hh := rayleigh x (ψ L N y)
  rw [ψ_unit,mul_one] at hh
  refine (sub_le_sub hh (le_refl (E L N y))).trans ?_
  rw [← ψ_energy L N y,energy_form,energy_form,add_sub_add_right_eq_sub,
    sub_sub_sub_cancel_right,← sum_sub_distrib]
  simp_rw [← sub_mul]
  apply unit_avg_le
  intro m
  rw [mul_comm (∑ n : Fock L N, pairs n)]
  exact mul_le_mul (le_abs_self _) (single_le_sum (f := pairs)
    (fun _ _ => pairs_nonneg _) (mem_univ m)) (pairs_nonneg _) (abs_nonneg _)

@[fun_prop] theorem continuous_E (L N : ℕ) : Continuous (E L N) := by
  let K : NNReal := ⟨∑ m : Fock L N, pairs m, sum_nonneg fun _ _ => pairs_nonneg _⟩
  apply LipschitzWith.continuous (K := K)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  apply abs_le.mpr
  refine ⟨?_,E_variation L N x y⟩
  rw [neg_le,neg_sub,abs_sub_comm]
  exact E_variation L N y x

@[fun_prop] theorem continuous_addCost (L N : ℕ) : Continuous (addCost L N) :=
  (continuous_E L (N+1)).sub (continuous_E L N)

theorem E_trial (g : ℝ) (m : Fock L N) : E L N g ≤ g * pairs m := by
  have h := rayleigh g (Pi.single m 1)
  rw [single_dotProduct,Pi.single_eq_same,one_mul,mul_one,single_dotProduct,
    one_mul,mulVec_single_one,col_apply,H,Matrix.sub_apply,diagonal_apply_eq] at h
  refine h.trans (sub_le_self _ ?_)
  rw [Matrix.sum_apply]
  exact sum_nonneg fun j _ => add_nonneg (forward_nonneg j _ _) (forward_nonneg j _ _)

theorem E_floor (L N : ℕ) (g a : ℝ) (hf : ∀ m : Fock L N, a ≤ g * pairs m) :
    a - 6*N ≤ E L N g := by
  rw [← ψ_energy L N g, energy_form, ψ_unit, mul_one]
  refine (sub_le_sub ?_ (le_refl (6*(N:ℝ)))).trans (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => grad_nonneg _ _))
  calc
    a = ∑ m, a * (ψ L N g m)^2 := by rw [← mul_sum,ψ_mass,mul_one]
    _ ≤ _ := sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hf m) (sq_nonneg _)

theorem empty_site (hn : N < sites L) (m : Fock L N) : ∃ x, occ m x = 0 := by
  by_contra! h
  have hs : (∑ _ : Site L, 1 : ℕ) ≤ ∑ x, occ m x :=
    sum_le_sum fun x _ => Nat.one_le_iff_ne_zero.mpr (h x)
  simp only [sum_const,card_univ,card_site,smul_eq_mul,mul_one,occupation_sum] at hs
  exact (not_le_of_gt hn) hs

theorem duplicate_site (hn : sites L ≤ N) (m : Fock L (N+1)) :
    ∃ (x : Site L) (n : Fock L N), m = x ::ₛ n ∧ 1 ≤ occ n x := by
  have hx : ∃ x, 2 ≤ occ m x := by
    by_contra! h
    have hs : ∑ x, occ m x ≤ (∑ _ : Site L, 1 : ℕ) :=
      sum_le_sum fun x _ => Nat.le_of_lt_succ (h x)
    simp only [sum_const,card_univ,card_site,smul_eq_mul,mul_one,occupation_sum] at hs
    exact (Nat.not_succ_le_self _) (hs.trans hn)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨n,rfl⟩ := occ_extract x (by omega : occ m x ≠ 0)
  rw [occ_cons_nat,ite_eq_left rfl] at hx
  exact ⟨x,n,rfl,by omega⟩

theorem cheap_insert (hn : N < sites L) (g : ℝ) : addCost L N g ≤ 6*N := by
  have hb : E L (N+1) g - 6*N ≤ E L N g := by
    apply E_floor
    intro m
    obtain ⟨x,hx⟩ := empty_site hn m
    simpa only [pairs_cons,hx,Nat.cast_zero,add_zero] using E_trial g (x ::ₛ m)
  unfold addCost
  linarith

theorem costly_insert (hn : sites L ≤ N) {g : ℝ} (hg : 0 ≤ g) :
    g - 6*((N:ℝ)+1) ≤ addCost L N g := by
  have hb : E L N g + g - 6*(↑(N+1:ℕ) : ℝ) ≤ E L (N+1) g := by
    apply E_floor
    intro m
    obtain ⟨x,n,rfl,hx⟩ := duplicate_site hn m
    rw [pairs_cons,mul_add]
    exact add_le_add (E_trial _ _) (le_mul_of_one_le_right hg (by exact_mod_cast hx))
  rw [Nat.cast_succ] at hb
  unfold addCost
  linarith

end Mott
