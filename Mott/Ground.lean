module

public import Mott.Line

/-! Ground energies, sector quantification and parallel bonds. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

theorem sites_pos (L : ℕ) : 0 < sites L := by unfold sites; positivity

theorem volume_sites (L : ℕ) : volume L = sites L := by simp [volume,sites]

theorem rho_one (L : ℕ) : rho L (sites L) = 1 := by
  rw [rho,← volume_sites,div_self (volume_pos _).ne']

/-- A real normalized strictly positive ground vector for each sector. -/
def ψ (L N : ℕ) (g : ℝ) := (unit_ground_state L N g).choose_spec.choose

def ground (L N : ℕ) (g : ℝ) := (unique_ground L N g).exists.choose

theorem ground_le (L N : ℕ) (g : ℝ) :
    ∀ i, energies L N g (ground L N g) ≤ energies L N g i :=
  (unique_ground L N g).exists.choose_spec

theorem E_ground (L N : ℕ) (g : ℝ) :
    E L N g = energies L N g (ground L N g) :=
  IsLeast.csInf_eq ⟨Set.mem_range_self _, Set.forall_mem_range.mpr (ground_le L N g)⟩

theorem E_le (L N : ℕ) (g : ℝ) (i : Fock L N) : E L N g ≤ energies L N g i := by
  rw [E_ground]; exact ground_le _ _ _ i

theorem rayleigh (g : ℝ) (v : Fock L N → ℝ) :
    E L N g * (v ⬝ᵥ v) ≤ v ⬝ᵥ H L N g *ᵥ v :=
  min_energy (E_le _ _ _) v

theorem ψ_properties (L N : ℕ) (g : ℝ) :
    H L N g *ᵥ ψ L N g = E L N g • ψ L N g ∧ ψ L N g ⬝ᵥ ψ L N g = 1 ∧
    (∀ m, 0 < ψ L N g m) ∧ (∀ w, H L N g *ᵥ w = E L N g • w → ∃ r : ℝ, w = r • ψ L N g) ∧
    ∀ m n, state L N g 0 m n = ψ L N g m * ψ L N g n := by
  have hh := (unit_ground_state L N g).choose_spec.choose_spec
  have h1 := rayleigh g (ψ L N g)
  have h2 := hh.1 (mode g (ground L N g))
  unfold ψ at *
  rw [hh.2.1,dotProduct_smul,smul_eq_mul,hh.2.2.1,mul_one,mul_one] at h1
  rw [mode_eigen,dotProduct_smul,smul_eq_mul,mode_unit,mul_one,mul_one,← E_ground] at h2
  rw [le_antisymm h1 h2]
  exact hh.2

theorem ψ_eig (L N : ℕ) (g : ℝ) : H L N g *ᵥ ψ L N g = E L N g • ψ L N g :=
  (ψ_properties L N g).1

theorem ψ_unit (L N : ℕ) (g : ℝ) : ψ L N g ⬝ᵥ ψ L N g = 1 :=
  (ψ_properties L N g).2.1

theorem ψ_pos (g : ℝ) (m : Fock L N) : 0 < ψ L N g m :=
  (ψ_properties L N g).2.2.1 m

theorem avg_ψ (g : ℝ) (A : Op L N) : avg g 0 A = ψ L N g ⬝ᵥ A *ᵥ ψ L N g := by
  simp only [avg,Matrix.trace,diag_apply,Matrix.mul_apply,(ψ_properties L N g).2.2.2.2,
    mulVec,dotProduct,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem occ_bound (m : Fock L N) (x : Site L) : occ m x ≤ N := by
  exact (single_le_sum (f := occ m) (fun _ _ => Nat.zero_le _) (mem_univ x)).trans_eq (occupation_sum m)

theorem occ_cons_nat (x z : Site L) (m : Fock L N) :
    occ (x ::ₛ m) z = occ m z + if z = x then 1 else 0 := by
  simp only [occ, Sym.coe_cons, Multiset.count_cons]

/-- The entire natural occupation simplex, without a local truncation. -/
theorem exact_sector (f : Site L → ℕ) (N : ℕ) :
    (∃ m : Fock L N, occ m = f) ↔ ∑ x, f x = N := by
  constructor
  · rintro ⟨m,rfl⟩
    exact occupation_sum m
  intro hf
  let s := ∑ x, Multiset.replicate (f x) x
  have hs : s.card = N := by simp [s,hf]
  refine ⟨⟨s,hs⟩, funext fun x => ?_⟩
  change Multiset.count x s = _
  let c : Multiset (Site L) →+ ℕ :=
    { toFun := Multiset.count x
      map_zero' := by simp
      map_add' := fun a b => Multiset.count_add x a b }
  change c (∑ a, Multiset.replicate (f a) a) = _
  rw [map_sum, Fintype.sum_eq_single x]
  · simp [c]
  intro a ha
  simp [c,Multiset.count_replicate,ha]

/-- At side two the two opposing bond labels have the same neighbor. -/
theorem double_edge (x : Site 0) (j : Axis) : x + step 0 j = x - step 0 j := by
  rw [eq_sub_iff_add_eq,add_assoc]
  have hs : step 0 j + step 0 j = 0 := by
    funext k
    by_cases h : k = j
    · subst k
      simp only [Pi.add_apply, step, Pi.single_eq_same, Pi.zero_apply]
      decide
    simp [step,h]
  rw [hs,add_zero]

end Mott
