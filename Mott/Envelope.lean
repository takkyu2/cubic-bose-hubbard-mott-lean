module

public import Mott.SumRule
public import Mott.Contact
public import Mott.LineSum
public import Mott.Separated

/-! Two local insertions between regulated resolvents and their pole consequences. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

theorem create_nn (N : ℕ) (g : ℝ) (x : Site L) (j : Fock L (N+1)) :
    0 ≤ create N g x j :=
  product_nn (A := (ann N x)ᵀ) (fun _ _ => ann_nonneg _ _ _) (fun _ => (ψ_pos _ _).le) _

theorem remove_nn (N : ℕ) (g : ℝ) (x : Site L) (j : Fock L N) :
    0 ≤ remove N g x j :=
  product_nn (ann_nonneg _ ) (fun _ => (ψ_pos _ _).le) _

theorem bound_diagonal {g b K : ℝ} (hb : b ≤ E L N g)
    (v : Fock L N → ℝ) (hv : ∀ i, 0 ≤ v i) (hn : 0 < v ⬝ᵥ v)
    (h : ∀ t : ℝ, 0 < t → v ⬝ᵥ resolvent L N g b t *ᵥ v ≤ K) :
    ∃ (m : Fock L N) (C : ℝ), ∀ t : ℝ, 0 < t → resolvent L N g b t m m ≤ C := by
  obtain ⟨m,hm⟩ : ∃ i, 0 < v i := by
    by_contra! he
    have ht : v = 0 := funext fun i => le_antisymm (he i) (hv i)
    simp [ht] at hn
  refine ⟨m,K/(v m)^2,?_⟩
  intro t ht
  let R := resolvent L N g b t
  have hp : ∀ i j, 0 ≤ R i j := resolvent_nonneg hb ht
  have he : R m m * v m ≤ (R *ᵥ v) m :=
    single_le_sum (f := fun j => R m j * v j) (fun i _ => mul_nonneg (hp _ _) (hv i)) (mem_univ m)
  have hf : v m * (R *ᵥ v) m ≤ v ⬝ᵥ R *ᵥ v :=
    single_le_sum (f := fun i => v i*(R *ᵥ v) i)
      (fun i _ => mul_nonneg (hv i) (product_nn hp hv i)) (mem_univ m)
  apply (le_div_iff₀ (pow_pos hm 2)).mpr
  change R m m * _ ≤ _
  exact le_trans (le_of_eq (by ring : R m m*v m^2 = v m*(R m m*v m)))
    ((mul_le_mul_of_nonneg_left he hm.le).trans (hf.trans (h _ ht)))

def tested (N : ℕ) (g μ t : ℝ) (x y : Site L) :=
  remove N g y ⬝ᵥ resolvent L N g (E L (N+1) g-μ) t *ᵥ remove N g x

def upperInsert (N : ℕ) (g μ t : ℝ) (x y : Site L) : Op L N :=
  ann N x * resolvent L (N+1) g (E L N g+μ) t * (ann N y)ᵀ

def lowerInsert (N : ℕ) (g μ t : ℝ) (x y : Site L) : Op L (N+1) :=
  (ann N y)ᵀ * resolvent L N g (E L (N+1) g-μ) t * ann N x

theorem upper_value (N : ℕ) (g μ t : ℝ) (x y : Site L) :
    avg g 0 (upperInsert N g μ t x y) = integrated N g μ t x y := by
  rw [avg_ψ,upperInsert,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  rfl

theorem lower_value (N : ℕ) (g μ t : ℝ) (x y : Site L) :
    avg g 0 (lowerInsert N g μ t x y) = tested N g μ t x y := by
  rw [avg_ψ,lowerInsert,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    transpose_transpose]
  rfl

open Walk Walk.Advance Refined

def lineBound (a : Costs) (x y : Site L) := ∑' n, lineSum a x y n

def finiteTest (g : ℝ) (w : Fock L N) (A : Op L N) (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    let R := resolvent L N g (E L N g) ε
    (R * A * R) w w ≤ C * (R * R) w w

/-- A finite-volume comparison of matrix elements. All three regulators
are positive, with no condition relating the middle and exterior ones. -/
def LineComparison : Prop :=
  ∀ (L N : ℕ), N+1 = sites L → ∀ g μ : ℝ, 0 ≤ corridor L g →
  μ ∈ Set.Icc (left g) (right g) → ∀ a : Costs, Fits g μ a →
    ∀ x y : Site L, Summable (lineSum a x y) →
      ∃ w : Fock L (N+1), ∀ t : ℝ, 0 < t →
        finiteTest g w (upperInsert (N+1) g μ t x y) (lineBound a x y) ∧
        finiteTest g w (lowerInsert N g μ t x y) (lineBound a x y)

end Mott
