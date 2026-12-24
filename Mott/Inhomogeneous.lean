module

public import Mott.Projection

/-! Finite canonical sectors and the rotated two-copy action with arbitrary site potentials. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

abbrev Rates (L : ℕ) := Matrix (Site L) (Site L) ℝ

/-- Diagonal entries represent local chemical potentials and any diagonal hopping.
The coefficient of the repulsion is one. -/
def canon (T : Rates L) (N : ℕ) : Op L N :=
  diagonal pairs - ∑ x, ∑ y, T x y • hop N x y

theorem canon_symm {T : Rates L} (ht : ∀ x y, T x y = T y x) (N : ℕ) :
    (canon T N).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  change (canon T N)ᵀ = _
  simp only [canon,transpose_sub,diagonal_transpose,transpose_sum,transpose_smul,hop_transpose]
  rw [sum_comm]
  exact congrArg (_ - ·) (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ht y x])

theorem canon_off {T : Rates L} (ht : ∀ x y, x ≠ y → 0 ≤ T x y)
    (m k : Fock L N) (hm : m ≠ k) : canon T N m k ≤ 0 := by
  simp only [canon,Matrix.sub_apply,diagonal_apply_ne _ hm,sub_nonpos,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  by_cases h : x = y
  · rw [h,number,diagonal_apply_ne _ hm,mul_zero]
  exact mul_nonneg (ht x y h) (hop_nonneg x y _ _)

def rotatePair (M : ℕ) :
    (Fock L n → ℝ) →ₗ[ℝ] (Fock L n → ℝ) →ₗ[ℝ] Wave L M where
  toFun u :=
    { toFun := fun v => rot (tensor u v)
      map_add' := by
        intro v w; funext X s
        simp only [rot,turn,tensor,piece_plus,Pi.add_apply,mul_add,sum_add_distrib]
      map_smul' := by
        intro c v; funext X s
        simp only [rot,turn,tensor,piece_scale,RingHom.id_apply,
          Pi.smul_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  map_add' := by
    intro u w; apply LinearMap.ext; intro v; funext X s
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,rot,turn,
      tensor,piece_plus,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  map_smul' := by
    intro c u; apply LinearMap.ext; intro v; funext X s
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,rot,turn,
      tensor,piece_scale,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def transfer (M : ℕ) (x y : Site L) : Module.End ℝ (Wave L M) where
  toFun v X s := ∑ i, if X i = x then v (Function.update X i y) s else 0
  map_add' := by
    intro u v; funext X s
    simp only [Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by split <;> simp
  map_smul' := by
    intro c v; funext X s
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by split <;> simp

def scatter (L M : ℕ) : Module.End ℝ (Wave L M) where
  toFun v X s := 1/2 * (∑ i, ∑ j, collision X i j *
    (v X s - (z s i*z s j * v X s + v X (both i j s))/2))
  map_add' := by
    intro u v; funext X s
    simp only [Pi.add_apply,← mul_add,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  map_smul' := by
    intro c v; funext X s
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def joint (T : Rates L) (M : ℕ) : Module.End ℝ (Wave L M) :=
  scatter L M - ∑ x, ∑ y, T x y • transfer M x y

theorem joint_zero {T : Rates L} (ht : ∀ x y, x ≠ y → 0 ≤ T x y)
    (v : Wave L M) (hv : 0 ≤ v) (X : Labels L M) (s : Mask M) (hz : v X s = 0) :
    joint T M v X s ≤ 0 := by
  simp only [joint,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,Pi.sub_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sub_nonpos]
  refine le_trans (b := 0) ?_ ?_
  · simp only [scatter,LinearMap.coe_mk,AddHom.coe_mk,hz,mul_zero,zero_add,zero_sub]
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    exact sum_nonpos fun i _ => sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (collision_nn X i j)
        (neg_nonpos.mpr (div_nonneg (hv X _) (by norm_num)))
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  simp only [transfer,LinearMap.coe_mk,AddHom.coe_mk]
  by_cases h : x = y
  · subst y
    rw [sum_eq_zero,mul_zero]
    intro i _
    split
    · next hh => rw [← hh,Function.update_eq_self,hz]
    rfl
  exact mul_nonneg (ht x y h) (sum_nonneg fun i _ => by split; exact hv _ _; exact le_rfl)

theorem joint_bound {T : Rates L} (ht : ∀ x y, x ≠ y → 0 ≤ T x y) (M : ℕ) :
    ∃ D : ℝ, ∀ v, 0 ≤ v → joint T M v ≤ D • v := by
  let δ := fun (X : Labels L M) (s : Mask M) (Y : Labels L M) (t : Mask M) =>
    if X = Y ∧ s = t then (1:ℝ) else 0
  obtain ⟨a,_,ha⟩ := exists_max_image univ
    (fun b : Labels L M × Mask M => joint T M (δ b.1 b.2) b.1 b.2) univ_nonempty
  refine ⟨joint T M (δ a.1 a.2) a.1 a.2,fun v hv X s => ?_⟩
  have hx : 0 ≤ v - v X s • δ X s := by
    intro Y t
    simp only [Pi.zero_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,δ]
    split
    · next h => rw [h.1,h.2,mul_one,sub_self]
    rw [mul_zero,sub_zero]; exact hv _ _
  have he := joint_zero ht _ hx X s (by simp [δ])
  rw [map_sub,map_smul,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    sub_nonpos,mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_right (ha (X,s) (mem_univ _)) (hv X s))

end Mott.Gas
