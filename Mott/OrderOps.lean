module

public import Mott.Selective

/-! Entrywise order of the weighted shifts and their commutators. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def Positive (A : Ops L) := ∀ ⦃v⦄, 0 ≤ v → 0 ≤ A v
def Below (A B : Ops L) := ∀ ⦃v⦄, 0 ≤ v → A v ≤ B v
variable {A B C D : Ops L} {x y : Site L} {u v : Vec L} {η : ℝ}

theorem Positive.mono (h : Positive A) (hu : u ≤ v) : A u ≤ A v := by
  have hh := h (sub_nonneg.mpr hu)
  rwa [map_sub,sub_nonneg] at hh

theorem Positive.add (h : Positive A) (k : Positive B) : Positive (A+B) := by
  intro w hw; exact add_nonneg (h hw) (k hw)

theorem Positive.scale (h : Positive A) (ht : 0 ≤ η) : Positive (η • A) := by
  intro w hw; exact smul_nonneg ht (h hw)

theorem Positive.mul (h : Positive A) (k : Positive B) : Positive (A*B) := by
  intro w hw; exact h (k hw)

theorem Positive.avg {S : Finset (Site L)} {f : Site L → Ops L} (h : ∀ i ∈ S, Positive (f i))
    (ht : 0 ≤ η) : Positive (gather S η f) := by
  intro w hw; rw [gather_on]; exact smul_nonneg ht (sum_nonneg fun i hi => h i hi hw)

theorem Positive.of_basis (h : ∀ t, 0 ≤ A (ket t)) : Positive A := fun {_} hu => pos_ket h hu

theorem Below.of_basis (h : ∀ t, A (ket t) ≤ B (ket t)) : Below A B := by
  intro w hw
  have hp : Positive (B - A) := by
    apply Positive.of_basis
    intro t; rw [LinearMap.sub_apply,sub_nonneg]; exact h t
  have hh := hp hw
  rwa [LinearMap.sub_apply,sub_nonneg] at hh

theorem Below.value (h : Below A B) (hu : 0 ≤ u) (hv : 0 ≤ v) : ip u (A v) ≤ ip u (B v) := by
  have hh := ip_nn hu (sub_nonneg.mpr (h hv))
  rwa [map_sub,sub_nonneg] at hh

theorem ip_mono {w : Vec L} (hu : 0 ≤ u) (h : v ≤ (w : Vec L)) : ip u v ≤ ip u w := by
  have hh := ip_nn hu (sub_nonneg.mpr h)
  rwa [map_sub,sub_nonneg] at hh

theorem bpositive (x : Site L) : Positive (b x) := fun {_} h => b_pos _ h
theorem cpositive (x : Site L) : Positive (c x) := fun {_} h => c_pos _ h
theorem rpositive (x : Site L) : Positive (r x) := fun {_} h => unit_pos _ _ _ h
theorem spositive (x : Site L) : Positive (s x) := fun {_} h => unit_pos _ _ _ h

theorem down_pos (x : Site L) (h : 0 ≤ η) : Positive (down x η) :=
  (bpositive x).add ((rpositive x).scale h)

theorem up_pos (x : Site L) (h : 0 ≤ η) : Positive (up x η) :=
  (cpositive x).add ((spositive x).scale h)

theorem r_le (x : Site L) : Below (r x) (b x) := by
  apply Below.of_basis
  intro t
  by_cases ht : t x = 1
  · simp [r,unit_ket,b,lower,ht,amp]
  rw [r,unit_ket,ite_eq_right ht]
  exact b_pos x (ket_nn _)

theorem s_le (x : Site L) : Below (s x) (c x) := by
  intro w hw t
  rw [← ip_ket,← ip_ket t (c x w),← (rs x),← (bc x),ip_comm,ip_comm _ w]
  exact (r_le x).value hw (ket_nn _)

theorem down_le (x : Site L) (h : 0 ≤ η) : Below (down x η) ((1+η) • b x) := by
  intro w hw
  simp only [down,LinearMap.add_apply,LinearMap.smul_apply,add_smul,one_smul]
  exact add_le_add le_rfl (smul_le_smul_of_nonneg_left (r_le x hw) h)

theorem up_le (x : Site L) (h : 0 ≤ η) : Below (up x η) ((1+η) • c x) := by
  intro w hw
  simp only [up,LinearMap.add_apply,LinearMap.smul_apply,add_smul,one_smul]
  exact add_le_add le_rfl (smul_le_smul_of_nonneg_left (s_le x hw) h)

theorem gap_le (x : Site L) : Below (-gapOp x) (1 : Ops L) := by
  apply Below.of_basis
  intro t
  rw [gapOp,proj_diag,proj_diag,LinearMap.neg_apply,LinearMap.sub_apply,at_ket,at_ket,
    one_apply_eq_self,← sub_smul,← neg_smul]
  conv_rhs => rw [← one_smul ℝ (ket t)]
  apply smul_le_smul_of_nonneg_right _ (ket_nn _)
  split_ifs <;> norm_num

theorem balance_pos (x : Site L) (h : 0 ≤ η) (hk : η ≤ 1) : Positive (balance x η) := by
  intro w hw
  rw [balance,LinearMap.add_apply,one_apply_eq_self,LinearMap.smul_apply]
  have hh := (smul_le_smul_of_nonneg_left (gap_le x hw) h).trans
    (smul_le_smul_of_nonneg_right hk hw)
  rw [LinearMap.neg_apply,smul_neg,one_smul] at hh
  exact neg_le_iff_add_nonneg.mp hh

theorem jump_pos (x : Site L) : Positive (jump2 x) :=
  Positive.scale (fun {_} h => unit_pos _ _ _ h) (Real.sqrt_nonneg _)

theorem back_pos (x : Site L) : Positive (back2 x) :=
  Positive.scale (fun {_} h => unit_pos _ _ _ h) (Real.sqrt_nonneg _)

end Mott.Gas
