module

public import Mott.CostIdentity

/-! Local algebra for the two separate enhancements of the zero-to-one transition. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

/-- Selectively enhance transitions between zero and one. -/
def r (x : Site L) := unitOp x 0 1
def s (x : Site L) := unitOp x 1 0
def down (x : Site L) (η : ℝ) := b x + η • r x
def up (x : Site L) (η : ℝ) := c x + η • s x
def gapOp (x : Site L) := unitOp x 0 0 - unitOp x 1 1
def jump2 (x : Site L) := Real.sqrt 2 • unitOp x 2 0
def back2 (x : Site L) := Real.sqrt 2 • unitOp x 0 2
def balance (x : Site L) (η : ℝ) := (1 : Ops L) + η • gapOp x

theorem rs (x : Site L) : Dual (r x) (s x) := unit_dual _ _ _
theorem down_up (x : Site L) (η : ℝ) : Dual (down x η) (up x η) :=
  (bc x).add ((rs x).scale _)

theorem b_unit (x : Site L) (i j : ℕ) :
    b x * unitOp x i j = amp i • unitOp x (i-1) j := by
  apply on_ket; intro m
  by_cases h : m x = j <;> by_cases hi : i = 0 <;>
    simp [mul_apply_eq_comp,unit_ket,b,lower,h,hi]

theorem c_unit (x : Site L) (i j : ℕ) :
    c x * unitOp x i j = amp (i+1) • unitOp x (i+1) j := by
  apply on_ket; intro m
  by_cases h : m x = j <;> simp [mul_apply_eq_comp,unit_ket,c,raise,h]

theorem Dual.unique {A B D : Ops L} (h : Dual A B) (k : Dual A D) : B = D := by
  apply LinearMap.ext
  intro v; apply ip_ext; intro u; rw [← h,← k]

theorem unit_c (x : Site L) (i j : ℕ) :
    unitOp x i j * c x = amp j • unitOp x i (j-1) := by
  apply ((bc x).mul (unit_dual x j i)).unique
  rw [b_unit]
  exact (unit_dual _ _ _).scale _

theorem unit_b (x : Site L) (i j : ℕ) :
    unitOp x i j * b x = amp (j+1) • unitOp x i (j+1) := by
  apply ((bc x).flip.mul (unit_dual x j i)).unique
  rw [c_unit]
  exact (unit_dual _ _ _).scale _

theorem br_bs (x : Site L) : bracket (b x) (s x) = gapOp x := by
  simp [bracket,s,b_unit,unit_b,amp,gapOp]

theorem br_cs (x : Site L) : bracket (c x) (s x) = jump2 x := by
  simp [bracket,s,c_unit,unit_c,amp,jump2]
  abel

theorem br_rc (x : Site L) : bracket (r x) (c x) = gapOp x := by
  simp [bracket,r,c_unit,unit_c,amp,gapOp]

theorem br_rb (x : Site L) : bracket (r x) (b x) = back2 x := by
  simp [bracket,r,b_unit,unit_b,amp,back2]
  abel

theorem br_dc (x : Site L) (η : ℝ) :
    bracket (down x η) (c x) = balance x η := by
  rw [down,bracket_add,bracket_scale,br_rc,bracket,ccr,sameSite,ite_eq_left rfl,one_smul,
    balance]
  abel

theorem br_db (x : Site L) (η : ℝ) :
    bracket (down x η) (b x) = η • back2 x := by
  rw [down,bracket_add,bracket_scale,br_rb,bracket_zero (Commute.refl _),zero_add]

theorem on_s (x : Site L) (μ : ℝ) : bracket (onSite x μ) (s x) = -(μ • s x) := by
  rw [onSite,num,bracket_sub,bracket_scale]
  simp only [bracket,s,site_unit,unit_site]
  apply LinearMap.ext; intro v
  simp [pot]

theorem shift_c {T : Rates L} (ht : ∀ x y, T x y = T y x) (x : Site L) :
    shift (gas T) (c x) (T x x) = c x * num x - around T x c := by
  apply LinearMap.ext
  intro v; apply ip_ext; intro w
  have he := congrArg (fun A : Ops L => ip (A w) v) (gas_b ht x)
  simp only [bracket,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    mul_apply_eq_comp,map_sub,map_add,map_smul,smul_eq_mul] at he
  simp only [shift,bracket,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    mul_apply_eq_comp,map_sub,map_add,map_smul,smul_eq_mul]
  have hn : Dual (num x) (num x) := diag_dual _
  rw [gas_dual ht,bc,bc,gas_dual ht,bc,hn,bc,away_dual] at he
  linarith only [he]

theorem shift_s {T : Rates L} (ht : ∀ x y, T x y = T y x) (x : Site L) :
    shift (gas T) (s x) (T x x) =
      -(jump2 x * around T x b + gapOp x * around T x c) := by
  have he : bracket (gas T) (s x) = bracket (onSite x (T x x)) (s x) -
      (bracket (c x) (s x) * around T x b + bracket (b x) (s x) * around T x c) :=
    bracket_gas ht x (fun _ => 1) (fun k => if k = 0 then 1 else 0)
  rw [shift,he,on_s,br_cs,br_bs]
  abel

theorem shift_up (H : Ops L) (x : Site L) (η μ : ℝ) :
    shift H (up x η) μ = shift H (c x) μ + η • shift H (s x) μ := by
  apply LinearMap.ext; intro v
  simp only [shift,up,bracket,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    mul_apply_eq_comp,map_add,map_smul,smul_add,smul_sub,smul_comm μ η]
  abel

end Mott.Gas
