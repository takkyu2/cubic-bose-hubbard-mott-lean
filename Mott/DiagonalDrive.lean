module

public import Mott.Drive

/-! Diagonal double commutators and the exact diagonal cost in the two-amplitude trial. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def link12 (x : Site L) := Real.sqrt 2 • unitOp x 1 2
def link21 (x : Site L) := Real.sqrt 2 • unitOp x 2 1

theorem link_dual (x : Site L) : Dual (link12 x) (link21 x) := (unit_dual _ _ _).scale _

theorem br_balance (x : Site L) (η : ℝ) :
    bracket (down x η) (balance x η) =
      η • ((-2*(1+η)) • r x + link12 x) := by
  rw [balance,bracket_add2,bracket_zero (Commute.one_right _),zero_add,bracket_scale2,
    gapOp,bracket_sub2,down,bracket_add,bracket_add,bracket_scale,bracket_scale]
  simp only [bracket,r,link12,b_unit,unit_b,unit_mul]
  apply LinearMap.ext
  intro v
  norm_num [amp,LinearMap.sub_apply]
  module

theorem br_jump (x : Site L) (η : ℝ) :
    bracket (down x η) (jump2 x) = (2:ℝ) • s x - (1+η) • link21 x := by
  rw [jump2,bracket_scale2,down,bracket_add,bracket_scale]
  simp only [bracket,r,s,link21,b_unit,unit_b,unit_mul]
  apply LinearMap.ext
  intro v
  norm_num [amp,LinearMap.sub_apply,smul_sub,smul_add,smul_smul,Real.mul_self_sqrt]
  module

theorem br_main (x : Site L) (η : ℝ) :
    bracket (down x η) (c x * num x) = (2:ℝ) • num x := by
  have hr : bracket (r x) (c x * num x) = 0 := by
    rw [bracket,← mul_assoc,r,num,unit_c,smul_mul_assoc,unit_site,mul_assoc,site_unit]
    simp; abel
  have hn : bracket (b x) (num x) = b x := by
    rw [← cb,bracket_mul2,bracket_zero (Commute.refl _),mul_zero,add_zero,bracket,
      ccr,sameSite,ite_eq_left rfl,one_smul]
    have he : c x * b x + 1 - c x * b x = (1:Ops L) := by abel
    rw [he,one_mul]
  rw [down,bracket_add,bracket_scale,hr,smul_zero,add_zero,bracket_mul2,hn,cb]
  have he : bracket (b x) (c x) = 1 := by
    rw [bracket,ccr,sameSite,ite_eq_left rfl,one_smul]; abel
  rw [he,one_mul,two_smul]

theorem swap_local {x : Site L} {A B : Ops L} (h : Dual A B)
    (ha : ∀ y, y ≠ x → Commute (c y) A) (T : Rates L) (v : Vec L) :
    ip v (B (around T x b v)) = ip v (A (around T x c v)) := by
  have he : around T x c * A = A * around T x c :=
    sub_eq_zero.mp (bracket_around T x c A ha)
  rw [← h,ip_comm,away_dual,← mul_apply_eq_comp,he,mul_apply_eq_comp]

theorem drive_diag (T : Rates L) (x : Site L) (η : ℝ) (v : Vec L) :
    ip v (bracket (down x η) (drive T x η) v) =
      2*corr v x x + η^2 * (2*ip v (r x (around T x c v)) +
        ip v (link12 x (around T x c v))) := by
  have h1 := swap_local (x := x) (rs x)
    (by intro y h; unfold c raise r unitOp; apply gate_comm h) T v
  have h2 := swap_local (x := x) (link_dual x)
    (by intro y h; unfold c raise link12 unitOp; apply Commute.smul_right; apply gate_comm h) T v
  rw [drive_same,br_main,br_balance,br_jump,corr_at]
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,mul_apply_eq_comp,
    map_sub,map_add,map_smul,smul_eq_mul,h1,h2]
  ring

theorem r_b (x : Site L) : r x * c x = unitOp x 0 0 := by simp [r,unit_c,amp]
theorem r_s (x : Site L) : r x * s x = unitOp x 0 0 := by simp [r,s,unit_mul]
theorem s_r (x : Site L) : s x * r x = unitOp x 1 1 := by simp [r,s,unit_mul]
theorem b_s (x : Site L) : b x * s x = unitOp x 0 0 := by simp [s,b_unit,amp]
theorem s_b (x : Site L) : s x * b x = unitOp x 1 1 := by simp [s,unit_b,amp]
theorem c_r (x : Site L) : c x * r x = unitOp x 1 1 := by simp [r,c_unit,amp]

theorem q_diagonal (x : Site L) (η q : ℝ) :
    Q (down x η) (up x η) (r x) (s x) q = (1 : Ops L) + (2:ℝ) • num x +
      ((1+η+q)^2-1) • unitOp x 0 0 + ((1+η)^2-1) • unitOp x 1 1 := by
  simp only [Q,up,down,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,b_s,r_b,r_s,s_r,c_r,s_b,
    ccr,cb,sameSite,ite_true,one_smul]
  apply LinearMap.ext; intro v
  simp only [LinearMap.add_apply,LinearMap.smul_apply]
  module

end Mott.Gas
