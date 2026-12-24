module

public import Mott.Trial

/-! The double commutator identity with independently varied addition and removal amplitudes. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

variable {H D E Z W : Ops L} {v : Vec L} {f μ lam : ℝ}

/-- Variation of a creation operator relative to its empty to single energy. -/
def shift (H E : Ops L) (μ : ℝ) := bracket H E + μ • E

def Q (D E Z W : Ops L) (q : ℝ) := D * E + E * D + (2*q) • (Z*E) + q^2 • (Z*W)

def expense (H D E Z W : Ops L) (μ q : ℝ) :=
  bracket D (shift H E μ) + E*D + (2*q) • (Z * shift H E μ) + q^2 • (Z * shift H W μ)

def source (B D E W : Ops L) (v : Vec L) (q : ℝ) :=
  2*(ip v (B (E v)) + Real.sqrt 2 * ip (D v) (B v) + q*ip v (B (W v)))

theorem Q_eval (hD : Dual D E) (hZ : Dual Z W) (q : ℝ) (v w : Vec L) :
    ip v (Q D E Z W q w) =
      ip (E v) (E w) + ip (D v) (D w) + 2*q*ip (W v) (E w) + q^2*ip (W v) (W w) := by
  simp only [Q,LinearMap.add_apply,LinearMap.smul_apply,mul_apply_eq_comp,map_add,map_smul,
    smul_eq_mul,← hD.flip _ (E w),← hD _ (D w),← hZ.flip _ (E w),← hZ.flip _ (W w)]

theorem Q_norm (hD : Dual D E) (hZ : Dual Z W) (q : ℝ) (v : Vec L) :
    ip (E v + q • W v) (E v + q • W v) + ip (D v) (D v) = ip v (Q D E Z W q v) := by
  rw [Q_eval hD hZ]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    ip_comm (E v) (W v)]
  ring

theorem shift_eval {w : Vec L} (he : H v = f • v + lam • w) (E : Ops L) (μ : ℝ) (p : Vec L) :
    ip p (shift H E μ v) =
      ip p (H (E v)) + (μ-f)*ip p (E v) - lam*ip p (E w) := by
  simp only [shift,bracket,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    mul_apply_eq_comp,map_add,map_smul,map_sub,smul_eq_mul,he]
  ring

theorem double_cost (hs : Dual H H) (hD : Dual D E)
    {w : Vec L} (he : H v = f • v + lam • w) (μ : ℝ) :
    ip v ((bracket D (shift H E μ) + E * D) v) =
      cost H f μ (E v) (D v) - lam*(ip (E v) (E w) + ip (D v) (D w)) := by
  rw [LinearMap.add_apply,map_add,bracket,LinearMap.sub_apply,map_sub,
    mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,
    ← hD.flip,shift_eval he,← hD _ (D v)]
  have h : ip v (shift H E μ (D v)) =
      f * ip (D v) (D v) + lam * ip (D v) (D w) - ip (D v) (H (D v)) +
        μ*ip (D v) (D v) := by
    simp only [shift,bracket,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      mul_apply_eq_comp,map_add,map_smul,map_sub,smul_eq_mul]
    rw [← hs,he,← hD _ (H _),← hD _ (D _),← hD _ (D _)]
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      ip_comm (D w) (D v)]
  rw [h,cost]
  ring

/-- The asymmetric cross term is kept in the order Z E. No commutation of the two
test operators with the rank-one correction is required. -/
theorem cost_identity (hs : Dual H H) (hD : Dual D E) (hZ : Dual Z W)
    {w : Vec L} (he : H v = f • v + lam • w) (μ q : ℝ) :
    cost H f μ (E v + q • W v) (D v) = ip v (expense H D E Z W μ q v) +
      lam * ip v (Q D E Z W q w) := by
  rw [expense,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,
    double_cost hs hD he,LinearMap.smul_apply,LinearMap.smul_apply,
    mul_apply_eq_comp,mul_apply_eq_comp,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    ← hZ.flip,← hZ.flip,shift_eval he,shift_eval he,Q_eval hD hZ]
  have h : ip (E v) (H (W v)) = ip (W v) (H (E v)) := by rw [← hs,ip_comm]
  simp only [cost,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,h,
    ip_comm (E v) (W v)]
  ring

theorem profit_identity (hs : Dual H H) (hD : Dual D E) (hZ : Dual Z W)
    {w : Vec L} (he : H v = f • v + lam • w) (B : Ops L) (μ e q : ℝ) :
    profit H B v (E v + q • W v) (D v) f μ e =
      source B D E W v q - ip v (expense H D E Z W μ q v) -
        e * ip v (Q D E Z W q v) - lam * ip v (Q D E Z W q w) := by
  rw [profit,cost_identity hs hD hZ he,Q_norm hD hZ,source,map_add,map_smul,map_add,map_smul,
    smul_eq_mul]
  ring

end Mott.Gas
