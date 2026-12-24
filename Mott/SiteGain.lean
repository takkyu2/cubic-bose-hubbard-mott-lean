module

public import Mott.LocalGain

/-! Exact contributions from zero, single and multiple occupancy and the two diagonal gain bounds. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def rising : ℝ := 2*Real.sqrt 2 - 1
def baseC (η : ℝ) := 2 + 2*Real.sqrt 2*(1+η) - (1+η)^2
def vacant (e η q : ℝ) := 2*(1+η+q) - e*(1+η+q)^2
def filled (e η : ℝ) := baseC η - e*(2+(1+η)^2)

variable {η q e : ℝ} {T : Rates L} {A : Ops L} {u : Vec L} {f : ℝ}

theorem down_sq (u : Vec L) (x : Site L) (η : ℝ) :
    ip (down x η u) (down x η u) =
      corr u x x + (2*η+η^2)*probAt u x 1 := by
  rw [down_up,← mul_apply_eq_comp]
  simp only [up,down,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,c_r,s_b,s_r,
    LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,mul_apply_eq_comp,
    smul_eq_mul,cb_ev,probAt]
  ring

theorem localSource_diag (hu : ip u u = 1) (x : Site L) (η q : ℝ) :
    localSource u η q x x =
      2*(1+corr u x x + Real.sqrt 2*corr u x x + (η+q)*probAt u x 0 +
        Real.sqrt 2*η*probAt u x 1) := by
  have he : ip (r x u) (b x u) = probAt u x 1 := by
    rw [rs,← mul_apply_eq_comp,s_b,probAt]
  have hd : ip u (b x (s x u)) = probAt u x 0 := by rw [← mul_apply_eq_comp,b_s,probAt]
  simp only [localSource,up,down,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    smul_eq_mul,he,hd,bc_ev hu,sameSite,ite_true,corr]
  ring

theorem localQ_diag (hu : ip u u = 1) (x : Site L) (η q : ℝ) :
    ip u (localQ η q x x u) =
      1 + 2*corr u x x + ((1+η+q)^2-1)*probAt u x 0 + ((1+η)^2-1)*probAt u x 1 := by
  change ip u (Q _ _ _ _ q u) = _
  rw [q_diagonal]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,
    map_add,map_smul,smul_eq_mul,hu,probAt,corr_at]

theorem gain_linear (h : MinState A f u) (hc : ∀ i, corr u i i ≤ 4/3)
    (ht : ∀ x y, x ≠ y → 0 ≤ T x y) (x : Site L) (e : ℝ) :
    2 + rising*corr u x x - e*(1+2*corr u x x) ≤ gain T u 0 0 e x x := by
  have hp : Params 0 0 := by constructor <;> norm_num
  have hh := mixed_diag h hc ht hp x
  rw [down_sq] at hh
  rw [gain,localSource_diag h.unit,localQ_diag h.unit,rising]
  linarith only [hh]

theorem root_two_lower : 1414213/1000000 ≤ Real.sqrt 2 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

theorem localQ_bound (hu : ip u u = 1) (h : 0 ≤ η) (q : ℝ) (x : Site L) :
    ip u (localQ η q x x u) ≤
      (1+η+q)^2*probAt u x 0 + (2+(1+η)^2)*(1-probAt u x 0) + 2*surplus u x := by
  rw [localQ_diag hu,surplus]
  have he : 0 ≤ (1+η)^2-1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left (prob_pair (i := 0) (j := 1) (by decide) hu x) he]

theorem gain_diag (h : MinState A f u) (hc : ∀ i, corr u i i ≤ 4/3)
    (ht : ∀ x y, x ≠ y → 0 ≤ T x y) (hp : Params η q) (he : 0 ≤ e)
    (ha : η ≤ 4/5) (x : Site L) :
    vacant e η q * probAt u x 0 + filled e η * (1-probAt u x 0) +
      (2*rising-2-2*e)*surplus u x - η^2*leakage T u x ≤ gain T u η q e x x := by
  have hh := mixed_diag h hc ht hp x
  rw [down_sq] at hh
  have hd : 0 ≤ η*(2*Real.sqrt 2-2-η) :=
    mul_nonneg hp.eta (by linarith only [ha,root_two_lower])
  have ht' : 0 ≤ 4 - baseC η := by
    unfold baseC
    nlinarith only [sq_nonneg (1+η-Real.sqrt 2),Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have h1 := mul_le_mul_of_nonneg_left (prob1_lower h.unit x) hd
  have h2 := mul_nonneg ht' (surplus_nn h.unit x)
  have h3 := mul_le_mul_of_nonneg_left (localQ_bound h.unit hp.eta q x) he
  rw [gain,localSource_diag h.unit,vacant,filled,baseC,rising,leakage]
  unfold baseC at h2
  unfold surplus at h1 h2 h3 ⊢
  linarith only [hh,h1,h2,h3]

end Mott.Gas
