module

public import Mott.DiagonalDrive

/-! The second amplitude pays for the diagonal zero-to-one hopping error. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

variable {x y : Site L} {η q : ℝ} {T : Rates L} {A : Ops L} {u : Vec L} {f : ℝ}

theorem balance_lower (x : Site L) (h : 0 ≤ η) :
    Below ((1-η) • (1 : Ops L)) (balance x η) := by
  intro w hw
  have hh := smul_le_smul_of_nonneg_left (gap_le x hw) h
  rw [one_apply_eq_self,LinearMap.neg_apply,smul_neg] at hh
  rw [LinearMap.smul_apply,one_apply_eq_self,sub_smul,one_smul,balance,
    LinearMap.add_apply,one_apply_eq_self,LinearMap.smul_apply]
  rw [sub_eq_add_neg]
  exact add_le_add le_rfl (by simpa using neg_le_neg hh)

theorem num_pos (x : Site L) : Positive (num x) := by
  rw [← cb]; exact (cpositive x).mul (bpositive x)

theorem mixed_main (h : MinState A f u) (hc : ∀ i, corr u i i ≤ 4/3) (x y : Site L) :
    ip u (r x (c y (num y u))) ≤ if x = y then 0 else (8/3)*corr u x y := by
  by_cases he : x = y
  · subst y
    rw [← mul_apply_eq_comp (r x),r_b,← mul_apply_eq_comp,num,unit_site,ite_eq_left rfl]
    simp
  have hb : b x * c y = c y * b x := by
    rw [ccr,sameSite,ite_eq_right he,zero_smul,add_zero]
  have hn : Commute (b x) (num y) := by
    unfold b lower num; apply Commute.symm; apply site_gate (Ne.symm he)
  rw [ite_eq_right he]
  refine ((r_le x).value h.nn (c_pos _ (num_pos y h.nn))).trans ?_
  rw [← mul_apply_eq_comp (b x),hb,mul_apply_eq_comp,
    ← mul_apply_eq_comp (b x),hn.eq,mul_apply_eq_comp,← bc,corr_comm u x y]
  exact (B4_local h _ _).trans (mul_le_mul_of_nonneg_right (by linarith only [hc y])
    (corr_pos h.nn _ _))

theorem charge_cost (h : MinState A f u) (hc : ∀ i, corr u i i ≤ 4/3)
    (ht : ∀ x y, x ≠ y → 0 ≤ T x y)
    (hk : 0 ≤ η) (x y : Site L) :
    ip u (r x (drive T y η u)) ≤
      (if x = y then 0 else (8/3)*corr u x y) -
        (1-η) * ip u (r x (around T y c u)) := by
  have hx := away_pos ht y b b_pos h.nn
  have hy := away_pos ht y c c_pos h.nn
  have h1 := ip_mono h.nn ((rpositive x).mono (balance_lower y hk hy))
  rw [LinearMap.smul_apply,one_apply_eq_self,map_smul,map_smul,smul_eq_mul] at h1
  have h2 := ip_nn h.nn (rpositive x (smul_nonneg hk (jump_pos y hx)))
  rw [drive,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,map_sub,map_sub,map_add,map_add]
  linarith only [h1,h2,mixed_main h hc x y]

/-- The full entry of the double-commutator cost for the ordered pair (x,y). -/
def mixedCost (T : Rates L) (u : Vec L) (η q : ℝ) (x y : Site L) :=
  ip u (bracket (down x η) (drive T y η) u) + ip (down x η u) (down y η u) +
    2*q*ip u (r x (drive T y (η+q/2) u))

structure Params (η q : ℝ) : Prop where
  eta : 0 ≤ η
  max : η ≤ 1
  qnn : 0 ≤ q
  sum : η+q ≤ 1
  pay : 2*η^2 ≤ q*(2-2*η-q)

theorem mixed_off (h : MinState A f u) (hc : ∀ i, corr u i i ≤ 4/3)
    (ht : ∀ x y, x ≠ y → 0 ≤ T x y) (hp : Params η q) (he : x ≠ y) :
    mixedCost T u η q x y ≤
      ip (down x η u) (down y η u) + 4*q*(4/3)*corr u x y := by
  have hh := charge_cost h hc ht (η := η+q/2) (by linarith [hp.eta,hp.qnn]) x y
  rw [ite_eq_right he] at hh
  have ha := ip_nn h.nn (rpositive x (away_pos ht y c c_pos h.nn))
  have hl := mul_nonneg (show 0 ≤ 1-(η+q/2) by linarith [hp.qnn,hp.sum]) ha
  unfold mixedCost
  linarith only [drive_off he ht hp.eta hp.max h.nn,
    mul_le_mul_of_nonneg_left hh hp.qnn,mul_nonneg hp.qnn hl]

theorem mixed_diag (h : MinState A f u) (hc : ∀ i, corr u i i ≤ 4/3)
    (ht : ∀ x y, x ≠ y → 0 ≤ T x y) (hp : Params η q) (x : Site L) :
    mixedCost T u η q x x ≤ 2*corr u x x + ip (down x η u) (down x η u) +
      η^2*ip u (link12 x (around T x c u)) := by
  have hh := charge_cost h hc ht (η := η+q/2) (by linarith [hp.eta,hp.qnn]) x x
  rw [ite_eq_left rfl] at hh
  have ha := ip_nn h.nn (rpositive x (away_pos ht x c c_pos h.nn))
  rw [mixedCost,drive_diag]
  linarith only [mul_le_mul_of_nonneg_right hp.pay ha,mul_le_mul_of_nonneg_left hh hp.qnn]

end Mott.Gas
