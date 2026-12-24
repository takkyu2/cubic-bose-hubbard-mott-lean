module

public import Mott.SiteWeights

/-! The ordered-pair observable and the net gain on off-diagonal terms. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def localQ (η q : ℝ) (x y : Site L) :=
  down x η * up y η + up x η * down y η + (2*q) • (r x * up y η) + q^2 • (r x * s y)

def localSource (v : Vec L) (η q : ℝ) (x y : Site L) :=
  2 * (ip v (b x (up y η v)) + Real.sqrt 2 * ip (down x η v) (b y v) + q*ip v (b x (s y v)))

def gain (T : Rates L) (v : Vec L) (η q e : ℝ) (x y : Site L) :=
  localSource v η q x y - mixedCost T v η q x y - e*ip v (localQ η q x y v)

def F2 (η q : ℝ) := (1+η)^2 + (1+η+q)^2
def slope (e q η : ℝ) := 1+2*Real.sqrt 2 - 4*q*(4/3) - e*F2 η q

variable {x y : Site L} {η q e : ℝ} {T : Rates L} {A B D E : Ops L} {u v : Vec L} {f : ℝ}

theorem product_bound (ha : Below A (η • B)) (hb : Below D (q • E)) (hp : Positive D)
    (hm : Positive B) (hn : 0 ≤ η) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ip u (A (D v)) ≤ η*q * ip u (B (E v)) := by
  have hh := ha.value hu (hp hv)
  have he := hm.mono (hb hv)
  rw [LinearMap.smul_apply,map_smul] at he
  rw [LinearMap.smul_apply,map_smul,smul_eq_mul] at hh
  have hi := ip_mono hu he
  rw [map_smul,smul_eq_mul] at hi
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left hi hn)

theorem localQ_le (hp : Params η q) (hu : 0 ≤ u) (hv : 0 ≤ v) (x y : Site L) :
    ip u (localQ η q x y v) ≤ (1+η+q)^2*ip u (b x (c y v)) +
      (1+η)^2*ip u (c x (b y v)) := by
  have hn : 0 ≤ 1+η := by linarith [hp.eta]
  have hr : Below (r x) ((1:ℝ) • b x) := by rw [one_smul]; exact r_le _
  have hs : Below (s y) ((1:ℝ) • c y) := by rw [one_smul]; exact s_le _
  have h1 := product_bound (down_le x hp.eta) (up_le y hp.eta) (up_pos y hp.eta)
    (bpositive x) hn hu hv
  have h2 := product_bound (up_le x hp.eta) (down_le y hp.eta) (down_pos y hp.eta)
    (cpositive x) hn hu hv
  have h3 := product_bound hr (up_le y hp.eta) (up_pos y hp.eta)
    (bpositive x) zero_le_one hu hv
  have h4 := product_bound hr hs (spositive y) (bpositive x) zero_le_one hu hv
  simp only [localQ,LinearMap.add_apply,LinearMap.smul_apply,mul_apply_eq_comp,
    map_add,map_smul,smul_eq_mul]
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hp.qnn,
    mul_le_mul_of_nonneg_left h4 (sq_nonneg q)]

theorem cb_ev (u : Vec L) (x y : Site L) : ip u (c x (b y u)) = corr u x y := by rw [corr,bc]

theorem bc_ev (hu : ip u u = 1) (x y : Site L) :
    ip u (b x (c y u)) = corr u x y + sameSite x y := by
  rw [← mul_apply_eq_comp,ccr,LinearMap.add_apply,mul_apply_eq_comp,LinearMap.smul_apply,
    one_apply_eq_self,map_add,map_smul,smul_eq_mul,hu,mul_one,cb_ev,corr_comm]

theorem localQ_off (hp : Params η q) (hu : 0 ≤ u) (hn : ip u u = 1) (h : x ≠ y) :
    ip u (localQ η q x y u) ≤ F2 η q*corr u x y := by
  have he := localQ_le hp hu hu x y
  rw [cb_ev,bc_ev hn,sameSite,ite_eq_right h,add_zero] at he
  rw [F2,add_mul,add_comm]
  exact he

theorem localSource_off (hp : Params η q) (hu : 0 ≤ u) (h : x ≠ y) :
    (1+2*Real.sqrt 2)*corr u x y + ip (down x η u) (down y η u) ≤
      localSource u η q x y := by
  have hh : Commute (b x) (up y η) := by
    unfold up c raise s unitOp b lower
    exact (gate_comm h _ _ _ _).add_right ((gate_comm h _ _ _ _).smul_right _)
  have he : ip u (b x (up y η u)) = ip (b x u) (down y η u) := by
    rw [← mul_apply_eq_comp,hh.eq,mul_apply_eq_comp,← down_up,ip_comm]
  have h1 := ip_nn (rpositive x hu) (b_pos y hu)
  have h2 := ip_nn (rpositive x hu) (rpositive y hu)
  have h3 := ip_mono (rpositive y hu) (r_le x hu)
  rw [ip_comm (r y u) (r x u),ip_comm (r y u) (b x u)] at h3
  have h4 := ip_nn hu (b_pos x (spositive y hu))
  have h5 : 1 ≤ Real.sqrt 2 := by norm_num [Real.one_le_sqrt]
  have h6 := mul_nonneg hp.eta h1
  rw [localSource,he]
  simp only [corr,down,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_eq_mul]
  linarith only [mul_nonneg hp.qnn h4,h6,mul_le_mul_of_nonneg_right h5 h6,
    mul_le_mul_of_nonneg_left h3 hp.eta,
    mul_le_mul_of_nonneg_left hp.max (mul_nonneg hp.eta h2)]

theorem gain_off (h : MinState A f u) (hc : ∀ i, corr u i i ≤ 4/3)
    (ht : ∀ x y, x ≠ y → 0 ≤ T x y) (hp : Params η q) (he : 0 ≤ e) (hxy : x ≠ y) :
    slope e q η * corr u x y ≤ gain T u η q e x y := by
  unfold slope gain
  linarith only [localSource_off hp h.nn hxy,mixed_off h hc ht hp hxy,
    mul_le_mul_of_nonneg_left (localQ_off hp h.nn h.unit hxy) he]

end Mott.Gas
