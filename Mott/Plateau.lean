module

public import Mott.Atomic

/-! A uniform plateau by continuation of every fixed sector, without convexity as an input. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

def threshold : ℝ := 6*(3+2*Real.sqrt 2)
def width (g : ℝ) := Real.sqrt (g^2 - 36*g + 36)
def centre (g : ℝ) := (g-6)/2

theorem threshold_gt : 18 < threshold := by
  unfold threshold
  linarith only [Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)]

theorem discriminant_pos {g : ℝ} (hg : threshold < g) : 0 < g^2 - 36*g + 36 := by
  have h1 : 12*Real.sqrt 2 < g-18 := by unfold threshold at hg; linarith
  have hh := pow_lt_pow_left₀ h1 (by positivity) (show 2 ≠ 0 by decide)
  nlinarith only [hh,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem width_pos {g : ℝ} (hg : threshold < g) : 0 < width g :=
  Real.sqrt_pos.mpr (discriminant_pos hg)

theorem width_le (L N : ℕ) {g : ℝ} (hg : threshold < g) :
    width g ≤ |2*addCost L N g - (g-6)| := by
  rw [width,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (forbidden L N (by linarith only [hg,threshold_gt]))

theorem no_mid (L N : ℕ) {g : ℝ} (hg : threshold < g) :
    2*addCost L N g - (g-6) ≠ 0 :=
  abs_pos.mp ((width_pos hg).trans_le (width_le L N hg))

theorem branch_fixed (L N : ℕ) {g G : ℝ} (hg : threshold < g) (hG : g ≤ G) :
    0 < 2*addCost L N g - (g-6) ↔ 0 < 2*addCost L N G - (G-6) := by
  let f := fun x => 2*addCost L N x - (x-6)
  have hf : Continuous f := by unfold f; fun_prop
  have hne : (0 : ℝ) ∉ f '' Set.Icc g G := by
    rintro ⟨x,hx,he⟩
    exact no_mid L N (hg.trans_le hx.1) he
  constructor
  · intro h
    by_contra! h'
    exact hne (intermediate_value_Icc' hG hf.continuousOn ⟨h',h.le⟩)
  intro h
  by_contra! h'
  exact hne (intermediate_value_Icc hG hf.continuousOn ⟨h',h.le⟩)

/-- All increments on the low-density branch. -/
theorem below (hn : N < sites L) {g : ℝ} (hg : threshold < g) :
    addCost L N g ≤ centre g - width g / 2 := by
  let G := g + 12*N
  have hG : g ≤ G := le_add_of_nonneg_right (by positivity)
  have hnG : 2*addCost L N G - (G-6) ≤ 0 := by
    have h := cheap_insert hn G
    unfold G at *
    linarith only [h,hg,threshold_gt]
  have hs := not_lt.mp (mt (branch_fixed L N hg hG).mp (not_lt.mpr hnG))
  have h := width_le L N hg
  rw [abs_of_nonpos hs] at h
  unfold centre
  linarith only [h]

/-- Every increment above unit filling, with no upper bound on the number of particles. -/
theorem above (hn : sites L ≤ N) {g : ℝ} (hg : threshold < g) :
    centre g + width g / 2 ≤ addCost L N g := by
  let G := g + 12*((N:ℝ)+1)
  have hG : g ≤ G := le_add_of_nonneg_right (by positivity)
  have hp : 0 < 2*addCost L N G - (G-6) := by
    have h := costly_insert hn (g := G) (by linarith only [hG,hg,threshold_gt])
    unfold G at *
    linarith only [h,hg,threshold_gt]
  have hs := (branch_fixed L N hg hG).mpr hp
  have h := width_le L N hg
  rw [abs_of_pos hs] at h
  unfold centre
  linarith only [h]

theorem from_steps {F : ℕ → ℝ} {n : ℕ} {μ w : ℝ}
    (lo : ∀ k, k < n → F (k+1) - F k ≤ μ - w/2)
    (hi : ∀ k, n ≤ k → μ + w/2 ≤ F (k+1) - F k) (k : ℕ) :
    μ*((k:ℝ)-n) + w/2*|(k:ℝ)-n| ≤ F k - F n := by
  rcases le_total k n with h|h
  · have hh := sum_le_sum (s := Ico k n) fun i h' => lo i (mem_Ico.mp h').2
    rw [sum_Ico_sub F h,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub h] at hh
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    linarith only [hh]
  have hh := sum_le_sum (s := Ico n k) fun i h' => hi i (mem_Ico.mp h').1
  rw [sum_Ico_sub F h,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub h] at hh
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  linarith only [hh]

def plateau (L : ℕ) (g μ w : ℝ) : Prop :=
  ∀ k : ℕ, μ*((k:ℝ)-sites L) + w/2 * |(k:ℝ)-sites L| ≤ E L k g - E L (sites L) g

theorem plateau_L12 (L : ℕ) {g : ℝ} (hg : threshold < g) :
    plateau L g (centre g) (width g) :=
  from_steps (F := fun n => E L n g) (fun _ hn => below hn hg) (fun _ hn => above hn hg)

theorem plateau_charge {g μ w : ℝ} (hp : plateau L g μ w) : w ≤ charge L g := by
  have hh := hp (sites L - 1)
  have ha := hp (sites L + 1)
  rw [Nat.cast_sub (sites_pos L),Nat.cast_one,sub_right_comm,sub_self,zero_sub,
    abs_neg,abs_one] at hh
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one] at ha
  unfold charge
  linarith only [hh,ha]

theorem plateau_unique {g μ w m : ℝ} (hp : plateau L g μ w)
    (hm : |m-μ| < w/2) (k : ℕ) (hk : k ≠ sites L) :
    E L (sites L) g - m * sites L < E L k g - m * k := by
  have hne : (k:ℝ) - sites L ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk)
  have hi := mul_lt_mul_of_pos_right hm (abs_pos.mpr hne)
  rw [← abs_mul] at hi
  linarith only [hp k,(le_abs_self _).trans_lt hi]

theorem charge_L12 (L : ℕ) {g : ℝ} (hg : threshold < g) :
    width g ≤ charge L g := plateau_charge (plateau_L12 L hg)

end Mott
