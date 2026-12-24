module

public import Mott.Space

/-! Local weighted shifts on a common algebraic domain. There is no top occupation. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def diagOp (g : Config L → ℝ) : Ops L := act fun s => g s • ket s
def gate (x : Site L) (f : ℕ → ℕ) (w : ℕ → ℝ) : Ops L :=
  act fun s => w (s x) • ket (Function.update s x (f (s x)))
def atSite (x : Site L) (w : ℕ → ℝ) := diagOp fun s => w (s x)

@[simp] theorem diag_ket (g : Config L → ℝ) (s : Config L) :
    diagOp g (ket s) = g s • ket s := act_ket _ _

@[simp] theorem at_ket (x : Site L) (w : ℕ → ℝ) (s : Config L) :
    atSite x w (ket s) = w (s x) • ket s := act_ket _ _

@[simp] theorem gate_ket (x : Site L) (f : ℕ → ℕ) (w : ℕ → ℝ) (s : Config L) :
    gate x f w (ket s) = w (s x) • ket (Function.update s x (f (s x))) := act_ket _ _

theorem diag_dual (g : Config L → ℝ) : Dual (diagOp g) (diagOp g) := by
  apply Dual.basis
  intro s t
  by_cases h : s = t
  · subst t; rfl
  simp [Finsupp.smul_apply,h,Ne.symm h]

theorem diag_apply (g : Config L → ℝ) (v : Vec L) (s : Config L) :
    diagOp g v s = g s * v s := by
  rw [← ip_ket,← diag_dual,diag_ket,map_smul,LinearMap.smul_apply,smul_eq_mul,ip_ket]

theorem diag_eval (g : Config L → ℝ) (u v : Vec L) :
    ip u (diagOp g v) = ∑ s ∈ u.support, g s * (u s * v s) := by
  rw [ip_sum]
  exact sum_congr rfl fun s _ => by rw [diag_apply]; ring

theorem diag_le {g h : Config L → ℝ} (hh : ∀ s, g s ≤ h s) (v : Vec L) :
    ip v (diagOp g v) ≤ ip v (diagOp h v) := by
  rw [diag_eval,diag_eval]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hh s) (mul_self_nonneg _)

theorem gate_pos (x : Site L) (f : ℕ → ℕ) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    {v : Vec L} (hv : 0 ≤ v) : 0 ≤ gate x f w v :=
  pos_ket (fun s => by rw [gate_ket]; exact smul_nonneg (hw _) (ket_nn _)) hv

theorem gate_comm {x y : Site L} (h : x ≠ y) (f g : ℕ → ℕ) (w a : ℕ → ℝ) :
    Commute (gate x f w) (gate y g a) := by
  apply on_ket
  intro s
  simp only [mul_apply_eq_comp,gate_ket,map_smul,Function.update_of_ne h,
    Function.update_of_ne h.symm]
  rw [Function.update_comm h.symm,smul_comm]

theorem site_gate {x y : Site L} (h : x ≠ y) (a : ℕ → ℝ) (f : ℕ → ℕ) (w : ℕ → ℝ) :
    Commute (atSite x a) (gate y f w) := by
  apply on_ket
  intro s
  simp only [mul_apply_eq_comp,gate_ket,map_smul,at_ket,Function.update_of_ne h]
  rw [smul_comm]

theorem site_site (x y : Site L) (a b : ℕ → ℝ) :
    Commute (atSite x a) (atSite y b) := by
  apply on_ket
  intro s
  simp only [mul_apply_eq_comp,at_ket,map_smul]
  rw [smul_comm]

/-- A weighted lowering operator with the weight indexed by the initial occupation number.
The companion raising operator uses the weight indexed by the final number. -/
def lower (x : Site L) (a : ℕ → ℝ) := gate x Nat.pred (fun n => if n = 0 then 0 else a n)
def raise (x : Site L) (a : ℕ → ℝ) := gate x Nat.succ (fun n => a (n+1))

theorem low_high (x : Site L) (a : ℕ → ℝ) : Dual (lower x a) (raise x a) := by
  apply Dual.basis
  intro s t
  have hiff : s x ≠ 0 ∧ Function.update s x (s x).pred = t ↔
      Function.update t x (t x + 1) = s := by
    constructor
    · rintro ⟨hn,rfl⟩
      simp [Function.update_idem]; omega
    rintro rfl
    simp
  simp only [lower,raise,gate_ket,Finsupp.smul_apply,smul_eq_mul,ket_apply]
  by_cases h : Function.update t x (t x + 1) = s
  · subst s
    simp
  rw [ite_eq_right h,mul_zero]
  by_cases hs : s x = 0
  · rw [ite_eq_left hs,zero_mul]
  rw [ite_eq_right (show Function.update s x (s x).pred ≠ t from
    fun he => h (hiff.mp ⟨hs,he⟩)),mul_zero]

theorem mul_high (x : Site L) (a b : ℕ → ℝ) :
    lower x a * raise x b = atSite x (fun n => a (n+1)*b (n+1)) := by
  apply on_ket
  intro s
  simp [lower,raise,mul_apply_eq_comp,smul_smul,mul_comm]

theorem mul_low (x : Site L) (a b : ℕ → ℝ) (ha : a 0 = 0) :
    raise x a * lower x b = atSite x (fun n => a n*b n) := by
  apply on_ket
  intro s
  by_cases h : s x = 0
  · simp [lower,raise,mul_apply_eq_comp,h,ha]
  simp [lower,raise,mul_apply_eq_comp,smul_smul,mul_comm,h,
    show s x - 1 + 1 = s x by omega]

def amp (n : ℕ) := Real.sqrt n
def b (x : Site L) := lower x amp
def c (x : Site L) := raise x amp
def num (x : Site L) := atSite x (fun n => (n : ℝ))

@[simp] theorem amp_zero : amp 0 = 0 := by simp [amp]
theorem amp_nn (n : ℕ) : 0 ≤ amp n := Real.sqrt_nonneg _
@[simp] theorem amp_sq (n : ℕ) : amp n * amp n = n := Real.mul_self_sqrt (by positivity)
theorem bc (x : Site L) : Dual (b x) (c x) := low_high _ _

theorem b_pos (x : Site L) {v : Vec L} (hv : 0 ≤ v) : 0 ≤ b x v :=
  gate_pos _ _ (by intro n; split; exact le_rfl; exact amp_nn _) hv

theorem c_pos (x : Site L) {v : Vec L} (hv : 0 ≤ v) : 0 ≤ c x v :=
  gate_pos _ _ (fun _ => amp_nn _) hv

theorem cb (x : Site L) : c x * b x = num x := by
  simp only [c,b,mul_low _ _ _ amp_zero,amp_sq,num]

theorem ccr (x y : Site L) : b x * c y = c y * b x + sameSite x y • (1 : Ops L) := by
  by_cases h : x = y
  · subst y
    rw [cb,b,c,mul_high]
    apply on_ket
    intro s
    simp [num,sameSite,add_smul]
  rw [sameSite,ite_eq_right h,zero_smul,add_zero]
  unfold b c lower raise
  apply (gate_comm h _ _ _ _).eq

theorem bb (x y : Site L) : Commute (b x) (b y) := by
  by_cases h : x = y
  · rw [h]
  unfold b lower
  apply gate_comm h

theorem cc (x y : Site L) : Commute (c x) (c y) := by
  by_cases h : x = y
  · rw [h]
  unfold c raise
  apply gate_comm h

end Mott.Gas
