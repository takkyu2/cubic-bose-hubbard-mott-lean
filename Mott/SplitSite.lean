module

public import Mott.Grand

/-! Separate one site and derive its local commutator equation for the variational tests. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def away (x : Site L) := (univ : Finset (Site L)).erase x
@[simp] theorem mem_away {x y : Site L} : y ∈ away x ↔ y ≠ x := by simp [away]

theorem split_at {V : Type} [AddCommMonoid V] (x : Site L) (f : Site L → V) :
    ∑ y, f y = (∑ y ∈ away x, f y) + f x :=
  (sum_erase_add _ _ (mem_univ _)).symm

def around (T : Rates L) (x : Site L) (a : Site L → Ops L) : Ops L :=
  ∑ y ∈ away x, T x y • a y

def rest (T : Rates L) (x : Site L) : Ops L :=
  (∑ y ∈ away x, atSite y pot) -
    ∑ y ∈ away x, ∑ z ∈ away x, T y z • (c y * b z)

def onSite (x : Site L) (u : ℝ) := atSite x pot - u • num x

theorem away_dual (T : Rates L) (x : Site L) : Dual (around T x b) (around T x c) :=
  Dual.sum _ fun i _ => (bc i).scale _

theorem away_pos {T : Rates L} (ht : ∀ x y, x ≠ y → 0 ≤ T x y)
    (x : Site L) (a : Site L → Ops L) (ha : ∀ y, ∀ {v : Vec L}, 0 ≤ v → 0 ≤ a y v)
    {v : Vec L} (hv : 0 ≤ v) : 0 ≤ around T x a v := by
  rw [around,LinearMap.sum_apply]
  exact sum_nonneg fun y hy => smul_nonneg (ht x y (mem_away.mp hy).symm) (ha y hv)

theorem split_gas {T : Rates L} (ht : ∀ x y, T x y = T y x) (x : Site L) :
    gas T = rest T x + onSite x (T x x) - (c x * around T x b + b x * around T x c) := by
  have hh (y : Site L) (hy : y ∈ away x) : T y x • (c y * b x) = T x y • (b x * c y) := by
    rw [ccr,sameSite,ite_eq_right (mem_away.mp hy).symm,zero_smul,add_zero,ht y x]
  have hp : ∑ y ∈ away x, T y x • (c y * b x) = b x * around T x c := by
    simp only [around,mul_sum,mul_smul_comm]
    exact sum_congr rfl hh
  rw [gas,repulse,split_at x,split_at x (fun y => ∑ z, T y z • (c y * b z))]
  simp only [split_at x (fun z => T _ z • (c _ * b z)),sum_add_distrib]
  rw [hp,cb]
  simp only [rest,onSite,around,mul_sum,mul_smul_comm]
  abel

def bracket (A B : Ops L) := A * B - B * A

theorem bracket_add (A B D : Ops L) : bracket (A+B) D = bracket A D + bracket B D := by
  simp only [bracket,add_mul,mul_add]; abel

theorem bracket_sub (A B D : Ops L) : bracket (A-B) D = bracket A D - bracket B D := by
  apply LinearMap.ext; intro v
  simp only [bracket,LinearMap.sub_apply,mul_apply_eq_comp,map_sub]; abel

theorem bracket_mul (A B D : Ops L) : bracket (A*B) D = A * bracket B D + bracket A D * B := by
  apply LinearMap.ext; intro v
  simp only [bracket,LinearMap.sub_apply,LinearMap.add_apply,mul_apply_eq_comp,map_sub]; abel

theorem bracket_scale (t : ℝ) (A D : Ops L) : bracket (t • A) D = t • bracket A D := by
  apply LinearMap.ext; intro v
  simp only [bracket,LinearMap.sub_apply,LinearMap.smul_apply,mul_apply_eq_comp,map_smul,smul_sub]

theorem bracket_flip (A D : Ops L) : bracket A D = -bracket D A := by
  unfold bracket; abel

theorem bracket_zero {A D : Ops L} (h : Commute A D) : bracket A D = 0 := sub_eq_zero.mpr h.eq

theorem bracket_sum {ι : Type} (S : Finset ι) (f : ι → Ops L) (D : Ops L) :
    bracket (∑ i ∈ S, f i) D = ∑ i ∈ S, bracket (f i) D := by
  apply LinearMap.ext; intro v
  simp only [bracket,LinearMap.sub_apply,LinearMap.sum_apply,mul_apply_eq_comp,map_sum,sum_sub_distrib]

theorem bracket_around (T : Rates L) (x : Site L) (a : Site L → Ops L) (A : Ops L)
    (h : ∀ y, y ≠ x → Commute (a y) A) : bracket (around T x a) A = 0 := by
  rw [around,bracket_sum]
  exact sum_eq_zero fun y hy => by
    rw [bracket_scale,bracket_zero (h y (mem_away.mp hy)),smul_zero]

theorem bracket_rest (T : Rates L) (x : Site L) (f : ℕ → ℕ) (w : ℕ → ℝ) :
    bracket (rest T x) (gate x f w) = 0 := by
  rw [rest,bracket_sub,bracket_sum,bracket_sum]
  have h1 : ∑ y ∈ away x, bracket (atSite y pot) (gate x f w) = 0 :=
    sum_eq_zero fun y hy => bracket_zero (site_gate (mem_away.mp hy) _ _ _)
  rw [h1]
  have hs (A : Ops L) (h : A = 0) : 0 - A = 0 := by rw [h]; abel
  apply hs
  refine sum_eq_zero fun y hy => ?_
  rw [bracket_sum]
  refine sum_eq_zero fun z hz => ?_
  simp only [bracket_scale,bracket_mul,b,c,lower,raise,
    bracket_zero (gate_comm (mem_away.mp hy) _ _ _ _),
    bracket_zero (gate_comm (mem_away.mp hz) _ _ _ _),mul_zero,zero_mul,add_zero,smul_zero]

theorem bracket_gas {T : Rates L} (ht : ∀ x y, T x y = T y x)
    (x : Site L) (f : ℕ → ℕ) (w : ℕ → ℝ) :
    bracket (gas T) (gate x f w) = bracket (onSite x (T x x)) (gate x f w) -
      (bracket (c x) (gate x f w) * around T x b +
       bracket (b x) (gate x f w) * around T x c) := by
  have hb := bracket_around T x b (gate x f w) (by intro y h; unfold b lower; apply gate_comm h)
  have hc := bracket_around T x c (gate x f w) (by intro y h; unfold c raise; apply gate_comm h)
  rw [split_gas ht x,bracket_sub,bracket_add,bracket_rest,zero_add,bracket_add,
    bracket_mul,bracket_mul,hb,hc,mul_zero,mul_zero,zero_add,zero_add]

theorem MinState.test {A : Ops L} {v : Vec L} {e : ℝ} (h : MinState A e v) (B : Ops L) :
    0 ≤ ip (B v) (bracket A B v) := by
  simp only [bracket,LinearMap.sub_apply,mul_apply_eq_comp,h.eigen,map_smul,map_sub,smul_eq_mul]
  exact sub_nonneg.mpr (h.floor _)

end Mott.Gas
