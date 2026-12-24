module

public import Mott.Seed
public import Mott.PF

/-! The labeled two-copy Hamiltonian, its rotation and the two parity blocks. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

abbrev Mask (M : ℕ) := Finset (Fin M)
abbrev Wave (L M : ℕ) := Labels L M → Mask M → ℝ
abbrev Part (L M : ℕ) (p : ℝ) := Labels L M × {s : Mask M // parity s = p}

def rot (v : Wave L M) : Wave L M := fun X => turn (v X)
def invrot (v : Wave L M) : Wave L M := fun X => back (v X)
def cut (p : ℝ) (v : Wave L M) (a : Part L M p) := v a.1 a.2
def pad (f : Part L M p → ℝ) : Wave L M :=
  fun X s => if h : parity s = p then f (X,⟨s,h⟩) else 0

theorem pad_apply (f : Part L M p → ℝ) (X : Labels L M) {s : Mask M} (hs : parity s = p) :
    pad f X s = f (X,⟨s,hs⟩) := dite_eq_left hs

theorem pad_cut {v : Wave L M} (h : ∀ X s, parity s ≠ p → v X s = 0) :
    pad (cut p v) = v := by
  funext X s
  by_cases hs : parity s = p
  · rw [pad_apply _ _ hs]; rfl
  simp [pad,hs,h _ _ hs]

def kin (v : Wave L M) : Wave L M :=
  fun X t => ∑ j : Axis, ∑ i, (v (X + delta i j) t + v (X - delta i j) t)

def collision (X : Labels L M) (i j : Fin M) : ℝ :=
  if i ≠ j ∧ X i = X j then 1 else 0

theorem collision_nn (X : Labels L M) (i j : Fin M) : 0 ≤ collision X i j := by
  unfold collision; split <;> norm_num

def old (g : ℝ) (v : Wave L M) : Wave L M := fun X t =>
  g/2 * (∑ i, ∑ j, collision X i j * (v X t - exchange i j (v X) t)) - kin v X t

def R (g : ℝ) (v : Wave L M) : Wave L M := fun X s =>
  g/2 * (∑ i, ∑ j, collision X i j *
    (v X s - (z s i*z s j * v X s + v X (both i j s))/2)) - kin v X s

def block (L M : ℕ) (p g : ℝ) (f : Part L M p → ℝ) : Part L M p → ℝ :=
  cut p (R g (pad f))

theorem rot_kin (v : Wave L M) : rot (kin v) = kin (rot v) := by
  funext X s
  simp only [rot,turn,kin,mul_sum,mul_add,sum_add_distrib]
  congr 1 <;> rw [sum_comm] <;> exact sum_congr rfl fun _ _ => sum_comm

theorem rot_old (g : ℝ) (v : Wave L M) : rot (old g v) = R g (rot v) := by
  funext X s
  have hk := congrFun (congrFun (rot_kin v) X) s
  simp only [rot,turn] at hk
  simp only [rot,turn,old,R,mul_sub (U s _) _ (kin v X _),sum_sub_distrib,hk]
  congr 1
  simp only [mul_left_comm (U _ _) (g/2),← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [collision]
  have he := exchange_turn h (v X) s
  simp only [turn] at he
  simp only [mul_left_comm (U _ _) (collision X i j),← mul_sum,mul_sub,
    sum_sub_distrib,he]

theorem rot_smul (a : ℝ) (v : Wave L M) : rot (a • v) = a • rot v := by
  funext X s
  simp only [rot,turn,Pi.smul_apply,smul_eq_mul,mul_left_comm (U _ _) a,← mul_sum]

theorem rot_inj : Function.Injective (rot (L := L) (M := M)) := by
  intro u v h
  exact funext fun X => turn_injective (congrFun h X)

theorem invrot_R (g : ℝ) (v : Wave L M) : old g (invrot v) = invrot (R g v) := by
  have he (f : Wave L M) :
      rot (invrot f) = (Fintype.card (Mask M) : ℝ) • f :=
    funext fun X => funext fun s => turn_back (f X) s
  apply rot_inj
  rw [rot_old,he,he]
  funext X s
  let a : ℝ := Fintype.card (Mask M)
  have hd (i j : Fin M) : collision X i j *
        (a*v X s - (z s i*z s j * (a*v X s) + a*v X (both i j s))/2) =
      a * (collision X i j * (v X s - (z s i*z s j * v X s + v X (both i j s))/2)) := by ring
  dsimp [a] at hd
  simp only [R,kin,Pi.smul_apply,smul_eq_mul,hd,← mul_add,← mul_sum]
  ring

theorem invrot_smul (a : ℝ) (v : Wave L M) : invrot (a • v) = a • invrot v := by
  funext X s
  simp only [invrot,back,Pi.smul_apply,smul_eq_mul,mul_left_comm (U _ _) a,← mul_sum]

theorem cut_eigen {v : Wave L M} {e : ℝ}
    (hv : ∀ X s, parity s ≠ p → v X s = 0) (he : R g v = e • v) :
    block L M p g (cut p v) = e • cut p v := by
  rw [block,pad_cut hv,he]; rfl

theorem pad_eigen {f : Part L M p → ℝ} {e : ℝ} (he : block L M p g f = e • f) :
    R g (pad f) = e • pad f := by
  funext X s
  by_cases hs : parity s = p
  · rw [Pi.smul_apply,Pi.smul_apply,pad_apply _ X hs]
    exact congrFun he (X,⟨s,hs⟩)
  simp [R,kin,pad,parity_both,hs]

end Mott.Rep
