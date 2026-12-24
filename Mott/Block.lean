module

public import Mott.Twin

/-! Self-adjointness and sign pattern on the parity sectors. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

def move (i : Fin M) (j : Axis) : Equiv.Perm (Part L M p) :=
  { toFun a := (a.1 + delta i j,a.2)
    invFun a := (a.1 - delta i j,a.2)
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp }

def twistPair (i j : Fin M) (a : Part L M p) : Part L M p :=
  (a.1, ⟨both i j a.2, (parity_both i j _).trans a.2.property⟩)

theorem twistPair_twice (i j : Fin M) : Function.Involutive (twistPair (L := L) (p := p) i j) :=
  fun a => by simp [twistPair,both_both]

def pairPerm (i j : Fin M) : Equiv.Perm (Part L M p) :=
  Equiv.ofBijective _ (twistPair_twice i j).bijective

def degree (g : ℝ) (a : Part L M p) : ℝ :=
  ∑ i, ∑ j, g/4 * collision a.1 i j * (2 - z a.2 i * z a.2 j)

def hops (f : Part L M p → ℝ) (a : Part L M p) : ℝ :=
  ∑ j : Axis, ∑ i, (f (move i j a) + f ((move i j).symm a))
def turns (f : Part L M p → ℝ) (a : Part L M p) : ℝ :=
  ∑ i, ∑ j, collision a.1 i j * f (twistPair i j a)

theorem block_eq (g : ℝ) (f : Part L M p → ℝ) (a : Part L M p) :
    block L M p g f a = degree g a * f a - g/4 * turns f a - hops f a := by
  rcases a with ⟨X,s,hs⟩
  simp only [block,cut,R,kin,degree,turns,hops,move,twistPair,
    Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,pad_apply f _ hs,
    pad_apply f _ ((parity_both _ _ s).trans hs)]
  congr 1
  simp only [sum_mul,mul_sum,← sum_sub_distrib]
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem move_symm (u v : Part L M p → ℝ) (e : Equiv.Perm (Part L M p)) :
    ∑ a, u a * v (e a) = ∑ a, u (e.symm a) * v a := by
  rw [← Equiv.sum_comp e (fun a => u (e.symm a) * v a)]
  simp

theorem hops_symm (u v : Part L M p → ℝ) : u ⬝ᵥ hops v = hops u ⬝ᵥ v := by
  simp only [dotProduct,hops,mul_sum,sum_mul]
  rw [sum_comm, sum_comm (f := fun a j => ∑ i, (u (move i j a) + u ((move i j).symm a)) * v a)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, sum_comm (f := fun a i => (u (move i j a) + u ((move i j).symm a)) * v a)]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_add,add_mul,sum_add_distrib,move_symm u v,Equiv.symm_symm]
  exact add_comm _ _

theorem turns_symm (u v : Part L M p → ℝ) : u ⬝ᵥ turns v = turns u ⬝ᵥ v := by
  simp only [dotProduct,turns,mul_sum,sum_mul]
  rw [sum_comm, sum_comm (f := fun a i => ∑ j, collision a.1 i j * u (twistPair i j a) * v a)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_comm (f := fun a j => collision a.1 i j * u (twistPair i j a) * v a)]
  refine sum_congr rfl fun j _ => ?_
  apply Fintype.sum_equiv (pairPerm i j)
  intro a
  change _ = collision a.1 i j * u (twistPair i j (twistPair i j a)) * v (twistPair i j a)
  rw [twistPair_twice i j]
  ring

theorem block_symm (L M : ℕ) (p g : ℝ) : Symmetric (block L M p g) := by
  intro u v
  have hh (f : Part L M p → ℝ) : block L M p g f =
      (fun a => degree g a * f a) - (g/4) • turns f - hops f := funext (block_eq g f)
  rw [hh,hh,dotProduct_sub,sub_dotProduct,dotProduct_sub,sub_dotProduct,dotProduct_smul,
    smul_dotProduct,turns_symm,hops_symm]
  congr 2
  exact sum_congr rfl fun _ _ => by ring

theorem hops_nn {f : Part L M p → ℝ} (hf : ∀ a, 0 ≤ f a) (a : Part L M p) :
    0 ≤ hops f a := sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (hf _) (hf _)

theorem turns_nn {f : Part L M p → ℝ} (hf : ∀ a, 0 ≤ f a) (a : Part L M p) :
    0 ≤ turns f a := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (collision_nn _ _ _) (hf _)

theorem block_at_zero (L M : ℕ) (p : ℝ) (hg : 0 ≤ g) : AtZero (block L M p g) := by
  intro f hf a ha
  rw [block_eq,ha,mul_zero]
  exact sub_nonpos.mpr ((sub_nonpos.mpr (mul_nonneg (by positivity) (turns_nn hf a))).trans
    (hops_nn hf a))

end Mott.Rep
