module

public import Mott.Mirror

/-! Reverse the labeled route, retaining the actual multiplicity of each step. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Advance

open Kernel Refined

variable {L n : ℕ}

def inverseDir (d : Dir) : Dir := ⟨if d.val%2=0 then d.val+1 else d.val-1, by split <;> omega⟩

theorem inverse_twice (d : Dir) : inverseDir (inverseDir d) = d := by
  fin_cases d <;> decide

theorem reverse_step (d : Dir) : Walk.step (inverseDir d) = -Walk.step d := by
  have he : axis (inverseDir d) = axis d ∧ sign (inverseDir d) = -sign d := by
    fin_cases d <;> decide
  ext i
  simp [Walk.step,he.1,he.2,Pi.single_apply]
  split <;> simp

theorem hop_back (a : Site L) (d : Dir) : hopTo (hopTo a d) (inverseDir d) = a := by
  have h : wrap L (-Walk.step d) = -wrap L (Walk.step d) := by ext; simp [wrap]
  rw [hopTo,hopTo,reverse_step,h,add_neg_cancel_right]

def rewind (n : ℕ) : Equiv.Perm (Steps n) where
  toFun w i := inverseDir (w i.rev)
  invFun w i := inverseDir (w i.rev)
  left_inv w := by funext i; simp [inverse_twice]
  right_inv w := by funext i; simp [inverse_twice]

theorem route_back (a : Site L) (w : Steps n) :
    turn (route a w) = route (route a w (Fin.last n)) (rewind n w) := by
  apply route_unique
  · simp [turn]
  intro i
  simp only [turn,Fin.rev_succ,Fin.rev_castSucc]
  rw [route_hop,show rewind n w i = inverseDir (w i.rev) by rfl,hop_back]

theorem reverse_directed (a b : Site L) (n : ℕ) :
    ∑ w : Steps n, (if route a w (Fin.last n) = b then (reverseWalk (route a w)).value else 0)
      ≤ C₀ := by
  have he := directed b n
  rw [← Equiv.sum_comp (rewind n)] at he
  apply le_trans _ he
  refine sum_le_sum fun w _ => ?_
  split
  · rename_i h
    rw [reverseWalk_value,route_back,h]
  exact Clock.value_nn _

end Mott.Walk.Advance
