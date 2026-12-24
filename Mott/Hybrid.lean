module

public import Mott.LegCost

/-! A single open-line recurrence. The slack is used only once to give geometric decay. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Advance

open Kernel Refined

variable {L n : ℕ}

theorem half_mix (a b : ℝ) : half.mix a b = (a+b)/2 := by unfold half Pair.mix; ring

def bilateral (x : Route L n) : Clock (Event n) where
  rate S := half.mix ((free x).rate S) ((reverseWalk x).rate S)
  edge := raw x
  empty := by rw [Clock.empty,Clock.empty,Pair.mix_diag]
  full := by rw [Clock.full,Clock.full,Pair.mix_diag]
  positive S hs hu := by
    rw [half_mix]
    exact half_pos (add_pos ((free x).positive _ hs hu) ((reverseWalk x).positive _ hs hu))
  nonneg := raw_nn _

theorem bilateral_le (x : Route L n) :
    (bilateral x).value ≤ ((free x).value + (reverseWalk x).value)/2 := by
  rw [← half_mix]
  apply le_trans _ (half.amgm (Clock.value_nn _) (Clock.value_nn _))
  exact Clock.holder half (fun _ => le_rfl) (fun _ _ _ => (half.diag (raw_nn _ _ _)).ge)

def realEdge (x : Route L n) (S : Done n) (i : Event n) :=
  if allowed x S then splitFactor fullHeight x (insert i S) i else 0

theorem real_nn (x : Route L n) (S : Done n) (i : Event n) : 0 ≤ realEdge x S i := by
  unfold realEdge; split
  · exact splitFactor_nn _ _ _ _
  exact le_rfl

def hybrid (a : Costs) (x : Route L n) : Clock (Event n) where
  rate S := slowFast.mix ((a.clock x lower).rate S) ((bilateral x).rate S)
  edge := realEdge x
  empty := by rw [Clock.empty,Clock.empty,Pair.mix_diag]
  full := by rw [Clock.full,Clock.full,Pair.mix_diag]
  positive S hs hu := by
    have h1 := (a.clock x lower).positive S hs hu
    have h2 := (bilateral x).positive S hs hu
    exact add_pos (mul_pos (by norm_num [slowFast,ℓ]) h1) (mul_pos (by norm_num [slowFast,θ]) h2)
  nonneg := real_nn _

def lineClock (a : Costs) (x : Route L n) := (hybrid a x).dilate dilation_pos

theorem lineClock_le (a : Costs) (x : Route L n) :
    (lineClock a x).value ≤ (1/dilation)^n *
      (ℓ * (a.clock x lower).value + θ*((free x).value + (reverseWalk x).value)/2) := by
  rw [lineClock,Clock.dilate_value,show Fintype.card (Event n) - 1 = n by simp [Event]]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg zero_le_one dilation_pos.le) _)
  have he : (hybrid a x).value ≤
      slowFast.geo (a.clock x lower).value (bilateral x).value := by
    refine Clock.holder slowFast (fun _ => le_rfl) ?_
    intro S i _
    change realEdge x S i ≤ _
    by_cases h : allowed x S
    · rw [realEdge,ite_eq_left h]; exact envelope x S i h
    rw [realEdge,ite_eq_right h]
    exact slowFast.nonneg (Clock.nonneg _ _ _) (Clock.nonneg _ _ _)
  apply le_trans (he.trans (slowFast.amgm (Clock.value_nn _) (Clock.value_nn _)))
  rw [mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (bilateral_le x) slowFast.hq)

theorem Fits.clock {g m : ℝ} {a : Costs} (f : Fits g m a) (x : Route L n)
    (S : Done n) (h : allowed x S) : (lineClock a x).rate S ≤ openRate g m x S :=
  f.dominates x S h

theorem line_edge (a : Costs) (x : Route L n) (S : Done n) (i : Event n) :
    (lineClock a x).edge S i = realEdge x S i := rfl

end Mott.Walk.Advance
