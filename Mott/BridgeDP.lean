module

public import Mott.Stencil

/-! From the packed inequality test to the real event-ordering integral on the original pattern. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

variable {C : Type} [DecidableEq C] {r : Rates} {s : Fin n → C} {v : ℕ}

theorem den_pos : (0:ℝ) < den := by norm_num [den,common]

theorem coefficient_real {p : ℕ × ℕ} (hp : 0 < p.2) {a b c : ℕ}
    (hc : p.2 * c = den * p.1) {t : ℝ} (ht : t*scale ≤ b) :
    timesR (timesR t (a,10000)) p * 10000 * scale * den ≤ (c:ℝ) * (a*b) := by
  have hp' : 0 < (p.2:ℝ) := by exact_mod_cast hp
  have he : (p.2:ℝ) * c = den * (p.1:ℝ) := by exact_mod_cast hc
  dsimp only [timesR]
  calc
    _ = ((den:ℝ)*p.1)*a*(t*scale)/p.2 := by ring
    _ = (c:ℝ)*(a*(t*scale)) := by rw [← he]; field_simp
    _ ≤ _ := by gcongr

theorem pay_term (h : Checked r s v) (S : Done n) (j : Event n) (hj : j ∈ S)
    (he : exactRow r s (S.erase j)*scale ≤ col width v (S.erase j)) :
    timesR (timesR (exactRow r s (S.erase j)) (endCost r s S j,10000))
      (beginCost r s S j) * 10000 * scale * den ≤ due r s v j S := by
  rw [due,prevVal,ite_eq_left hj,Nat.cast_mul,Nat.cast_mul]
  exact coefficient_real (begin_den _ _ _ _) (pay_exact h.len _ _ _ _) he

theorem Checked.row (h : Checked r s v) (S : Done n) (hu : S ≠ univ) :
    exactRow r s S * scale ≤ col width v S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · subst S
      rw [exactRow,table_empty,one_mul]
      exact_mod_cast h.origin
    rw [exact_eq _ _ hs,rowR]
    split
    · next ha =>
      have hr : (0:ℝ) < rate r s S := by exact_mod_cast rate_pos r s hs hu
      have hp := h.price S
      rw [required,ite_eq_left ⟨ha,hu⟩] at hp
      have hh : (∑ j ∈ S, (due r s v j S:ℝ)) ≤
          den * 6 * ((rate r s S:ℝ)*col width v S) := by
        exact_mod_cast le_trans (sum_le_sum_of_subset (subset_univ _)) hp
      dsimp only [timesR] at *
      push_cast
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      apply (mul_le_mul_iff_left₀ den_pos).mp
      rw [sum_mul,sum_mul,sum_mul]
      refine le_trans (sum_le_sum (fun j hj => pay_term h S j hj
        (ih _ (erase_ssubset hj) (by
          intro hu
          exact notMem_erase _ _ (hu.symm ▸ mem_univ j))))) (hh.trans_eq ?_)
      ring
    norm_num

theorem Checked.bound (h : Checked r s v) :
    integral r s ≤ (total n v : ℝ) / scale := by
  rw [le_div_iff₀ scale_pos,integral,total_eq,sum_mul,Nat.cast_sum]
  exact sum_le_sum fun j _ => h.row _ (by
    intro he
    exact notMem_erase _ _ (he.symm ▸ mem_univ j))

/-- The verifier does not assume that a table was computed by the suggested
procedure. A successful comparison is a rational upper bound on the exact
real ordered-time integral. -/
theorem stencil (h : check r s v) :
    integral r s ≤ (total n v : ℝ)/scale := (checked h).bound

end Mott.Walk.Lanes
