module

public import Mott.Slow
public import Mott.Distance

/-! From a finite window to a volume-uniform bound over all time orders and path lengths. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Advance

open Kernel Refined

variable {L n : ℕ}

theorem jump_dir (d : Dir) :
    wrap L (Walk.step d) = if d.val%2 = 0 then Mott.step L (axis d)
      else -Mott.step L (axis d) := by
  ext j
  by_cases he : j = axis d
  · subst j
    split <;> simp_all [wrap,Walk.step,sign,Mott.step]
  split <;> simp [wrap,Walk.step,Mott.step,Pi.single_eq_of_ne he]

theorem jump_distance (a b : Site L) (d : Dir) :
    distance a b ≤ distance (hopTo a d) b + 1 := by
  rw [hopTo,jump_dir]
  split
  · exact (distance_move _ _ _).1
  rw [← sub_eq_add_neg]
  exact (distance_move _ _ _).2

theorem route_distance (a : Site L) (w : Steps n) (i : Fin (n+1)) :
    distance a (route a w i) ≤ i.val := by
  induction i using Fin.induction with
  | zero => simp [route_zero]
  | succ i ih =>
    rw [distance_swap,route_hop]
    have he := jump_distance (hopTo (route a w i.castSucc) (w i)) a (inverseDir (w i))
    rw [hop_back] at he
    rw [distance_swap] at ih
    simp only [Fin.val_castSucc,Fin.val_succ] at *
    omega

theorem lineSum_support (a : Costs) (b c : Site L) (h : n < distance b c) :
    lineSum a b c n = 0 := by
  refine sum_eq_zero fun w _ => ?_
  apply ite_eq_right
  intro he
  have hn := route_distance b w (Fin.last n)
  rw [he,Fin.val_last] at hn
  exact not_le.mpr h hn

def prefactor (K : ℝ) := constant K/(1-ratio)
theorem prefactor_pos {K : ℝ} (hk : 1 ≤ K) : 0 < prefactor K :=
  div_pos (constant_pos hk) (sub_pos.mpr ratio_lt)

/-- Exact distance exponent, with a bound uniform in every finite subset of lengths. -/
theorem line_tail {a : Costs} {K : ℝ} (hk : 1 ≤ K) (h : Ceiling (a.expense lower) K)
    (b c : Site L) (s : Finset ℕ) :
    ∑ n ∈ s, lineSum a b c n ≤ prefactor K * ratio^distance b c := by
  let d := distance b c
  let u := s.filter (fun i => d ≤ i)
  have hu : ∑ n ∈ s, lineSum a b c n = ∑ n ∈ u, lineSum a b c n := by
    unfold u; rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · rfl
    exact lineSum_support _ _ _ (lt_of_not_ge ‹_›)
  have hi : Set.InjOn (fun i => i-d+1) (u : Set ℕ) := by
    intro i h j k e
    have h₁ := (mem_filter.mp h).2
    have h₂ := (mem_filter.mp k).2
    dsimp only at e
    omega
  rw [hu]
  calc
    _ ≤ ∑ n ∈ u, (ratio^d*constant K) * ratio^(n-d+1) := by
      refine sum_le_sum fun n hn => (lineSum_le h b c n).trans_eq ?_
      have he := (mem_filter.mp hn).2
      rw [mul_right_comm,← pow_add,show d+(n-d+1)=n+1 by omega]
    _ ≤ _ := by
      rw [← mul_sum,← sum_image hi]
      have hs := (hasSum_geometric_of_lt_one ratio_pos.le ratio_lt)
      have hr := ratio_pos
      have hw := constant_pos hk
      apply le_trans (mul_le_mul_of_nonneg_left
        (hs.summable.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity))
      rw [hs.tsum_eq,prefactor,div_eq_mul_inv]
      exact le_of_eq (by unfold d; ring)

theorem all_lengths {a : Costs} {K : ℝ} (hk : 1 ≤ K) (h : Ceiling (a.expense lower) K)
    (b c : Site L) :
    Summable (lineSum a b c) ∧ ∑' n, lineSum a b c n ≤ prefactor K * ratio^distance b c := by
  have hs := summable_of_sum_le (lineSum_nn a b c) (line_tail hk h b c)
  exact ⟨hs,le_of_tendsto hs.hasSum (Filter.Eventually.of_forall (line_tail hk h b c))⟩

/-- Uniform in the chemical potential, volume, and both endpoints. All
clock hypotheses come from the four finite ceilings and the strip arithmetic. -/
theorem sum_bound (hw : Windows) :
    ∃ K : ℝ, 0 < K ∧ ∀ g ≥ gm, ∀ m ∈ Set.Icc (left g) (right g), ∃ a : Costs, Fits g m a ∧
    ∀ L (b c : Site L), Summable (lineSum a b c) ∧
      ∑' n, lineSum a b c n ≤ K * ratio^distance b c := by
  obtain ⟨K,hk,hy⟩ := hw.chemical
  refine ⟨prefactor K,prefactor_pos hk,?_⟩
  intro g hg m hm
  obtain ⟨a,hp,hh,hb,hxp,hxm,hr,hc⟩ := hy g hg m hm
  exact ⟨a,⟨hg,hp,hh,hb,hxp,hxm,hr⟩,fun _ _ _ => all_lengths hk hc _ _⟩

end Mott.Walk.Advance
