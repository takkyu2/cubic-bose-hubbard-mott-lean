module

public import Mott.Hybrid

/-! A ceiling on words controls the interaction clock on the labeled cubic torus. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Advance

open Kernel Refined

variable {L n : ℕ}

theorem clock_quotient {C D : Type} [DecidableEq C] [DecidableEq D]
    {x : Fin n → C} {y : Fin n → D} (a : Costs) (r : Rates)
    (h : ∀ i j, y i = y j → x i = x j) :
    (a.clock x r).value ≤ (a.clock y r).value := by
  apply Clock.value_le
  · intro S
    have hh : overlap y S ≤ overlap x S := by
      refine sum_le_sum fun i _ => card_le_card ?_
      intro j hj
      obtain ⟨hj,hlt⟩ := mem_filter.mp hj
      obtain ⟨hu,he⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,h _ _ he⟩,hlt⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) a.hb)
  intro S i _
  let T := insert i S
  change splitFactor r x T i ≤ splitFactor r y T i
  by_cases ht : allowed x T
  · have he := (quotientPart h).product r T i (mem_insert_self _ _) ht
    rw [quotientPart_pull] at he
    rw [prod_localFactor r x _ _ ht]
    exact he
  rw [splitFactor,ite_eq_right ht]
  exact splitFactor_nn _ _ _ _

def fixed (a : Costs) (r : Rates) (n : ℕ) (u : Word) :=
  (a.clock (path n u) r).value

theorem slow_mean (a : Costs) (r : Rates) (n : ℕ) :
    meanAt n (a.expense r) [] = ∑ w : Steps n, fixed a r n (List.ofFn w) := by
  rw [← mean_sum]
  have h : meanAt n (a.expense r) [] =
      meanAt n (fun w => (6:ℝ)^n * fixed a r n w) [] := by
    unfold meanAt
    apply fill_congr
    intro u hu
    simp only [List.nil_append,List.length_nil,Nat.sub_zero] at *
    unfold Costs.expense
    rw [hu]
    rfl
  rw [h,meanAt_mul]

theorem slow_last (a : Costs) (r : Rates) (w : Steps n) (d : Dir) :
    fixed a r (n+1) (List.ofFn (append w d)) = fixed a r (n+1) (List.ofFn w) := by
  unfold fixed
  suffices path (n+1) (List.ofFn (append w d)) = path (n+1) (List.ofFn w) by rw [this]
  funext i
  rw [List.ofFn_succ' (append w d)]
  simp only [append,Fin.snoc_castSucc,Fin.snoc_last,
    List.concat_eq_append,path]
  rw [List.take_append_of_le_length (by simp; omega)]

theorem slow_total {a : Costs} {K : ℝ} (h : Ceiling (a.expense lower) K) (b : Site L) (n : ℕ) :
    ∑ w : Steps n, (a.clock (route b w) lower).value ≤ K := by
  have hu := h (n+1)
  rw [slow_mean,← Equiv.sum_comp (Fin.snocEquiv (n := n) (fun _ => Dir)),Fintype.sum_prod_type] at hu
  apply le_trans _ hu
  apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => Clock.value_nn _) (mem_univ 0))
  refine sum_le_sum fun w _ => ?_
  change _ ≤ fixed a lower (n+1) (List.ofFn (append w 0))
  rw [slow_last]
  exact clock_quotient a lower (fun _ _ he => congrArg (fun z => b + wrap L z) he)

def lineSum (a : Costs) (b c : Site L) (n : ℕ) :=
  ∑ w : Steps n, if route b w (Fin.last n) = c then (lineClock a (route b w)).value else 0

theorem lineSum_nn (a : Costs) (b c : Site L) (n : ℕ) : 0 ≤ lineSum a b c n := by
  refine sum_nonneg fun w _ => ?_
  split
  · exact Clock.value_nn _
  exact le_rfl

def constant (K : ℝ) := ℓ*K + θ*C₀
def ratio := 1/dilation

theorem constant_pos {K : ℝ} (hk : 1 ≤ K) : 0 < constant K :=
  add_pos (mul_pos (by norm_num [ℓ]) (zero_lt_one.trans_le hk))
    (mul_pos (by norm_num [θ]) C₀_pos)

theorem ratio_pos : 0 < ratio := div_pos zero_lt_one dilation_pos
theorem ratio_lt : ratio < 1 := (div_lt_one dilation_pos).mpr dilation_gt

theorem lineSum_le {a : Costs} {K : ℝ} (h : Ceiling (a.expense lower) K)
    (b c : Site L) (n : ℕ) : lineSum a b c n ≤ ratio^(n+1) * constant K := by
  let F (w : Steps n) := (a.clock (route b w) lower).value
  let H (w : Steps n) := (free (route b w)).value
  let J (w : Steps n) := if route b w (Fin.last n) = c then
    (reverseWalk (route b w)).value else 0
  have hv : lineSum a b c n ≤ ∑ w, ratio^(n+1) * (ℓ*F w + θ*(H w + J w)/2) := by
    refine sum_le_sum fun w _ => ?_
    by_cases he : route b w (Fin.last n) = c
    · simp only [J,ite_eq_left he]
      exact lineClock_le _ _
    simp only [J,ite_eq_right he,add_zero]
    have hf : 0 ≤ F w := Clock.value_nn _
    have hh : 0 ≤ H w := Clock.value_nn _
    have hr := ratio_pos
    unfold ℓ θ
    positivity
  apply hv.trans
  rw [← mul_sum,sum_add_distrib,← mul_sum,← Finset.sum_div,← mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ratio_pos.le _)
  apply add_le_add (mul_le_mul_of_nonneg_left (slow_total h b n) (show 0 ≤ ℓ by norm_num [ℓ]))
  have hj : (∑ w, H w) + (∑ w, J w) ≤ C₀ + C₀ := add_le_add (directed b n) (reverse_directed b c n)
  linarith only [mul_le_mul_of_nonneg_left hj (by norm_num [θ] : 0 ≤ θ)]

end Mott.Walk.Advance
