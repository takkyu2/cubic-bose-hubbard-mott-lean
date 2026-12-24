module

public import Mott.Gate
public import Mott.Once

/-! Routes have exactly six labels per hop, including on the size-two torus. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Advance

open Kernel Refined

variable {L n : ℕ}

abbrev Steps (n : ℕ) := Fin n → Dir

def route (a : Site L) (w : Steps n) : Route L (n+1) :=
  fun i => a + wrap L (path (n+1) (List.ofFn w) i)

theorem route_proper (a : Site L) (w : Steps n) : Proper (route a w) := by
  intro i j h e
  exact torus_proper L (w := List.ofFn w) (by simp) i j h (add_left_cancel e)

theorem route_zero (a : Site L) (w : Steps n) : route a w 0 = a := by
  simp [route,path,finish]
  ext i; simp [wrap]

theorem route_hop (a : Site L) (w : Steps n) (i : Fin n) :
    route a w i.succ = hopTo (route a w i.castSucc) (w i) := by
  have h := path_next (w := List.ofFn w) (n := n+1) (by simp) i.castSucc i.succ rfl
  unfold route hopTo
  rw [h,wrap_add,← add_assoc a]
  simp

theorem route_unique (a : Site L) (w : Steps n) (x : Route L (n+1)) (h : x 0 = a)
    (he : ∀ i : Fin n, x i.succ = hopTo (x i.castSucc) (w i)) : x = route a w := by
  ext i : 1
  induction i using Fin.induction with
  | zero => rw [h,route_zero]
  | succ i ih => rw [he,route_hop,ih]

theorem eject (x : Route L n) (a : Site L) :
    (free x).value ≤ (X/eps) * (paid x a).value := by
  apply Clock.pay_once (A := free x) (B := paid x a) (c := X/eps) (p := Fin.last n) (by norm_num [X,eps]) (fun _ => le_rfl)
  · intro S i hi _
    simp [paid,free,hi]
  intro S _
  simp only [paid,free,ite_true]
  rw [mul_left_comm]
  apply le_mul_of_one_le_right (raw_nn _ _ _)
  rw [bonus,mul_add,show X/eps*(eps/X) = 1 by norm_num [eps,X]]
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num [X,eps]) (avail_nn _ _ _ _))

def append (w : Steps n) (d : Dir) : Steps (n+1) := Fin.snoc w d

theorem append_hop (a : Site L) (w : Steps n) (d : Dir) :
    route a (append w d) =
      grow (route a w) (hopTo (route a w (Fin.last n)) d) := by
  symm
  apply route_unique
  · change grow _ _ (Fin.castSucc (0 : Fin (n+1))) = _
    rw [grow_old,route_zero]
  intro i
  induction i using Fin.lastCases with
  | last => simp [append]
  | cast i =>
    have e : i.castSucc.succ = i.succ.castSucc := rfl
    simp only [e,grow_old,append,Fin.snoc_castSucc,route_hop]

theorem empty_paid (x : Route L 0) (a : Site L) : (paid x a).value ≤ 2 := by
  rw [Clock.value,Clock.past_step _ univ_nonempty,Clock.next,Clock.price,ite_eq_left rfl,
    div_one,Clock.incoming]
  have h : (univ : Done 0) = {Fin.last 0} := by
    ext i; simp only [mem_univ,mem_singleton,true_iff]; apply Fin.ext; simp
  rw [h,sum_singleton,erase_singleton,Clock.past_empty,mul_one]
  simp only [paid,ite_true,raw,arise_last]
  split
  · rw [one_mul,bonus]
    have := avail_le x ∅ 0 a
    unfold eps X
    linarith
  norm_num

theorem first_paid (a : Site L) (w : Steps 0) : (paid (route a w) a).value ≤ 2 := by
  let x : Route L 0 := Fin.elim0
  let b := a - wrap L (Walk.step 0)
  have he : hopTo b 0 = a := sub_add_cancel _ _
  have hx : route a w = grow x a := by
    funext i
    rw [show i = 0 by apply Fin.ext; simp,route_zero]
    exact (grow_new x a).symm
  have h := (single_le_sum (f := fun d => (paid (grow x (hopTo b d)) (hopTo b d)).value)
    (fun _ _ => Clock.value_nn _) (mem_univ 0)).trans ((marginal x b).trans (empty_paid x b))
  rwa [he,← hx] at h

theorem paid_sum (a : Site L) (n : ℕ) :
    ∑ w : Steps n, (paid (route a w) (route a w (Fin.last n))).value ≤ 2 := by
  induction n with
  | zero =>
    have he : Fin.last 0 = 0 := rfl
    let w : Steps 0 := Fin.elim0
    have hx : (univ : Finset (Steps 0)) = {w} := by
      ext i; simp only [mem_univ,mem_singleton,true_iff]; exact Subsingleton.elim i w
    rw [hx,sum_singleton,he,route_zero]
    exact first_paid a w
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (n := n) (fun _ => Dir)),Fintype.sum_prod_type,sum_comm]
    apply le_trans _ ih
    apply sum_le_sum
    intro w _
    change ∑ d : Dir, (paid (route a (append w d)) (route a (append w d) (Fin.last (n+1)))).value ≤ _
    simp only [append_hop,grow_new]
    exact marginal _ _

def C₀ := X/eps*2

theorem C₀_pos : 0 < C₀ := by norm_num [C₀,X,eps]

/-- Forward time-integrated open-line bound with both terminal times integrated relative to
one fixed event; only the first site is prescribed, and the last integration costs `1 / eps`. -/
theorem directed (a : Site L) (n : ℕ) :
    ∑ w : Steps n, (free (route a w)).value ≤ C₀ := by
  apply le_trans (sum_le_sum fun w _ => eject (route a w) (route a w (Fin.last n)))
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (paid_sum a n) (by norm_num [X,eps])

theorem fill_sum (n : ℕ) (f : Val) (u : Word) :
    (6:ℝ)^n * fill n f u = ∑ w : Steps n, f (u ++ List.ofFn w) := by
  induction n generalizing u with
  | zero =>
    let w : Steps 0 := Fin.elim0
    have hx : (univ : Finset (Steps 0)) = {w} := by
      ext i; simp only [mem_univ,mem_singleton,true_iff]; exact Subsingleton.elim i w
    rw [hx,sum_singleton]; simp [fill0]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => Dir)),Fintype.sum_prod_type]
    rw [fill_step,Walk.avg,pow_succ,mul_assoc,mul_div_cancel₀ _ (by norm_num : (6:ℝ) ≠ 0),mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [ih]
    refine sum_congr rfl fun w _ => ?_
    simp [List.ofFn_succ,Fin.consEquiv_apply]

theorem mean_sum (n : ℕ) (f : Val) :
    (6:ℝ)^n * meanAt n f [] = ∑ w : Steps n, f (List.ofFn w) := by
  simpa [meanAt] using fill_sum n f []

end Mott.Walk.Advance
