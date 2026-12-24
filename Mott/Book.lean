module

public import Mott.Orbit

/-! Rounded upper averages and cyclic credits with no lower-average table. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Plan

variable {a b c : Dir} {u v w : Word} {n m : ℕ}

/-- The full price table is only required through depth n. Below that
level a rounded-up average is sufficient. Two further steps have sparse
positive credits, which can overlap after rotation. -/
structure Book where
  V : Val
  k : Word → ℕ
  q : Val
  d : Val

namespace Book

variable (B : Book)

def base (n : ℕ) (u : Word) :=
  B.q (u.take n) * B.V (u.drop (B.k (u.take n)))

def ext (n : ℕ) (u : Word) := B.base n u - B.d u/6

def next (n : ℕ) (v : Word) :=
  let w := v.take n
  B.q w * (if B.k w = 1 then B.ext n (v.drop 1) else B.V (v.drop (B.k w)))

def alt (A : Val) (n : ℕ) (v : Word) := cap A v (n+3) * B.V []

def pay (A : Val) (n : ℕ) (v : Word) := min (B.next n v) (B.alt A n v)

/-- Only a single extra completion is needed per strictly positive
credit. If k=1 the next credit is paid in full, including its sign. -/
structure Good (A : Val) (n : ℕ) (lo hi : ℝ) : Prop where
  pos : 0 < lo
  avgV : ∀ w : Word, w.length < n → avg (fun a => B.V (w++[a])) ≤ B.V w
  block : ∀ w : Word, w.length = n →
    1 ≤ B.k w ∧ B.k w ≤ n+1 ∧ cap A w (B.k w) ≤ B.q w
  budget : ∀ w : Word, w.length = n →
    B.q w * B.V (w.drop (B.k w)) - (∑ a, B.d (w++[a]))/36 ≤ B.V w
  bounds : ∀ u : Word, u.length = n+1 → lo ≤ B.ext n u ∧ B.ext n u ≤ hi
  credit : ∀ u : Word, u.length = n+1 → 0 ≤ B.d u ∧
    (0 < B.d u → ∃ a, B.d u + B.alt A n (u++[a]) ≤ B.next n (u++[a]))

variable {B : Book} {A : Val} {Q lo hi : ℝ}

theorem Good.q_nn (h : B.Good A n lo hi) (ha : Weight A Q) (hw : w.length = n) :
    0 ≤ B.q w := (ha.nonneg _).trans (h.block _ hw).2.2

theorem Good.toBase (h : B.Good A n lo hi) (ha : Weight A Q) (hw : w.length = n) :
    avg (fun a => B.ext n (w++[a])) ≤ B.V w := by
  obtain ⟨hk,hk',_⟩ := h.block _ hw
  have hs : avg (fun a => B.V ((w++[a]).drop (B.k w))) ≤ B.V (w.drop (B.k w)) := by
    by_cases hk₀ : B.k w ≤ w.length
    · simp only [List.drop_append_of_le_length hk₀]
      exact h.avgV _ (by rw [List.length_drop]; omega)
    have he (a : Dir) : (w++[a]).drop (B.k w) = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    rw [List.drop_eq_nil_of_le (by omega : w.length ≤ B.k w)]
    simp only [he,avg_const,le_refl]
  have he (a : Dir) : (w++[a]).take n = w := by rw [← hw,List.take_left]
  simp only [ext,base,he,avg,sum_sub_distrib,← mul_sum,← sum_div] at hs ⊢
  refine le_trans ?_ (h.budget _ hw)
  linarith only [mul_le_mul_of_nonneg_left hs (h.q_nn ha hw)]

theorem Good.project (h : B.Good A n lo hi) (ha : Weight A Q) (hw : w.length ≤ n) :
    meanAt (n+1) (B.ext n) w ≤ B.V w := by
  suffices ∀ j, ∀ u : Word, u.length+j = n →
      meanAt (n+1) (B.ext n) u ≤ B.V u from this _ w (Nat.add_sub_cancel' hw)
  intro j
  induction j with
  | zero =>
    intro u hu
    rw [Nat.add_zero] at hu
    rw [meanAt_step _ (by omega)]
    refine le_trans (avg_le fun a => ?_) (h.toBase ha hu)
    rw [meanAt_self _ (by simp [hu])]
  | succ j ih =>
    intro u hu
    rw [meanAt_step _ (by omega)]
    exact (avg_le fun a => ih _ (by simp; omega)).trans (h.avgV _ (by omega))

theorem Good.nonnegative (h : B.Good A n lo hi) (hw : w.length ≤ n+1) :
    0 ≤ meanAt (n+1) (B.ext n) w := by
  rw [← meanAt_const (n+1) 0 w]
  exact meanAt_le (fun u hu => h.pos.le.trans (h.bounds u hu).1) hw

theorem Good.mean (h : B.Good A n lo hi) (ha : Weight A Q) (hu : u.length = n+1) :
    avg (fun a => B.next n (u++[a])) ≤ B.base n u := by
  have hw : (u.take n).length = n := by simp [hu]
  obtain ⟨hk,hk',_⟩ := h.block _ hw
  simp only [next,base,List.take_append_of_le_length (by omega : n ≤ u.length),avg_const_mul]
  apply mul_le_mul_of_nonneg_left _ (h.q_nn ha hw)
  by_cases he : B.k (u.take n) = 1
  · simp only [he,ite_true,List.drop_append_of_le_length (by omega : 1 ≤ u.length)]
    exact h.toBase ha (by rw [List.length_drop,hu,Nat.add_sub_cancel])
  simp only [ite_eq_right he,List.drop_append_of_le_length (show B.k (u.take n) ≤ u.length by omega)]
  exact h.avgV _ (by rw [List.length_drop]; omega)

end Book

namespace Book

variable {B : Book} {A : Val} {Q lo hi : ℝ}

theorem Good.step_pay (h : B.Good A n lo hi) (ha : Weight A Q) (hv : v.length = n+2) :
    let w := v.take n
    cap A v (B.k w) * meanAt (n+1) (B.ext n) (v.drop (B.k w)) ≤ B.next n v := by
  let w := v.take n
  have hw : w.length = n := by simp [w,hv]
  obtain ⟨hk,hk',hq⟩ := h.block _ hw
  have hc : cap A v (B.k w) = cap A w (B.k w) := by
    have hi : B.k (v.take n) - 1 ≤ n := Nat.sub_le_iff_le_add.mpr hk'
    simp only [cap,w,List.take_take,min_eq_left hi]
  have hh : (v.drop (B.k w)).length ≤ n+1 := by rw [List.length_drop]; omega
  refine (mul_le_mul_of_nonneg_right (hc.le.trans hq) (h.nonnegative hh)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (h.q_nn ha hw)
  change _ ≤ if B.k w = 1 then _ else _
  by_cases he : B.k w = 1
  · rw [ite_eq_left he,he,meanAt_self _ (by rw [List.length_drop]; omega)]
  rw [ite_eq_right he]
  exact h.project ha (by rw [List.length_drop]; omega)

theorem Good.long_pay (h : B.Good A n lo hi) (ha : Weight A Q) (hv : v.length = n+2) :
    cap A v (n+3) * meanAt (n+1) (B.ext n) (v.drop (n+3)) ≤ B.alt A n v := by
  rw [List.drop_eq_nil_of_le (by omega)]
  exact mul_le_mul_of_nonneg_left (h.project ha (Nat.zero_le _)) (ha.nonneg _)

theorem Good.window (h : B.Good A n lo hi) (ha : Weight A Q) :
    Window A (B.ext n) (B.pay A n) (n+1) lo hi where
  pos := h.pos
  bounds := h.bounds
  pay v hv := by
    have hw : (v.take n).length = n := by simp [hv]; omega
    obtain ⟨hk,hk',_⟩ := h.block _ hw
    rcases le_total (B.next n v) (B.alt A n v) with he|he
    · exact ⟨_,hk,by omega,(h.step_pay ha hv).trans_eq (min_eq_left he).symm⟩
    exact ⟨n+3,by omega,le_rfl,(h.long_pay ha hv).trans_eq (min_eq_right he).symm⟩
  average u hu := by
    obtain ⟨hd,he⟩ := h.credit _ hu
    refine (Policy.avg_discount (f := fun c => B.next n (u++[c]))
      (b := fun c => B.alt A n (u++[c])) hd ?_).trans
        (sub_le_sub (h.mean ha hu) le_rfl)
    intro hp
    obtain ⟨c,hc⟩ := he hp
    exact ⟨c,le_max_of_le_left (le_sub_iff_add_le.mpr hc)⟩

theorem Good.certified {r : Rates} {G : ℝ} (h : B.Good (mass r G) n lo hi)
    (hr : 0 < r.β) (hg : 0 < G) : Certified r G :=
  ⟨_,_,_,_,_,h.window (mass_weight hr hg)⟩

end Book

end Mott.Walk.Plan
