module

public import Mott.Window

/-! One-step extension of the finite-word certificate using a saving on selected returns. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

structure Policy where
  k : Word → ℕ
  q : Val
  V : Val
  d : Val
  Q : Val

namespace Policy

variable (P : Policy)

def B (r : ℕ) (u : Word) :=
  P.q (u.take r) * meanAt r P.V (u.drop (P.k (u.take r)))

def F (r : ℕ) (u : Word) := P.B r u - P.d u/6
def J (r : ℕ) (a : Word) := P.Q a * meanAt r P.V []

def T (r : ℕ) (f : Val) (a : Word) :=
  let w := a.take r
  P.q w * (if P.k w = 1 then f (a.drop 1) else meanAt r P.V (a.drop (P.k w)))

def cost (r : ℕ) (a : Word) := min (P.T r (P.F r) a) (P.J r a)

/-- Sufficient pointwise conditions. The return letter need not be chosen
when the local subtraction is zero. -/
structure Valid (A : Val) (r : ℕ) (lo hi : ℝ) : Prop where
  lo_pos : 0 < lo
  range : ∀ u : Word, u.length = r+1 → lo ≤ P.F r u ∧ P.F r u ≤ hi
  step : ∀ w : Word, w.length = r →
    1 ≤ P.k w ∧ P.k w ≤ r+1 ∧ cap A w (P.k w) ≤ P.q w
  full : ∀ a : Word, a.length = r+2 → cap A a (r+3) ≤ P.Q a
  lower : ∀ u : Word, u.length = r+1 → 0 ≤ P.d u
  rebate : ∀ u : Word, u.length = r+1 → 0 < P.d u →
    ∃ c, P.d u ≤ max (P.T r (P.F r) (u++[c]) - P.J r (u++[c])) 0
  bound : ∀ w : Word, w.length = r →
    P.q w * meanAt r P.V (w.drop (P.k w)) - (∑ b, P.d (w++[b]))/36 ≤ P.V w

variable {P} {A : Val} {r : ℕ} {lo hi : ℝ}

theorem Valid.sumF (h : P.Valid A r lo hi) {w : Word} (hw : w.length = r) :
    avg (fun b => P.F r (w++[b])) ≤ P.V w := by
  obtain ⟨hk,hk',_⟩ := h.step w hw
  have hb (b : Dir) : P.B r (w++[b]) = P.q w * meanAt r P.V ((w++[b]).drop (P.k w)) := by
    rw [B,← hw,List.take_left]
  have hd : avg (fun b => meanAt r P.V ((w++[b]).drop (P.k w))) =
      meanAt r P.V (w.drop (P.k w)) := by
    by_cases he : P.k w ≤ w.length
    · simp only [List.drop_append_of_le_length he]
      exact (meanAt_step P.V (by rw [List.length_drop]; omega)).symm
    have h1 (b : Dir) : (w++[b]).drop (P.k w) = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    simp only [h1,List.drop_eq_nil_of_le (show w.length ≤ P.k w by omega),avg_const]
  have he : avg (fun b => P.F r (w++[b])) =
      P.q w * meanAt r P.V (w.drop (P.k w)) - (∑ b, P.d (w++[b]))/36 := by
    rw [← hd,← avg_const_mul]
    simp only [F,hb,avg,sum_sub_distrib,← sum_div]
    ring
  exact he.le.trans (h.bound _ hw)

theorem Valid.proj_le (h : P.Valid A r lo hi) {w : Word} (hw : w.length ≤ r) :
    meanAt (r+1) (P.F r) w ≤ meanAt r P.V w := by
  rw [meanAt_tower _ hw]
  exact meanAt_le (fun _ h' => h.sumF h') hw

theorem Valid.fpos (h : P.Valid A r lo hi) {w : Word} (hw : w.length ≤ r+1) :
    0 ≤ meanAt (r+1) (P.F r) w := by
  rw [← meanAt_const (r+1) 0 w]
  exact meanAt_le (fun _ h' => h.lo_pos.le.trans (h.range _ h').1) hw

theorem Valid.qpos (h : P.Valid A r lo hi) {Q : ℝ} (ha : Weight A Q)
    {w : Word} (hw : w.length = r) : 0 ≤ P.q w :=
  (ha.nonneg _).trans (h.step _ hw).2.2

theorem Valid.payT (h : P.Valid A r lo hi) {Q : ℝ} (ha : Weight A Q)
    {a : Word} (ha' : a.length = r+2) :
    let w := a.take r
    cap A a (P.k w) * meanAt (r+1) (P.F r) (a.drop (P.k w)) ≤ P.T r (P.F r) a := by
  let w := a.take r
  have hw : w.length = r := by simp [w,ha']
  obtain ⟨hk,hk',hq⟩ := h.step _ hw
  have hc : cap A a (P.k w) = cap A w (P.k w) := by
    have hi : P.k (a.take r) - 1 ≤ r := Nat.sub_le_iff_le_add.mpr hk'
    simp only [cap,w,List.take_take,min_eq_left hi]
  have hh : (a.drop (P.k w)).length ≤ r+1 := by rw [List.length_drop]; omega
  refine (mul_le_mul_of_nonneg_right (hc.le.trans hq) (h.fpos hh)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (h.qpos ha hw)
  change _ ≤ if P.k w = 1 then _ else _
  by_cases he : P.k w = 1
  · rw [ite_eq_left he,he,meanAt_self _ (by rw [List.length_drop]; omega)]
  rw [ite_eq_right he]
  exact h.proj_le (by rw [List.length_drop]; omega)

theorem Valid.payJ (h : P.Valid A r lo hi) {Q : ℝ} (ha : Weight A Q)
    {a : Word} (ha' : a.length = r+2) :
    cap A a (r+3) * meanAt (r+1) (P.F r) (a.drop (r+3)) ≤ P.J r a := by
  rw [List.drop_eq_nil_of_le (by omega)]
  have he := h.proj_le (w := []) (Nat.zero_le _)
  exact mul_le_mul (h.full _ ha') he (h.fpos (Nat.zero_le _))
    ((ha.nonneg _).trans (h.full _ ha'))

theorem Valid.meanT (h : P.Valid A r lo hi) {Q : ℝ} (ha : Weight A Q)
    {u : Word} (hu : u.length = r+1) :
    avg (fun c => P.T r (P.F r) (u++[c])) ≤ P.B r u := by
  let w := u.take r
  have hw : w.length = r := by simp [w,hu]
  obtain ⟨hk,hk',hq⟩ := h.step _ hw
  have h1 : r ≤ u.length := by omega
  simp only [T,B,List.take_append_of_le_length h1,avg_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (h.qpos ha hw)
  by_cases he : P.k (u.take r) = 1
  · simp only [he,ite_true,List.drop_append_of_le_length (show 1 ≤ u.length by omega)]
    have h2 : (u.drop 1).length = r := by rw [List.length_drop,hu,Nat.add_sub_cancel]
    rw [meanAt_self _ h2]
    exact h.sumF h2
  have he' : P.k (u.take r) ≤ u.length := by rw [hu]; exact hk'
  simp only [ite_eq_right he,List.drop_append_of_le_length he']
  change 1 ≤ P.k (u.take r) at hk
  exact (meanAt_step P.V (by rw [List.length_drop]; omega)).symm.le

theorem avg_discount {f b : Dir → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (he : 0 < d → ∃ c, d ≤ max (f c - b c) 0) :
    avg (fun i => min (f i) (b i)) ≤ avg f - d/6 := by
  have hl : d ≤ ∑ i, (f i - min (f i) (b i)) := by
    have hh (i : Dir) (_ : i ∈ univ) := sub_nonneg.mpr (min_le_left (f i) (b i))
    rcases hd.eq_or_lt with h0|h0
    · exact h0.ge.trans (sum_nonneg hh)
    obtain ⟨i,hi⟩ := he h0
    refine hi.trans (le_trans ?_ (single_le_sum hh (mem_univ i)))
    exact max_le (sub_le_sub_left (min_le_right _ _) _) (hh _ (mem_univ _))
  rw [sum_sub_distrib] at hl
  unfold avg
  linarith only [hl]

/-- Derive the full window inequality from a valid return policy; at `r = 12`, the second
branch consumes fifteen vertical lines, including the terminal line. -/
theorem Valid.window (h : P.Valid A r lo hi) {Q : ℝ} (ha : Weight A Q) :
    Window A (P.F r) (P.cost r) (r+1) lo hi where
  pos := h.lo_pos
  bounds := h.range
  pay a ha' := by
    have hw : (a.take r).length = r := by simp [ha']; omega
    obtain ⟨hk,hk',_⟩ := h.step _ hw
    rcases le_total (P.T r (P.F r) a) (P.J r a) with he|he
    · exact ⟨_,hk,by omega,(h.payT ha ha').trans_eq (min_eq_left he).symm⟩
    exact ⟨r+3,by omega,le_rfl,(h.payJ ha ha').trans_eq (min_eq_right he).symm⟩
  average u hu :=
    (avg_discount (f := fun c => P.T r (P.F r) (u++[c])) (b := fun c => P.J r (u++[c]))
      (h.lower _ hu) (h.rebate _ hu)).trans (sub_le_sub (h.meanT ha hu) le_rfl)

end Policy

end Mott.Walk
