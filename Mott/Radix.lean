module

public import Mott.Stride

/-! Base-six indexing and the six-child upper average checked simultaneously on a packet. -/

@[expose] public section
noncomputable section

open Classical Finset Mott.Walk.Lanes Mott.Walk.Plan.Envelope

namespace Mott.Walk.Plan.Grid

variable {a b d : Dir} {p u v w : Word} {n m i j k x y g s : ℕ} {r : Rates} {G : ℝ}

/-- Base six, most significant direction first. The length is carried separately. -/
def index : Word → ℕ := List.rec (motive := fun _ => ℕ) 0 fun d l t => d.val * 6^l.length + t

@[simp] theorem index_nil : index [] = 0 := rfl
@[simp] theorem index_cons (d : Dir) (w : Word) :
    index (d::w) = d.val*6^w.length + index w := rfl

theorem index_lt (w : Word) : index w < 6^w.length := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons d w ih =>
    rw [index_cons,List.length_cons,pow_succ']
    have he := Nat.mul_le_mul_right (6^w.length) d.isLt
    rw [Nat.succ_mul] at he
    omega

theorem index_append (u v : Word) :
    index (u++v) = index u * 6^v.length + index v := by
  induction u with
  | nil => simp
  | cons d u ih => simp only [List.cons_append,index_cons,List.length_append,pow_add,ih]; ring

theorem index_snoc (u : Word) (d : Dir) : index (u++[d]) = index u * 6 + d.val := by
  simp [index_append]

theorem index_drop (w : Word) (k : ℕ) :
    index w % 6^(w.length-k) = index (w.drop k) := by
  have he := index_append (w.take k) (w.drop k)
  rw [List.take_append_drop] at he
  rw [he,← List.length_drop,mul_comm (index (w.take k)),Nat.mul_add_mod,Nat.mod_eq_of_lt (index_lt _)]

theorem index_cut (u v : Word) : index (u++v) / 6^v.length = index u := by
  rw [index_append,add_comm,Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (index_lt _),zero_add]

def Bounded (F : Word → ℕ) (p : Word) (n x : ℕ) :=
  ∀ w : Word, w.length = n → F (p++w) ≤ lane 64 (index w) x

theorem Bounded.first {F : Word → ℕ} (h : Bounded F p (m+1) x) (a : Dir) :
    Bounded F (p++[a]) m (x >>> (64*(a.val*6^m))) := by
  intro w hw
  rw [List.append_assoc,List.singleton_append,lane_down,add_comm]
  simpa only [index_cons,hw] using h (a::w) (by simp [hw])

theorem Bounded.join {F : Word → ℕ} (h : ∀ a : Dir,
    Bounded F (p++[a]) m (x >>> (64*(a.val*6^m)))) : Bounded F p (m+1) x := by
  rintro (_ | ⟨a,w⟩) hw
  · simp at hw
  rw [List.length_cons,Nat.succ.injEq] at hw
  simpa only [List.append_assoc,List.singleton_append,lane_down,index_cons,hw,
    add_comm (index w)] using h a w hw

/-- Squeezing leaves unused high bits. Remove them before comparing
the complete integers, without changing any of the observed lanes. -/
def gathered (m x : ℕ) := gather m x &&& ((1 <<< (64*6^m))-1)

theorem gathered_at (hi : i < 6^m) :
    lane 64 i (gathered m x) = lane 64 i (gather m x) := by
  rw [gathered,lane_and,lane_low_mask,ite_eq_left hi,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (lane_lt _ _ _)]

def checkMean (m x y : ℕ) :=
  fit 64 (6^(m+1)) 31 x && fit 64 (6^m) 31 y &&
    covers 64 (6^m) (6*y) (gathered m x)

theorem mean (hn : p.length + m ≤ n) (h : Bounded (run r G n i) p (m+1) x)
    (hc : checkMean m x y) : Bounded (run r G n (i+1)) p m y := by
  simp only [checkMean,Bool.and_eq_true] at hc
  obtain ⟨⟨hx,hy⟩,hc⟩ := hc
  intro w hw
  have hi : index w < 6^m := hw ▸ index_lt w
  have h1 (t : ℕ) (ht : t < 6^m) : lane 64 t (gathered m x) < 2^(64-1) := by
    rw [gathered_at ht,gather_sum hx ht]
    have hl : (∑ a : Dir, lane 64 (t*6+a.val) x) ≤ ∑ _a : Dir, (2^31:ℕ) := by
      apply sum_le_sum
      intro a _
      exact (fit_bound (by decide) (by rw [pow_succ]; have := a.isLt; omega) (by decide) hx).le
    exact hl.trans_lt (by norm_num [Dir])
  have h2 (t : ℕ) (ht : t < 6^m) : 6 * lane 64 t y < 2^64 := by
    have := fit_bound (by decide) ht (by decide) hy
    omega
  have hs := lane_covers (by decide) hi h1 hc
  rw [lane_mul h2 hi,gathered_at hi,gather_sum hx hi] at hs
  refine average (by simp [hw,hn]) ((sum_le_sum fun a _ => ?_).trans hs)
  rw [List.append_assoc,← index_snoc]
  exact h _ (by simp [hw])

end Mott.Walk.Plan.Grid
