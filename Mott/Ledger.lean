module

public import Mott.CanonBook

/-! Integer tests for rounded conditional means and for the overlap of two successive return credits. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Plan

variable {a b c : Dir} {u v w : Word} {n m : ℕ}

/-- One scale for all block costs. V and the credits C are integers,
with real d = 6 C. There are no divisions in the local tests. -/
structure Sheet where
  s : ℕ
  V : Word → ℕ
  K : Word → ℕ
  Q : Word → ℕ
  C : Word → ℕ

namespace Sheet

variable (D : Sheet)

def book : Book :=
  ⟨fun w => D.V w,D.K,fun w => D.Q w/(D.s:ℝ),fun u => 6 * (D.C u:ℝ)⟩

def child (w : Word) (a : Dir) := w++[clip (used w) a]

def back (w : Word) (k : ℕ) := norm (w.drop k)

def head (w : Word) (n : ℕ) := norm (w.take n)

def short (w : Word) := 6*(D.Q w*D.V (back w (D.K w))) ≤
    D.s * (6*D.V w + ∑ a, D.C (child w a))

def rounded (w : Word) := (∑ a, D.V (child w a)) ≤ 6*D.V w

def cost (n : ℕ) (u : Word) :=
  let w := head u n
  D.Q w * D.V (back u (D.K w))

def ahead (n : ℕ) (u : Word) (a : Dir) (j : ℕ) : Prop :=
  let v := u++[a]
  let w := head v n
  let pay := 6*D.s * D.C u + j * D.V []
  if D.K w = 1 then
    D.s * pay + D.Q w * (D.s * D.C (back v 1)) ≤ D.Q w * D.cost n (v.drop 1)
  else pay ≤ D.cost n v

structure Valid (r : Rates) (G : ℝ) (n : ℕ) : Prop where
  pos : 0 < D.s
  node : ∀ w : Word, Canon w → w.length < n → D.rounded w
  row : ∀ w ∈ cone n [],
    1 ≤ D.K w ∧ D.K w ≤ n+1 ∧ cap (mass r G) w (D.K w) * D.s ≤ D.Q w ∧ D.short w
  extension : ∀ u ∈ cone (n+1) [],
    D.s * D.C u < D.cost n u ∧ (0 < D.C u →
      ∃ a, ∃ j : ℕ, cap (mass r G) (u++[a]) (n+3) * D.s ≤ j ∧ D.ahead n u a j)

variable {D : Sheet} {r : Rates} {G : ℝ}

theorem apply_rounded (h : D.rounded w) :
    avg (fun a => D.book.V (w++[clip (used w) a])) ≤ D.book.V w := by
  rw [avg,div_le_iff₀ (by norm_num),mul_comm]
  change (∑ a, (D.V (child w a) : ℝ)) ≤ 6*D.V w
  exact_mod_cast h

theorem apply_short (hs : 0 < D.s) (h : D.short w) :
    D.book.q w * D.book.V (norm (w.drop (D.book.k w))) -
      (∑ a, D.book.d (w++[clip (used w) a]))/36 ≤ D.book.V w := by
  have hi : (0 : ℝ) < D.s := by exact_mod_cast hs
  have he : 6 * ((D.Q w:ℝ)*D.V (back w (D.K w))) ≤
      D.s * (6*(D.V w:ℝ) + ∑ a, (D.C (child w a):ℝ)) := by exact_mod_cast h
  change (D.Q w:ℝ)/D.s*D.V (back w (D.K w)) -
    (∑ a, 6*(D.C (child w a):ℝ))/36 ≤ D.V w
  rw [← mul_sum]
  field_simp
  linarith only [he]

theorem ext_cost (hs : 0 < D.s) (n : ℕ) (u : Word) :
    D.book.lift.ext n u * D.s = (D.cost n u:ℝ) - D.s * (D.C (norm u):ℝ) := by
  have hi : (0 : ℝ) < D.s := by exact_mod_cast hs
  simp only [Book.ext,Book.base,Book.lift,book,Function.comp_apply,cost,head,back,Nat.cast_mul]
  field_simp

theorem ext_pos (h : D.Valid r G n) (hu : u ∈ cone (n+1) []) :
    0 < D.book.lift.ext n u := by
  have hs : (0:ℝ) < D.s := by exact_mod_cast h.pos
  apply (mul_pos_iff_of_pos_right hs).mp
  rw [ext_cost h.pos,((root_mem _).mp hu).1.normal,sub_pos]
  exact_mod_cast (h.extension _ hu).1

theorem ext_bounds (h : D.Valid r G n) : ∃ lo hi, 0 < lo ∧
    ∀ u ∈ cone (n+1) [], lo ≤ D.book.lift.ext n u ∧ D.book.lift.ext n u ≤ hi := by
  have hn : (cone (n+1) []).Nonempty :=
    ⟨_,Book.mem_norm (w := List.replicate (n+1) 0) (by simp)⟩
  obtain ⟨a,ha,hl⟩ := exists_min_image _ (D.book.lift.ext n) hn
  obtain ⟨b,_,hh⟩ := exists_max_image _ (D.book.lift.ext n) hn
  exact ⟨_,_,ext_pos h ha,fun u hu => ⟨hl u hu,hh u hu⟩⟩

end Sheet

namespace Sheet

variable {D : Sheet} {r : Rates} {G : ℝ} {j : ℕ}

theorem next_one (hs : 0 < D.s) (hk : D.K (head v n) = 1) :
    D.book.lift.next n v * (D.s:ℝ)^2 =
      D.Q (head v n) * ((D.cost n (v.drop 1):ℝ) - D.s * (D.C (back v 1):ℝ)) := by
  have hi : (0:ℝ) < D.s := by exact_mod_cast hs
  change (D.Q (head v n):ℝ)/D.s *
    (if D.K (head v n) = 1 then D.book.lift.ext n (v.drop 1) else _) * _ = _
  rw [ite_eq_left hk,back,← ext_cost hs]
  field_simp

theorem next_other (hs : 0 < D.s) (hk : D.K (head v n) ≠ 1) :
    D.book.lift.next n v * (D.s:ℝ) = D.cost n v := by
  have hi : (0:ℝ) < D.s := by exact_mod_cast hs
  change (D.Q (head v n):ℝ)/D.s *
    (if D.K (head v n) = 1 then D.book.lift.ext n (v.drop 1)
      else (D.V (back v (D.K (head v n))):ℝ)) * _ = _
  rw [ite_eq_right hk,cost,Nat.cast_mul]
  field_simp

theorem apply_ahead (hs : 0 < D.s)
    (hj : cap (mass r G) (u++[a]) (n+3) * D.s ≤ j) (h : D.ahead n u a j) :
    D.book.d u + D.book.lift.alt (mass r G) n (u++[a]) ≤ D.book.lift.next n (u++[a]) := by
  have hi : (0:ℝ) < D.s := by exact_mod_cast hs
  let v := u++[a]
  let w := head v n
  let pay := 6*D.s*D.C u+j*D.V []
  have hpay : (D.book.d u+D.book.lift.alt (mass r G) n v)*D.s ≤ (pay:ℝ) := by
    simp only [Book.alt,Book.lift,book,Function.comp_apply,norm_nil,pay,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat]
    unfold v
    linarith only [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) (D.V []))]
  apply (mul_le_mul_iff_left₀ hi).mp
  apply hpay.trans
  change (pay:ℝ) ≤ D.book.lift.next n v * D.s
  change if D.K w = 1 then D.s * pay + D.Q w * (D.s * D.C (back v 1)) ≤
    D.Q w * D.cost n (v.drop 1) else pay ≤ D.cost n v at h
  split at h
  · next hk =>
    apply (mul_le_mul_iff_left₀ hi).mp
    rw [mul_assoc,← sq,next_one hs hk]
    have hc : (D.s:ℝ) * pay + D.Q w * (D.s * (D.C (back v 1):ℝ)) ≤
        D.Q w * (D.cost n (v.drop 1):ℝ) := by exact_mod_cast h
    unfold w at hc
    linarith only [hc]
  · next hk =>
    rw [next_other hs hk]
    exact_mod_cast h

theorem Valid.reduced (h : D.Valid r G n) :
    ∃ lo hi, D.book.Reduced r G n lo hi := by
  obtain ⟨lo,hi,hl,hb⟩ := ext_bounds h
  refine ⟨lo,hi,hl,fun w hw hn => apply_rounded (h.node _ hw hn),?_,
    fun w hw => apply_short h.pos (h.row _ hw).2.2.2,hb,?_⟩
  · intro w hw
    obtain ⟨h1,h2,h3,_⟩ := h.row _ hw
    exact ⟨h1,h2,(le_div_iff₀ (show (0:ℝ) < D.s by exact_mod_cast h.pos)).mpr h3⟩
  intro u hu
  refine ⟨by simp [book],fun hp => ?_⟩
  have hc : 0 < D.C u := by simpa [book] using hp
  obtain ⟨a,j,hj,hk⟩ := (h.extension _ hu).2 hc
  exact ⟨a,apply_ahead h.pos hj hk⟩

theorem Valid.certified (h : D.Valid r G n) (hr : 0 < r.β) (hg : 0 < G) : Certified r G := by
  obtain ⟨_,_,h'⟩ := h.reduced
  exact h'.good.certified hr hg

end Sheet

end Mott.Walk.Plan
