module

public import Mott.Tail

/-! Elimination of the last segment after summing all choices of next site. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Kernel

variable {ι κ η : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
  [Fintype ι] [Fintype κ] [Fintype η]

/-- Peel a terminal event in either orientation. The two bounds use the
two sides of the same rooted cut and therefore add without a factor of two. -/
structure Trim (A : Clock κ) (B : Clock ι) (E : Extra ι κ) (p : κ) (U D : ℝ) : Prop where
  before : Tail A B E p D
  after : Tail A.reverse B.reverse E p U

namespace Trim

variable {A : Clock κ} {B : Clock ι} {E : Extra ι κ} {p : κ} {U D : ℝ}

theorem at_cut (h : Trim A B E p U D) (S : Finset ι) (hp : E.f p ∉ S) :
    B.crossing (E.f p) S ≤ A.past (pull E.f S) *
      (B.edge S (E.f p) / if E.q ∈ S then D else U) * A.future (insert p (pull E.f S)) := by
  have h1 := h.before.past S hp
  have h2 := h.after.past (insert (E.f p) S)ᶜ (by simp)
  rw [pull_compl,pull_insert] at h2
  rw [Clock.crossing,ite_eq_right hp,Clock.future,Clock.future]
  have he := mul_le_mul
    (mul_le_mul_of_nonneg_right h1 (B.nonneg S (E.f p)))
    h2 (B.reverse.past_nn _) (mul_nonneg
      (mul_nonneg (A.past_nn _) (Tail.weight_nn h.before.pos _)) (B.nonneg _ _))
  apply he.trans
  by_cases hq : E.q ∈ S
  · simp only [Tail.weight,mem_compl,mem_insert,hq,or_true,not_true_eq_false,
      ite_true,ite_false,mul_one]; exact le_of_eq (by ring)
  simp only [Tail.weight,mem_compl,mem_insert,hq,(E.other p).symm,or_self,not_false_eq_true,
    ite_true,ite_false,mul_one]
  exact le_of_eq (by ring)

def price (B : Clock ι) (E : Extra ι κ) (p : κ) (U D : ℝ) (T : Finset κ) :=
  B.edge (E.off T) (E.f p)/U + B.edge (E.on T) (E.f p)/D

def term (A : Clock κ) (p : κ) (cost : Finset κ → ℝ) (S : Finset κ) :=
  if p ∈ S then 0 else A.past S * cost S * A.future (insert p S)

theorem upper (h : Trim A B E p U D) :
    B.value ≤ ∑ S, term A p (price B E p U D) S := by
  have : Nonempty ι := ⟨E.q⟩
  rw [B.root (E.f p),E.split_sets]
  apply sum_le_sum
  intro S _
  by_cases hp : p ∈ S
  · simp [Clock.crossing,term,hp]
  have h1 := h.at_cut (E.off S) (by simpa using hp)
  have h2 := h.at_cut (E.on S) (by simpa using hp)
  simp only [Extra.q_off,Extra.q_on,Extra.pull_off,Extra.pull_on,ite_false,ite_true] at h1 h2
  rw [term,ite_eq_right hp,price,mul_add,add_mul]
  exact add_le_add h1 h2

omit [DecidableEq η] in
theorem family {C : η → Clock ι} (h : ∀ i, Trim A (C i) E p U D)
    (he : ∀ S : Finset κ, p ∉ S → ∑ i, price (C i) E p U D S ≤ A.edge S p) :
    ∑ i, (C i).value ≤ A.value := by
  have : Nonempty κ := ⟨p⟩
  apply le_trans (sum_le_sum fun i _ => (h i).upper)
  rw [sum_comm,A.root p]
  refine sum_le_sum fun S _ => ?_
  by_cases hp : p ∈ S
  · simp [term,Clock.crossing,hp]
  simp only [term,Clock.crossing,ite_eq_right hp,← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he S hp) (A.past_nn _)) (A.future_nn _)

end Trim

end Mott.Kernel
