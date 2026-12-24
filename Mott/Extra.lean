module

public import Mott.Join

/-! Split a subset sum by presence of the additional endpoint. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Kernel

variable {ι κ η : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
  [Fintype ι] [Fintype κ] [Fintype η]

/-- A finite set of events extended by one distinguished event q. -/
structure Extra (ι κ : Type) where
  f : κ ↪ ι
  q : ι
  other : ∀ i, f i ≠ q
  all : ∀ j : ι, j ≠ q → ∃ i, f i = j

namespace Extra

variable (E : Extra ι κ)

def off (S : Finset κ) := S.map E.f
def on (S : Finset κ) := insert E.q (E.off S)

omit [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] in
@[simp] theorem mem_off (S : Finset κ) (i : κ) : E.f i ∈ E.off S ↔ i ∈ S := by
  simp [off]

omit [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] in
@[simp] theorem q_off (S : Finset κ) : E.q ∉ E.off S := by
  simp [off,E.other]

omit [Fintype ι] [DecidableEq κ] [Fintype κ] in
@[simp] theorem mem_on (S : Finset κ) (i : κ) : E.f i ∈ E.on S ↔ i ∈ S := by
  simp [on,E.other]

omit [Fintype ι] [DecidableEq κ] [Fintype κ] in
@[simp] theorem q_on (S : Finset κ) : E.q ∈ E.on S := mem_insert_self _ _

omit [Fintype ι] [DecidableEq κ] in
@[simp] theorem pull_off (S : Finset κ) : pull E.f (E.off S) = S := by
  ext; simp

omit [Fintype ι] [DecidableEq κ] in
@[simp] theorem pull_on (S : Finset κ) : pull E.f (E.on S) = S := by
  ext; simp

omit [Fintype ι] [DecidableEq κ] in
theorem off_pull {S : Finset ι} (h : E.q ∉ S) : E.off (pull E.f S) = S := by
  ext j
  by_cases hj : j = E.q
  · simp [hj,h]
  obtain ⟨i,rfl⟩ := E.all j hj
  simp

omit [Fintype ι] [DecidableEq κ] in
theorem on_pull {S : Finset ι} (h : E.q ∈ S) : E.on (pull E.f S) = S := by
  ext j
  by_cases hj : j = E.q
  · simp [hj,h]
  obtain ⟨i,rfl⟩ := E.all j hj
  simp

omit [Fintype ι] [DecidableEq κ] in
theorem split (S : Finset ι) (g : ι → ℝ) :
    ∑ j ∈ S, g j = (∑ i ∈ pull E.f S, g (E.f i)) + if E.q ∈ S then g E.q else 0 := by
  by_cases h : E.q ∈ S
  · conv_lhs => rw [← E.on_pull h,on,sum_insert (q_off _ _),off,sum_map]
    rw [ite_eq_left h,add_comm]
  conv_lhs => rw [← E.off_pull h,off,sum_map]
  rw [ite_eq_right h,add_zero]

def halves : (Finset κ ⊕ Finset κ) ≃ Finset ι where
  toFun := Sum.elim E.off E.on
  invFun S := if E.q ∈ S then Sum.inr (pull E.f S) else Sum.inl (pull E.f S)
  left_inv := by rintro (S|S) <;> simp
  right_inv S := by
    by_cases h : E.q ∈ S
    · simp [h,E.on_pull h]
    simp [h,E.off_pull h]

omit [DecidableEq κ] in
theorem split_sets (g : Finset ι → ℝ) :
    ∑ S, g S = ∑ S, (g (E.off S) + g (E.on S)) := by
  rw [← Equiv.sum_comp E.halves g,Fintype.sum_sum_type,sum_add_distrib]
  rfl

end Extra

end Mott.Kernel
