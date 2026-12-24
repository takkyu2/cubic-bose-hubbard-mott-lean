module

public import Mott.Split

/-! Symmetric tensor products realize the two uncoupled onsite energies. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

def piece (u : Fock L n → ℝ) : Wave L M := fun X t =>
  if h : t.card = n then (B L n *ᵥ u) (sub h X) else 0

def tensor (u : Fock L n → ℝ) (v : Fock L m → ℝ) : Wave L M := fun X t =>
  piece u X t * piece v X tᶜ

variable {t : Mask M}

theorem tensor_apply (u : Fock L n → ℝ) (v : Fock L m → ℝ) (h : t.card = n) (k : tᶜ.card = m)
    (X : Labels L M) :
    tensor u v X t = (B L n *ᵥ u) (sub h X) * (B L m *ᵥ v) (sub k X) := by
  simp only [tensor,piece,dite_eq_left h,dite_eq_left k]

theorem tensor_compl (u : Fock L n → ℝ) (v : Fock L m → ℝ) (X : Labels L M) (t : Mask M) :
    tensor u v X tᶜ = tensor v u X t := by
  rw [tensor,tensor,compl_compl,mul_comm]

theorem piece_swap (u : Fock L n → ℝ) {i j : Fin M} {X : Labels L M}
    (hij : z t i ≠ z t j) (he : X i = X j) : piece u X (both i j t) = piece u X t := by
  have h1 := both_card hij
  by_cases h : t.card = n
  · rw [piece,piece,dite_eq_left (h1.trans h),dite_eq_left h,B_mulVec,B_mulVec,sub_swap h hij _ he]
  rw [piece,piece,dite_eq_right (mt (h1.symm.trans ·) h),dite_eq_right h]

theorem tensor_swap (u : Fock L n → ℝ) (v : Fock L m → ℝ) {i j : Fin M} {X : Labels L M}
    (hij : z t i ≠ z t j) (he : X i = X j) :
    tensor u v X (both i j t) = tensor u v X t := by
  have hc : z tᶜ i ≠ z tᶜ j := by simp [z_compl,hij]
  rw [tensor,tensor,both_compl,piece_swap u hij he,piece_swap v hc he]

theorem interaction (u : Fock L n → ℝ) (v : Fock L m → ℝ) (X : Labels L M) (t : Mask M) :
    (∑ i, ∑ j, collision X i j * (tensor u v X t - exchange i j (tensor u v X) t)) =
    ((∑ i ∈ t, ∑ j ∈ t, collision X i j) + (∑ i ∈ tᶜ, ∑ j ∈ tᶜ, collision X i j)) *
      tensor u v X t := by
  rw [← sum_add_sum_compl t,add_mul,sum_mul,sum_mul]
  have hsame (i j : Fin M) (he : z t i = z t j) :
      collision X i j * (tensor u v X t - exchange i j (tensor u v X) t) =
      collision X i j * tensor u v X t := by simp only [exchange,ite_eq_left he,sub_zero]
  have hdiff (i j : Fin M) (he : z t i ≠ z t j) :
      collision X i j * (tensor u v X t - exchange i j (tensor u v X) t) = 0 := by
    by_cases hh : X i = X j
    · rw [exchange,ite_eq_right he,tensor_swap _ _ he hh,sub_self,mul_zero]
    simp [collision,hh]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [← sum_add_sum_compl t,sum_mul,sum_eq_zero (s := tᶜ) (fun j hj =>
      hdiff i j ((z_ne_iff _ _ _).mpr (.inl ⟨hi,mem_compl.mp hj⟩))),add_zero]
    exact sum_congr rfl fun j hj => hsame i j (by simp [z,hi,hj])
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_add_sum_compl t,sum_mul,sum_eq_zero (s := t) (fun j hj =>
    hdiff i j ((z_ne_iff _ _ _).mpr (.inr ⟨mem_compl.mp hi,hj⟩))),zero_add]
  exact sum_congr rfl fun j hj => hsame i j (by simp [z,mem_compl.mp hi,mem_compl.mp hj])

end Mott.Rep
