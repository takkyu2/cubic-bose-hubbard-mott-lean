module

public import Mott.Tensor

/-! Exact intertwining with the sum of the two canonical Bose–Hubbard Hamiltonians. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

variable {t : Mask M}

theorem sub_forward (h : t.card = n) (j : Axis) (i : Fin n) (X : Labels L M) :
    sub h (X + delta (idx h i) j) = sub h X + delta i j := by
  funext k
  by_cases hk : k = i
  · subst k; simp [sub,delta]
  simp [sub,delta,hk,(idx_inj h).ne hk]

theorem sub_backward (h : t.card = n) (j : Axis) (i : Fin n) (X : Labels L M) :
    sub h (X - delta (idx h i) j) = sub h X - delta i j := by
  funext k
  by_cases hk : k = i
  · subst k; simp [sub,delta]
  simp [sub,delta,hk,(idx_inj h).ne hk]

theorem sub_out (h : t.card = n) {i : Fin M} (hi : i ∉ t) (j : Axis) (X : Labels L M) :
    sub h (X + delta i j) = sub h X ∧ sub h (X - delta i j) = sub h X := by
  have he (k : Fin n) : idx h k ≠ i := fun eq => hi (eq ▸ idx_mem h k)
  constructor <;> funext k <;> simp [sub,delta,he]

def walkSum (f : Labels L n → ℝ) (X : Labels L n) : ℝ :=
  ∑ j : Axis, ∑ i, (f (X+delta i j) + f (X-delta i j))

theorem kin_tensor (u : Fock L n → ℝ) (v : Fock L m → ℝ) (h : t.card = n) (k : tᶜ.card = m)
    (X : Labels L M) :
    kin (tensor u v) X t =
      walkSum (B L n *ᵥ u) (sub h X) * (B L m *ᵥ v) (sub k X) +
      (B L n *ᵥ u) (sub h X) * walkSum (B L m *ᵥ v) (sub k X) := by
  rw [kin,walkSum,walkSum,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_sum_compl t,← sub_sum h,← sub_sum k,sum_mul,mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    have ho := sub_out k (show idx h i ∉ tᶜ by simpa using idx_mem h i) j X
    rw [tensor_apply u v h k,tensor_apply u v h k,sub_forward,sub_backward,ho.1,ho.2,add_mul]
  · refine sum_congr rfl fun i _ => ?_
    have ho := sub_out h (mem_compl.mp (idx_mem k i)) j X
    rw [tensor_apply u v h k,tensor_apply u v h k,sub_forward,sub_backward,ho.1,ho.2,mul_add]

theorem old_tensor (g : ℝ) (u : Fock L n → ℝ) (v : Fock L m → ℝ) :
    old (M := M) g (tensor u v) = tensor (H L n g *ᵥ u) v + tensor u (H L m g *ᵥ v) := by
  funext X t
  rw [old,interaction,Pi.add_apply,Pi.add_apply]
  by_cases h : t.card = n
  · by_cases k : tᶜ.card = m
    · rw [coll_sum h,coll_sum k,kin_tensor u v h k,tensor_apply u v h k,
        tensor_apply _ v h k,tensor_apply u _ h k,B_H,B_H,walkSum,walkSum]
      ring
    simp [tensor,piece,k,kin]
  simp [tensor,piece,h,kin]

theorem tensor_eigen {u : Fock L n → ℝ} {v : Fock L m → ℝ} {a b : ℝ}
    (hu : H L n g *ᵥ u = a • u) (hv : H L m g *ᵥ v = b • v) :
    old (M := M) g (tensor u v) = (a+b) • tensor u v := by
  rw [old_tensor,hu,hv]
  funext X t
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,tensor,piece,mulVec_smul]
  split_ifs <;> ring

end Mott.Rep
