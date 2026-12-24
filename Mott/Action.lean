module

public import Mott.Inhomogeneous

/-! Intertwine the inhomogeneous Hamiltonian with the two-copy generator before projecting. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

theorem transfer_rot (x y : Site L) (v : Wave L M) :
    transfer M x y (rot v) = rot (transfer M x y v) := by
  funext X s
  simp only [transfer,LinearMap.coe_mk,AddHom.coe_mk,rot,turn,mul_sum]
  rw [sum_comm (s := (univ : Finset (Mask M)))]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : X i = x <;> simp [h]

theorem transfer_pair (x y : Site L) (u v : Fock L n → ℝ) :
    transfer M x y (rotatePair M u v) =
      rotatePair M (hop n x y *ᵥ u) v + rotatePair M u (hop n x y *ᵥ v) := by
  have h : transfer M x y (tensor u v) =
      tensor (hop n x y *ᵥ u) v + tensor u (hop n x y *ᵥ v) := by
    funext X t
    simp only [transfer,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply]
    rw [← sum_add_sum_compl t,← half_same,← tensor_compl (hop n x y *ᵥ v) u X t,
      ← half_same]
    simp only [half,maskMove,Bool.false_eq_true,ite_false,tensor_compl]
  change transfer M x y (rot _) = rot _ + rot _
  rw [transfer_rot,h]
  funext X s
  simp only [rot,turn,Pi.add_apply,mul_add,sum_add_distrib]

theorem scatter_pair (u v : Fock L n → ℝ) :
    scatter L M (rotatePair M u v) =
      rotatePair M (diagonal pairs *ᵥ u) v + rotatePair M u (diagonal pairs *ᵥ v) := by
  have h : old (M := M) 1 (tensor u v) + kin (tensor u v) =
      tensor (diagonal pairs *ᵥ u) v + tensor u (diagonal pairs *ᵥ v) := by
    funext X t
    simp only [Pi.add_apply,old,interaction,sub_add_cancel]
    by_cases he : t.card = n
    · by_cases hk : tᶜ.card = n
      · rw [coll_sum he,coll_sum hk,tensor_apply u v he hk,tensor_apply _ v he hk,
          tensor_apply u _ he hk,B_diag,B_diag]
        ring
      simp [tensor,piece,hk]
    simp [tensor,piece,he]
  have hr (a b : Wave L M) : rot (a+b) = rot a + rot b := by
    funext X s; simp [rot,turn,mul_add,sum_add_distrib]
  change scatter L M (rot _) = rot _ + rot _
  rw [← hr,← h,hr,rot_old,rot_kin]
  funext X s
  simp only [scatter,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,R,sub_add_cancel]

theorem joint_pair (T : Rates L) (u v : Fock L n → ℝ) :
    joint T M (rotatePair M u v) =
      rotatePair M (canon T n *ᵥ u) v + rotatePair M u (canon T n *ᵥ v) := by
  simp only [joint,canon,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    scatter_pair,transfer_pair,sub_mulVec,sum_mulVec,smul_mulVec,map_sub,map_sum,map_smul,
    smul_add,sum_add_distrib]
  abel

theorem joint_eigen {T : Rates L} {u v : Fock L n → ℝ} {a b : ℝ}
    (hu : canon T n *ᵥ u = a • u) (hv : canon T n *ᵥ v = b • v) :
    joint T M (rotatePair M u v) = (a+b) • rotatePair M u v := by
  rw [joint_pair,hu,hv,map_smul,LinearMap.smul_apply,map_smul,add_smul]

theorem cone_sum (v : Fock L n → Fock L n → ℝ) :
    Cone (∑ i, v i) ↔ 0 ≤ ∑ i, ∑ j, rotatePair (2*n) (v i) (v j) := by
  change 0 ≤ rotatePair (2*n) (∑ i, v i) (∑ j, v j) ↔ _
  rw [map_sum (rotatePair (2*n) (L := L) (n := n)),LinearMap.sum_apply]
  simp only [map_sum]

set_option maxHeartbeats 700000 in
theorem projected_cone {T : Rates L} (ht : ∀ x y, x ≠ y → 0 ≤ T x y)
    (v : Fock L n → Fock L n → ℝ) (d : Fock L n → ℝ) (he : ∀ i, canon T n *ᵥ v i = d i • v i)
    {f : ℝ} (hf : ∀ i, f ≤ d i) (hv : Cone (∑ i, v i)) :
    Cone (∑ i, if d i = f then v i else 0) := by
  let w (p : Fock L n × Fock L n) := rotatePair (2*n) (v p.1) (v p.2)
  let a (p : Fock L n × Fock L n) := d p.1 + d p.2
  obtain ⟨D,hD⟩ := joint_bound ht (2*n)
  have hw : 0 ≤ ∑ p, w p := by
    rw [Fintype.sum_prod_type]
    exact (cone_sum v).mp hv
  have hp := positive_projection _ hD w a (fun p => joint_eigen (he p.1) (he p.2))
    (fun p => add_le_add (hf p.1) (hf p.2)) hw
  apply (cone_sum _).mpr
  rw [Fintype.sum_prod_type] at hp
  refine hp.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  have eq : a (i,j) = f + f ↔ d i = f ∧ d j = f := by
    change d i + d j = _ ↔ _
    constructor
    · intro h; constructor <;> linarith [hf i,hf j]
    rintro ⟨h,k⟩; rw [h,k]
  by_cases hi : d i = f <;> by_cases hj : d j = f <;> simp [eq,w,hi,hj]

end Mott.Gas
