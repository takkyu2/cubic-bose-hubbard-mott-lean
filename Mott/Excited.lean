module

public import Mott.Strict

/-! Every excited mode at fixed filling costs strictly more than a separated particle and hole. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

theorem skew_nonzero (hM : M = 2*n) (g : ℝ) (i : Fock L n)
    (he : E L n g < energies L n g i) :
    (tensor (mode g i) (ψ L n g) + (-1:ℝ) • tensor (ψ L n g) (mode g i) : Wave L M) ≠ 0 := by
  intro h
  obtain ⟨t,ht⟩ := exists_mask (ι := Fin M) (n := n) (by rw [Fintype.card_fin,hM]; omega)
  have hk : tᶜ.card = n := by rw [card_compl,Fintype.card_fin]; omega
  let F := (B L n *ᵥ mode g i)
  let G := (B L n *ᵥ ψ L n g)
  have hn : G 0 ≠ 0 := (lift_pos _ _).ne'
  let r := F 0 / G 0
  have hs : mode g i = r • ψ L n g := by
    apply B_injective L n
    rw [mulVec_smul]
    funext A
    have hv := congrFun (congrFun h (combine ht hk A 0)) t
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,tensor_apply _ _ ht hk,
      sub_combine_left,sub_combine_right,neg_one_mul,Pi.zero_apply] at hv
    change F A * G 0 + -(G A * F 0) = 0 at hv
    change F A = F 0/G 0 * G A
    rw [div_mul_eq_mul_div,eq_div_iff hn]
    linarith only [hv]
  have h1 : H L n g *ᵥ mode g i = E L n g • mode g i := by
    rw [hs,mulVec_smul,ψ_eig,smul_comm]
  have h2 := mode_eigen g i
  rw [h1] at h2
  have hz := (smul_eq_zero.mp (show (E L n g - energies L n g i) • mode g i = 0 by
    rw [sub_smul,h2,sub_self])).resolve_left (sub_ne_zero.mpr he.ne)
  have hv := mode_unit g i
  rw [hz,zero_dotProduct] at hv
  exact zero_ne_one hv

theorem excited_bound (hg : 0 < g) {i : Fock L (n+1)}
    (hi : E L (n+1) g < energies L (n+1) g i) :
    E L (n+2) g + E L n g < energies L (n+1) g i + E L (n+1) g := by
  let M := 2*(n+1)
  let u : Wave L M := tensor (mode g i) (ψ L (n+1) g) +
    (-1:ℝ) • tensor (ψ L (n+1) g) (mode g i)
  have hc : Fintype.card (Fin M) = 2*(n+1) := Fintype.card_fin _
  let k : Fin M := ⟨0,by unfold M; omega⟩
  have hp : parity (flip k ∅) = -1 := by rw [parity_flip]; simp [parity]
  refine strict_sector (u := u) (p := -1) hg (skew_nonzero rfl g i hi)
    (tensor_parity_eig (-1) (mode_eigen g i) (ψ_eig _ _ _)) ?_ ⟨_,hp⟩ ?_
  · intro X t
    simp only [u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,tensor_compl]
    ring
  intro f hf h0 h1
  obtain ⟨t,ht,hb⟩ := hit_odd hc k hf h0 h1
  have hne : t.card ≠ n+1 := by omega
  refine ⟨t,?_,by simp [u,tensor,piece,hne],hb⟩
  rw [card_compl,hc]
  rcases ht with h|h
  · rw [h,show 2*(n+1)-(n+1+1) = n by omega]
  rw [show t.card = n by omega,show 2*(n+1)-n = n+2 by omega,add_comm]

end Mott.Rep
