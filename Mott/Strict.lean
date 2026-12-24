module

public import Mott.Lower

/-! Strict energy comparison by the two parity projections. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

theorem strict_sector (hg : 0 < g) {a e p : ℝ} {u : Wave L M}
    (hu : u ≠ 0) (he : old g u = e • u)
    (hc : ∀ X t, u X tᶜ = p * u X t)
    (hp : ∃ s : Mask M, parity s = p)
    (hit : ∀ w : Mask M → ℝ, (∀ s, 0 ≤ w s) → (∀ s, parity s ≠ p → w s = 0) →
      (∀ s, parity s = p → 0 < w s) →
      ∃ t, a ≤ E L t.card g + E L tᶜ.card g ∧ u 0 t = 0 ∧ back w t ≠ 0) :
    a < e := by
  obtain ⟨d,f,hf,hd,hmin⟩ := block_pf L M hp hg
  let w := pad f
  have hn (X : Labels L M) (s : Mask M) : 0 ≤ w X s := by
    unfold w pad
    split
    · exact (hf _).le
    exact le_rfl
  have hoff (s : Mask M) (h : parity s ≠ p) : w 0 s = 0 := by simp [w,pad,h]
  have hon (s : Mask M) (h : parity s = p) : 0 < w 0 s := by
    rw [show w = pad f by rfl,pad_apply f 0 h]
    exact hf _
  obtain ⟨t,ht,hut,hback⟩ := hit (w 0) (hn 0) hoff hon
  have hwt : invrot w 0 t ≠ 0 := hback
  have hwe : old g (invrot w) = d • invrot w := by
    rw [invrot_R,pad_eigen hd,invrot_smul]
  have hl := ht.trans (old_lower hg.le hwe hwt)
  have hs (X s) (h : parity s ≠ p) : rot u X s = 0 := turn_ne (hc X) h
  have hr : R g (rot u) = e • rot u := by rw [← rot_old,he,rot_smul]
  have hne : cut p (rot u) ≠ 0 := by
    intro h
    apply hu
    apply rot_inj
    rw [← pad_cut hs,h]
    funext X s
    simp [pad,rot,turn]
  obtain ⟨hle,heq⟩ := hmin _ _ hne (cut_eigen hs hr)
  apply lt_of_le_of_lt hl
  apply hle.lt_of_ne
  intro hde
  obtain ⟨r,hr⟩ := heq hde.symm
  have hr0 : r ≠ 0 := by
    intro h
    rw [h,zero_smul] at hr
    exact hne hr
  have hturn : turn (u 0) = r • w 0 := by
    funext s
    by_cases h : parity s = p
    · rw [Pi.smul_apply,show w = pad f by rfl,pad_apply _ _ h]
      exact congrFun hr (0,⟨s,h⟩)
    simp only [turn_ne (hc 0) h,Pi.smul_apply,hoff s h,smul_zero]
  have hb := back_turn (u 0) t
  rw [hturn,hut,mul_zero] at hb
  simp only [back,Pi.smul_apply,smul_eq_mul,mul_left_comm (U _ _) r,← mul_sum] at hb
  exact mul_ne_zero hr0 hback hb

theorem tensor_parity_eig (p : ℝ) {u : Fock L n → ℝ} {v : Fock L m → ℝ} {a b : ℝ}
    (hu : H L n g *ᵥ u = a • u) (hv : H L m g *ᵥ v = b • v) :
    old (M := M) g (tensor u v + p • tensor v u) = (a+b) • (tensor u v + p • tensor v u) := by
  have h := old_linear (M := M) 1 p g (tensor u v) (tensor v u)
  rw [one_smul,one_smul,tensor_eigen hu hv,tensor_eigen hv hu,add_comm b a,smul_comm p,
    ← smul_add] at h
  exact h

theorem strict_convex (L n : ℕ) (hg : 0 < g) :
    2 * E L (n+1) g < E L (n+2) g + E L n g := by
  let M := 2*(n+1)
  let v := ψ L (n+2) g
  let w := ψ L n g
  let u : Wave L M := tensor v w + (1:ℝ) • tensor w v
  have hc : Fintype.card (Fin M) = 2*(n+1) := Fintype.card_fin _
  have hu : u ≠ 0 := by
    obtain ⟨t,ht⟩ := exists_mask (ι := Fin M) (n := n+2) (by omega)
    have hk : tᶜ.card = n := by rw [card_compl,hc]; omega
    have hp := base_pos g ht hk (0 : Labels L M)
    intro h
    have h0 := congrFun (congrFun h 0) t
    have hz : tensor w v (0 : Labels L M) t = 0 := by simp [tensor,piece,ht]
    simp only [u,Pi.add_apply,one_smul,hz,add_zero,Pi.zero_apply] at h0
    exact hp.ne' h0
  refine strict_sector (u := u) (p := 1) hg hu (tensor_parity_eig 1 (ψ_eig _ _ _) (ψ_eig _ _ _))
    ?_ ⟨∅,by simp [parity]⟩ ?_
  · intro X t
    simp only [u,one_smul,Pi.add_apply,tensor_compl,one_mul,add_comm]
  · intro f hf h0 h1
    obtain ⟨t,ht,hb⟩ := hit_even hc hf h0 h1
    have hk : tᶜ.card = n+1 := by rw [card_compl,hc]; omega
    refine ⟨t,by rw [ht,hk,two_mul],?_,hb⟩
    simp [u,tensor,piece,ht,hk]

end Mott.Rep
