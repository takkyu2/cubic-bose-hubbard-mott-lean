module

public import Mott.Strict

/-! The balanced physical product rotates to a strictly positive vector on the even block. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

theorem tensor_minus (u : Fock L n → ℝ) (v : Fock L m → ℝ) (X : Labels L M) (t : Mask M) :
    (tensor u v - tensor v u : Wave L M) X tᶜ = -1 * (tensor u v - tensor v u : Wave L M) X t := by
  simp only [Pi.sub_apply,tensor_compl]; ring

theorem base_parity (L M n : ℕ) (g : ℝ) (X : Labels L M) (s : Mask M) (hs : parity s ≠ 1) :
    rot (baseWave L M n n g) X s = 0 :=
  turn_ne (fun t => (tensor_compl _ _ X t).trans (one_mul _).symm) hs

theorem base_origin (L M n : ℕ) (g : ℝ) (X : Labels L M) (hM : M = 2*n) :
    0 < rot (baseWave L M n n g) X ∅ := by
  have he (t : Mask M) : U ∅ t = 1 := by simp [U,chi,phase]
  simp only [rot,turn,he,one_mul]
  have ha : Fintype.card (Fin M) = 2*n := (Fintype.card_fin _).trans hM
  obtain ⟨t,ht⟩ := exists_mask (ι := Fin M) (n := n) (by omega)
  apply sum_pos' _ ⟨t,mem_univ _,base_pos g ht (by rw [card_compl,ha]; omega) X⟩
  intro u _
  by_cases hu : u.card = n
  · exact (base_pos g hu (by rw [card_compl,ha,hu]; omega) X).le
  simp [baseWave,tensor,piece,hu]

/-- The complete even ground vector in the rotated basis. -/
theorem base_positive (L M n : ℕ) (hg : 0 < g) (hM : M = 2*n) :
    ∀ X s, parity s = 1 → 0 < rot (baseWave L M n n g) X s := by
  let w := baseWave L M n n g
  have hh : ∃ s : Mask M, parity s = 1 := ⟨∅,by simp [parity]⟩
  obtain ⟨d,f,hf,hd,hmin⟩ := block_pf L M hh hg
  have hp : ∀ s : Mask M, parity s = 1 → 0 < pad f 0 s := by
    intro s hs; rw [pad_apply _ _ hs]; exact hf _
  have hn : ∀ s : Mask M, 0 ≤ pad f 0 s := by
    intro s
    by_cases h : parity s = 1
    · exact (hp _ h).le
    simp [pad,h]
  have hM' : Fintype.card (Fin M) = 2*n := (Fintype.card_fin _).trans hM
  obtain ⟨t,ht,hb⟩ := hit_even hM' hn (fun s hs => by simp [pad,hs]) hp
  have he : old g (invrot (pad f)) = d • invrot (pad f) := by
    rw [invrot_R,pad_eigen hd,invrot_smul]
  have hb' : invrot (pad f) 0 t ≠ 0 := hb
  have hle := old_lower hg.le he hb'
  rw [card_compl,hM',ht,show 2*n-n=n by omega] at hle
  have hw : old g w = (E L n g + E L n g) • w := tensor_eigen (ψ_eig _ _ _) (ψ_eig _ _ _)
  have hr : R g (rot w) = (E L n g + E L n g) • rot w := by rw [← rot_old,hw,rot_smul]
  let a : Part L M 1 := (0,⟨∅,by simp [parity]⟩)
  have h0 : 0 < cut 1 (rot w) a := base_origin L M n g 0 hM
  have hne : cut 1 (rot w) ≠ 0 := fun h => h0.ne' (congrFun h a)
  obtain ⟨h1,h2⟩ := hmin _ _ hne (cut_eigen (base_parity _ _ _ _) hr)
  obtain ⟨r,hr'⟩ := h2 (le_antisymm hle h1)
  rw [hr',Pi.smul_apply,smul_eq_mul] at h0
  have hrp : 0 < r := pos_of_mul_pos_left h0 (hf _).le
  intro X s hs
  change 0 < cut 1 (rot w) (X,⟨s,hs⟩)
  rw [hr',Pi.smul_apply,smul_eq_mul]
  exact mul_pos hrp (hf _)

theorem base_nn (L M n : ℕ) (hg : 0 < g) (hM : M = 2*n) (X : Labels L M) (s : Mask M) :
    0 ≤ rot (baseWave L M n n g) X s := by
  by_cases hs : parity s = 1
  · exact (base_positive L M n hg hM X s hs).le
  exact (base_parity _ _ _ _ _ _ hs).ge

end Mott.Rep
