module

public import Mott.Product
public import Mott.Connected

/-! An energy lower bound on every occupied color component by the maximum principle. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

theorem old_linear (a b g : ℝ) (u v : Wave L M) :
    old g (a • u + b • v) = a • old g u + b • old g v := by
  funext X t
  simp only [old,kin,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  rw [mul_sub a,mul_sub b,sub_add_sub_comm]
  congr 1
  · rw [mul_left_comm a,mul_left_comm b,← mul_add]
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp only [exchange,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; split <;> ring
  · simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def baseWave (L M n m : ℕ) (g : ℝ) : Wave L M := tensor (ψ L n g) (ψ L m g)

theorem lift_pos (g : ℝ) (X : Labels L n) : 0 < (B L n *ᵥ ψ L n g) X := by
  rw [B_mulVec]
  exact div_pos (ψ_pos _ _) (Real.sqrt_pos.mpr (copies_pos _))

theorem base_pos {t : Mask M} (g : ℝ) (h : t.card = n) (k : tᶜ.card = m) (X : Labels L M) :
    0 < baseWave L M n m g X t := by
  rw [baseWave,tensor_apply _ _ h k]
  exact mul_pos (lift_pos _ _) (lift_pos _ _)

theorem old_zero {v : Wave L M} {X : Labels L M} {t : Mask M} (hg : 0 ≤ g)
    (h : ∀ Y s, s.card = t.card → 0 ≤ v Y s) (hz : v X t = 0) : old g v X t ≤ 0 := by
  rw [old,hz]
  apply sub_nonpos.mpr
  refine le_trans (b := (0:ℝ)) ?_ ?_
  · refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sum_nonpos fun i _ => sum_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (collision_nn X i j) (sub_nonpos.mpr ?_))
    unfold exchange; split
    · exact le_rfl
    · next he => exact h _ _ (both_card he)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (h _ _ rfl) (h _ _ rfl)

/-- The eigenvector need not have any permutation symmetry. Contact with the
positive physical product suffices in the specified color-number component. -/
theorem old_lower (hg : 0 ≤ g) {v : Wave L M} {e : ℝ} (he : old g v = e • v)
    {X : Labels L M} {t : Mask M} (hv : v X t ≠ 0) :
    E L t.card g + E L tᶜ.card g ≤ e := by
  let w := baseWave L M t.card tᶜ.card g
  let a := E L t.card g + E L tᶜ.card g
  have hw : old g w = a • w := tensor_eigen (ψ_eig _ _ _) (ψ_eig _ _ _)
  have hp (Y : Labels L M) (s : Mask M) (h : s.card = t.card) : 0 < w Y s :=
    base_pos g h (by rw [card_compl,card_compl,h]) Y
  let b : ℝ := if 0 < v X t then 1 else -1
  have hb : 0 < b * v X t := by unfold b; split <;> simp only [one_mul,neg_one_mul] <;> grind
  let S := univ.filter (fun y : Labels L M × Mask M => y.2.card = t.card)
  obtain ⟨⟨Y,s⟩,hs,hY⟩ := exists_max_image S (fun y => b*v y.1 y.2/w y.1 y.2)
    (show S.Nonempty from ⟨(X,t),by simp [S]⟩)
  have hst : s.card = t.card := (mem_filter.mp hs).2
  let c := b*v Y s/w Y s
  have hc : 0 < c := (div_pos hb (hp X t rfl)).trans_le (hY (X,t) (by simp [S]))
  let D := c • w + (-b) • v
  have hnn (Z : Labels L M) (r : Mask M) (hr : r.card = s.card) : 0 ≤ D Z r := by
    have hr' := hr.trans hst
    have hi : b*v Z r ≤ c*w Z r := (div_le_iff₀ (hp Z r hr')).mp
      (hY (Z,r) (by simp [S,hr']))
    change 0 ≤ c*w Z r + -b*v Z r
    linarith only [hi]
  have heq : c * w Y s = b * v Y s := div_mul_cancel₀ _ (hp Y s hst).ne'
  have hz : D Y s = 0 := by change c*w Y s + -b*v Y s = 0; linarith only [heq]
  have h := old_zero hg hnn hz
  rw [old_linear,hw,he] at h
  change c * (a * w Y s) + -b * (e * v Y s) ≤ 0 at h
  change a ≤ e
  apply (mul_le_mul_iff_left₀ (mul_pos hc (hp Y s hst))).mp
  linear_combination h - e * heq

end Mott.Rep
