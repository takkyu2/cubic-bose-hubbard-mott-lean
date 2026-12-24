module

public import Mott.Ground

/-! The open-line pole condition from a ground-to-ground matrix element. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mat_mono {A D : Matrix ι κ ℝ} {v : ι → ℝ} {w : κ → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hd : ∀ i k, A i k ≤ D i k) :
    v ⬝ᵥ A *ᵥ w ≤ v ⬝ᵥ D *ᵥ w :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hd i k) (hw k)) (hv i)

theorem mat_nn {A : Matrix ι κ ℝ} {v : ι → ℝ} {w : κ → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i k, 0 ≤ A i k) :
    0 ≤ v ⬝ᵥ A *ᵥ w :=
  sum_nonneg fun i _ => mul_nonneg (hv i)
    (sum_nonneg fun k _ => mul_nonneg (ha i k) (hw k))

end

def amp (g : ℝ) (A : Down L N) := ψ L N g ⬝ᵥ A *ᵥ ψ L (N+1) g

theorem amp_mono (g : ℝ) {A D : Down L N} (hd : ∀ i k, A i k ≤ D i k) :
    amp g A ≤ amp g D :=
  mat_mono (fun _ => (ψ_pos _ _).le) (fun _ => (ψ_pos _ _).le) hd

theorem amp_add (g : ℝ) (A D : Down L N) : amp g (A+D) = amp g A + amp g D := by
  rw [amp,add_mulVec,dotProduct_add]; rfl

theorem amp_jump (g : ℝ) (A : Down L N) : amp g (jump g A) = addCost L N g * amp g A := by
  rw [amp,jump,sub_mulVec,dotProduct_sub,← mulVec_mulVec,ψ_eig,
    mulVec_smul,dotProduct_smul,← mulVec_mulVec,dotProduct_mulVec _ (H L N g) _,
    ← mulVec_transpose,H_symm,ψ_eig,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    addCost,sub_mul,amp]

theorem amp_pos (N : ℕ) (g : ℝ) (x : Site L) : 0 < amp g (ann N x) := by
  apply sum_pos _ univ_nonempty
  intro i _
  apply mul_pos (ψ_pos _ _)
  apply sum_pos' (fun j _ => mul_nonneg (ann_nonneg x i j) (ψ_pos _ _).le)
  refine ⟨x ::ₛ i,mem_univ _,mul_pos ?_ (ψ_pos _ _)⟩
  simp only [ann,of_apply,ite_true]
  positivity

theorem amp_incident (N : ℕ) (g : ℝ) (x : Site L) {M : ℝ}
    (h : ∀ y : Site L, amp g (ann N y) ≤ M) :
    amp g (incident N x) ≤ 6 * M := by
  have he : amp g (incident N x) =
      ∑ j, (amp g (ann N (x + step L j)) + amp g (ann N (x - step L j))) := by
    simp only [amp,incident,sum_mulVec,dotProduct_sum,add_mulVec,dotProduct_add]
  rw [he]
  refine (sum_le_sum fun j _ => add_le_add (h _) (h _)).trans_eq ?_
  simp [Axis]
  ring

theorem amp_cost (N : ℕ) {g : ℝ} (hg : 0 ≤ g) (x : Site L) :
    addCost L N g * amp g (hole N x) ≤ amp g (incident N x) ∧
    (g - addCost L N g) * amp g (particle N x) ≤ 2 * amp g (incident N x) := by
  constructor
  · rw [← amp_jump]
    exact amp_mono g (line_hole g x)
  have h : amp g (g • particle N x - (2 : ℝ) • incident N x) ≤
      amp g (jump g (particle N x)) := by
    apply amp_mono
    intro i k
    rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
    exact line_particle hg _ _ _
  rw [amp_jump,amp,sub_mulVec,dotProduct_sub,smul_mulVec,smul_mulVec,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
  unfold amp at *
  linarith only [h]

theorem exclusion_algebra {g c a b : ℝ} (hg : 6 ≤ g) (h : 0 < a+b)
    (hp : (g-c)*a ≤ 12*(a+b)) (hh : c*b ≤ 6*(a+b)) :
    g^2 - 36*g + 36 ≤ (2*c - (g-6))^2 := by
  rcases le_total c 0 with hc|hc
  · nlinarith only [hc,mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr hg),sq_nonneg c,hg]
  rcases le_total g c with hx|hx
  · nlinarith only [hc,hg,mul_nonneg (sub_nonneg.mpr hx) hc]
  apply le_of_mul_le_mul_right _ h
  linarith only [mul_le_mul_of_nonneg_left hp hc,mul_le_mul_of_nonneg_left hh
    (sub_nonneg.mpr hx)]

/-- A forbidden interval for every adjacent pair of sectors, including the vacuum. -/
theorem forbidden (L N : ℕ) {g : ℝ} (hg : 6 ≤ g) :
    g^2 - 36*g + 36 ≤ (2 * addCost L N g - (g-6))^2 := by
  obtain ⟨x, -,hx⟩ := exists_max_image univ (fun y : Site L => amp g (ann N y)) univ_nonempty
  have hi := amp_incident N g x (fun y => hx y (mem_univ _))
  have ht := amp_pos N g x
  have he : amp g (ann N x) = amp g (particle N x) + amp g (hole N x) := by
    rw [← amp_add, split_ann]
  rw [he] at hi ht
  have hb := amp_cost N (show 0 ≤ g by linarith) x
  exact exclusion_algebra hg ht (by linarith only [hi,hb.2]) (hb.1.trans hi)

end Mott
