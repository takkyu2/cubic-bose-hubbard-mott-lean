module

public import Mott.Greens
public import Mott.Transport

/-! The two orientations of the open line produce the factor 6(2/(g−μ)+1/μ). -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

theorem PosLine.lines {f : Down L N →ₗ[ℝ] ℝ} (hf : PosLine f) {g : ℝ} (hg : 0 ≤ g)
    (x : Site L) :
    g*f (particle N x) - 2*f (incident N x) ≤ f (jump g (particle N x)) ∧
    f (jump g (hole N x)) ≤ f (incident N x) := by
  refine ⟨?_,hf _ _ (line_hole _ _)⟩
  have h : f (g • particle N x - (2 : ℝ) • incident N x) ≤ f (jump g (particle N x)) := by
    apply hf
    intro i k
    rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
    exact line_particle hg _ _ _
  simpa only [map_sub,map_smul,smul_eq_mul] using h

theorem PosLine.parts {f : Down L N →ₗ[ℝ] ℝ} (hf : PosLine f) (x : Site L) :
    f (particle N x) ≤ f (ann N x) ∧ f (hole N x) ≤ f (ann N x) := by
  have h : f (particle N x) + f (hole N x) = f (ann N x) := by
    rw [← map_add, split_ann]
  rw [← h]
  exact ⟨le_add_of_nonneg_right (hf.nn (hole_nonneg x)),le_add_of_nonneg_left
    (hf.nn (particle_nonneg x))⟩

theorem incident_le (f : Down L N →ₗ[ℝ] ℝ) (x : Site L) {K : ℝ}
    (h : ∀ j, f (ann N (x+step L j)) ≤ K ∧ f (ann N (x-step L j)) ≤ K) :
    f (incident N x) ≤ 6*K := by
  rw [incident,map_sum]
  simp only [map_add]
  refine (sum_le_sum fun j _ => add_le_add (h j).1 (h j).2).trans_eq ?_
  simp [Axis]
  ring

def ratio (g μ : ℝ) := 12/(g-μ) + 6/μ

theorem ratio_lt {g : ℝ} (hg : threshold < g) : ratio g (centre g) < 1 := by
  have hp : 0 < centre g := by unfold centre; linarith only [threshold_gt,hg]
  have hn : 0 < g - centre g := by unfold centre; linarith only [threshold_gt,hg]
  unfold ratio
  rw [div_add_div _ _ hn.ne' hp.ne', div_lt_iff₀ (mul_pos hn hp)]
  unfold centre
  linarith only [discriminant_pos hg]

theorem ratio_pos {g : ℝ} (hg : threshold < g) : 0 < ratio g (centre g) := by
  have hp : 0 < centre g := by unfold centre; linarith only [threshold_gt,hg]
  have hn : 0 < g - centre g := by unfold centre; linarith only [threshold_gt,hg]
  exact add_pos (div_pos (by norm_num) hn) (div_pos (by norm_num) hp)

/-- Spatial contraction, with a separate boundary condition for each time orientation.
The bound on the same site is only needed on the two backward characteristics. -/
theorem contract {g μ K M : ℝ} {x y : Site L} (hxy : x ≠ y)
    (hp : 0 < μ) (hn : 0 < g - μ)
    (hu : ∀ t, 0 ≤ t → plus (N+1) g μ y t (ann (N+1) x) ≤ M)
    (hl : ∀ t, 0 ≤ t → minus N g μ y t (ann N x) ≤ M)
    (hpu : ∀ t, 0 ≤ t → plus (N+1) g μ y t (incident (N+1) x) ≤ 6*K)
    (hpl : ∀ t, 0 ≤ t → minus N g μ y t (incident N x) ≤ 6*K)
    (t : ℝ) (ht : 0 ≤ t) :
    plus (N+1) g μ y t (ann (N+1) x) ≤ ratio g μ * K ∧
    minus N g μ y t (ann N x) ≤ ratio g μ * K := by
  have hg : 0 ≤ g := by linarith
  have pu := fun s (hs : 0 ≤ s) => (plus_pos (N+1) g μ y hs).lines hg x
  have pl := fun s (hs : 0 ≤ s) => (minus_pos N g μ y hs).lines hg x
  have hu1 : ∀ s, 0 ≤ s → plus (N+1) g μ y s (hole (N+1) x) ≤ 6/μ * K := by
    apply flow_backward hp (fun s => plus_deriv _ _ _ s _) _
      (fun s hs => ((plus_pos _ _ _ _ hs).parts x).2.trans (hu s hs))
    intro s hs
    rw [mul_sub,← mul_assoc μ,mul_div_cancel₀ _ hp.ne']
    linarith only [(pu s hs).2,hpu s hs]
  have hl1 : ∀ s, 0 ≤ s → minus N g μ y s (particle N x) ≤ 12/(g-μ)*K := by
    apply flow_backward hn (fun s => minus_deriv _ _ _ s _) _
      (fun s hs => ((minus_pos _ _ _ _ hs).parts x).1.trans (hl s hs))
    intro s hs
    rw [mul_sub,← mul_assoc (g-μ),mul_div_cancel₀ _ hn.ne']
    linarith only [(pl s hs).1,hpl s hs]
  have hu2 : ∀ s, 0 ≤ s → plus (N+1) g μ y s (particle (N+1) x) ≤ 12/(g-μ)*K := by
    apply flow_forward (a := g-μ) (fun s => plus_deriv _ _ _ s _)
    · intro s hs
      rw [mul_sub,← mul_assoc (g-μ),mul_div_cancel₀ _ hn.ne']
      linarith only [(pu s hs).1,hpu s hs]
    rw [join_particle _ _ hxy]
    exact hl1 _ le_rfl
  have hl2 : ∀ s, 0 ≤ s → minus N g μ y s (hole N x) ≤ 6/μ * K := by
    apply flow_forward (a := μ) (fun s => minus_deriv _ _ _ s _)
    · intro s hs
      rw [mul_sub,← mul_assoc μ,mul_div_cancel₀ _ hp.ne']
      linarith only [(pl s hs).2,hpl s hs]
    rw [← join_hole _ _ hxy]
    exact hu1 _ le_rfl
  rw [ratio,add_mul,← split_ann (N+1) x,← split_ann N x,map_add,map_add]
  exact ⟨add_le_add (hu2 t ht) (hu1 t ht), add_le_add (hl1 t ht) (hl2 t ht)⟩

end Mott
