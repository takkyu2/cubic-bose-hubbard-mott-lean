module

public import Mott.TimeIntegral

/-! Integration of the two-copy connected four-point inequality (`P5`) across separated cuts, via a pointwise bound or a charged resolvent. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Response

variable {L N : ℕ}

/-- Only the two creation sites need be separated for this estimate. -/
def Separated (L N : ℕ) (g C : ℝ) : Prop :=
  ∀ x y u v : Site L, L/2 ≤ distance x u →
    |(hop N x y *ᵥ ψ L N g) ⬝ᵥ red L N g *ᵥ hop N u v *ᵥ ψ L N g| ≤ C

theorem Separated.estimate {g μ b C : ℝ} (h : Interior L N g μ b) (hg : 0 < g)
    (hplus : ∀ x u : Site L, L/2 ≤ distance x u →
      ∃ f : ℝ → ℝ, ∃ a, TimeIntegral f a ∧ a ≤ C ∧
        ∀ s, 0 ≤ s → plus (N+1) g μ u s (ann (N+1) x) * Real.exp (-b*s) ≤ f s) :
    Separated L (N+1) g C := by
  intro x y u v hu
  obtain ⟨f,a,hf,ha,he⟩ := hplus x u hu
  refine ((integrate_connected g _ _).bound hf ?_).trans ha
  intro s hs
  exact (Rep.P5 _ hg μ hs _ _ _ _).trans ((mul_le_mul_of_nonneg_left
    (h.time y v hs).2 ((plus_pos _ _ _ _ hs).nn (ann_nonneg _))).trans (he s hs))

theorem separated_L12 {g : ℝ} (L : ℕ) (hg : threshold < g) :
    Separated L (sites L) g (ratio g (centre g) ^ (L/2) * 2 / (width g / 2)) := by
  have hN := Nat.sub_add_cancel (sites_pos L)
  have h := interior_L12 hN hg
  rw [← hN]
  apply Separated.estimate h (by linarith only [threshold_gt,hg])
  intro x u hu
  refine ⟨_,_,integrate_decay (show 0 < width g / 2 by have := width_pos hg; positivity)
    (ratio g (centre g) ^ (L/2) * 2),le_rfl,?_⟩
  intro s hs
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (h.decay u _ x hu s hs).1 (Real.exp_pos _).le

def integratedPlus (N : ℕ) (g μ : ℝ) (x u : Site L) : ℝ :=
  ((ann N x)ᵀ *ᵥ ψ L N g) ⬝ᵥ resolvent L (N+1) g (E L N g + μ) 0 *ᵥ
    (ann N u)ᵀ *ᵥ ψ L N g

theorem separated_of_integrated {g μ b C : ℝ} (h : Interior L N g μ b)
    (hg : 0 < g) (hb : 0 < b)
    (hi : ∀ x u : Site L, L/2 ≤ distance x u → integratedPlus (N+1) g μ x u ≤ C) :
    Separated L (N+1) g C := by
  apply Separated.estimate h hg
  intro x u hu
  have ha : E L (N+1) g + μ < E L (N+1+1) g := by
    have hh := h.right
    unfold addCost at hh
    linarith
  refine ⟨fun s => plus (N+1) g μ u s (ann (N+1) x),_,?_,hi x u hu,?_⟩
  · exact integrate_flow ha.le _ _ (fun i he => False.elim
      ((E_le _ _ _ i).not_gt (he.trans_lt ha)))
  intro s hs
  exact mul_le_of_le_one_right ((plus_pos _ _ _ _ hs).nn (ann_nonneg _))
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs))

theorem Separated.flux_bound {g C : ℝ} (h : Separated L N g C) (j : Axis)
    {x y : Site L} (hx : x j = 0) (hy : y j = middle L) :
    |(flux N j x *ᵥ ψ L N g) ⬝ᵥ red L N g *ᵥ flux N j y *ᵥ ψ L N g| ≤ 4*C := by
  obtain ⟨h00,h10,h01,h11⟩ := spaced j hx hy
  simp only [flux,bond,hop_transpose,sub_mulVec,mulVec_sub,sub_dotProduct,dotProduct_sub]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
  rw [show 4*C = C+C+(C+C) by ring]
  exact add_le_add (add_le_add (h _ _ _ _ h11) (h _ _ _ _ h01))
    (add_le_add (h _ _ _ _ h10) (h _ _ _ _ h00))

theorem Separated.total {g C : ℝ} (h : Separated L N g C) (j : Axis) :
    |(current N j (slice j 0) *ᵥ ψ L N g) ⬝ᵥ
      red L N g *ᵥ current N j (slice j (middle L)) *ᵥ ψ L N g| ≤
      (∑ x : Site L, slice j 0 x) * ((∑ y, slice j (middle L) y) * (4*C)) := by
  simp only [current,sum_mulVec,mulVec_sum,smul_mulVec,mulVec_smul,sum_dotProduct]
  simp only [dotProduct_sum,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [sum_mul,sum_mul]
  simp only [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_))
  by_cases hx : x j = 0
  · by_cases hy : y j = middle L
    · simpa only [slice,hx,hy,ite_true,one_mul] using h.flux_bound j hx hy
    simp [slice,hy]
  simp [slice,hx]

theorem Separated.drude_bound {g C : ℝ} (h : Separated L N g C) (j : Axis) :
    |drude L N g 0 j| ≤ 8 * volume L * C := by
  have hv := volume_pos L
  rw [two_cuts _ _ _ (middle_ne L),abs_mul,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos hv,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (h.total j) (by positivity)).trans_eq ?_
  have ha := slice_total (L := L) j 0
  have hb := slice_total j (middle L)
  conv_lhs =>
    rw [show (2:ℝ)*(L+2)^2 / volume L * ((∑ x : Site L, slice j 0 x) *
          ((∑ y, slice j (middle L) y) * (4*C))) =
        8 * ((L+2:ℝ) * ∑ x : Site L, slice j 0 x) *
          ((L+2:ℝ) * ∑ y, slice j (middle L) y) * C / volume L by ring,ha,hb]
  field_simp

theorem volume_decay {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    Tendsto (fun L : ℕ => volume L * r^(L/2)) atTop (𝓝 0) := by
  have hv : Tendsto (fun L : ℕ => L/2) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨2*b,fun n hn => by omega⟩
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 3 hr hu).comp hv
  have h' : Tendsto (fun L : ℕ => 125 * (((L/2:ℕ):ℝ)^3 * r^(L/2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using h.const_mul (125:ℝ)
  apply squeeze_zero' _ _ h'
  · exact Eventually.of_forall fun L => mul_nonneg (volume_pos L).le (pow_nonneg hr _)
  filter_upwards [eventually_ge_atTop 2] with L hL
  rw [volume_eq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  have hle : (L:ℝ) + 2 ≤ 5 * ((L/2:ℕ):ℝ) := by exact_mod_cast (show L+2 ≤ 5*(L/2) by omega)
  exact (pow_le_pow_left₀ (by positivity) hle 3).trans_eq (by ring)

theorem drude_tendsto {g C r : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (h : ∀ L, Separated L (sites L) g (C*r^(L/2))) (j : ℕ → Axis) :
    Tendsto (fun L => drude L (sites L) g 0 (j L)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun L => (8*C) * (volume L * r^(L/2))) (fun L => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact ((h L).drude_bound (j L)).trans_eq (by ring)
  simpa only [mul_zero] using (volume_decay hr hu).const_mul (8*C)

theorem drude_L12 {g : ℝ} (hg : threshold < g) (j : ℕ → Axis) :
    Tendsto (fun L => drude L (sites L) g 0 (j L)) atTop (𝓝 0) := by
  apply drude_tendsto (C := 2 / (width g / 2)) (ratio_pos hg).le (ratio_lt hg) _ j
  intro L
  convert separated_L12 L hg using 1
  ring

theorem stiffness_L12 {t U : ℝ} (ht : 0 < t) (hg : threshold < U/t) (j : ℕ → Axis) :
    Tendsto (fun L => stiffness L (sites L) t U 0 (j L)) atTop (𝓝 0) := by
  have h := (drude_L12 hg j).mul_const t
  simpa only [ground_optical _ _ ht,div_mul_cancel₀ _ ht.ne',zero_mul] using h

end Mott.Response
