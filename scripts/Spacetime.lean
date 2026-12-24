module

import Solution

/-!
# Particle and hole Green's functions across the chemical-potential interval

Post-build corollary establishing simultaneous spatial and imaginary-time
exponential decay. The spatial resolvent bound applies at both edges of the
certified interval; bounding the short-time drop via the first spectral moment
and shifting the chemical potential inward yields uniform exponential decay in
both distance and imaginary time. Energies are in units of `t` and imaginary
times are in units of `1 / t`.
-/

open Matrix Finset Filter Topology MeasureTheory
open Mott Mott.Refined

namespace Spacetime

variable {L N : ℕ} {g a b s t w μ K : ℝ}

private theorem drop_term {d : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ s+w) (x y : ℝ) :
    Real.exp (-d*s) * (x*y) - Real.exp (-d*t) * (x*y) ≤ w * (d*x^2+d*y^2)/2 := by
  have hw : 0 ≤ w := by linarith
  have lo : 0 ≤ Real.exp (-d*s) - Real.exp (-d*t) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst (by linarith)))
  have hi : Real.exp (-d*s) - Real.exp (-d*t) ≤ d*w := by
    calc
      _ = Real.exp (-d*s) * (1 - Real.exp (-d*(t-s))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        ring_nf
      _ ≤ 1 - Real.exp (-d*(t-s)) := by
        apply mul_le_of_le_one_left
        · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sub_nonneg.mpr hst)))
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hs)
      _ ≤ d*w := by
        linarith only [Real.add_one_le_exp (-d*(t-s)), mul_le_mul_of_nonneg_left ht hd]
  rw [← sub_mul]
  calc
    _ ≤ _ * ((x^2+y^2)/2) := mul_le_mul_of_nonneg_left
      (by nlinarith only [sq_nonneg (x-y)]) lo
    _ ≤ d*w * ((x^2+y^2)/2) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = _ := by ring

private theorem drop_flow (ha : a ≤ E L N g) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ s+w) (x y : Fock L N → ℝ) :
    x ⬝ᵥ evolve L N g a s *ᵥ y - x ⬝ᵥ evolve L N g a t *ᵥ y ≤
      w * (moment g a x + moment g a y)/2 := by
  rw [flow_eq,flow_eq,← sum_sub_distrib,moment_diag,moment_diag,← sum_add_distrib,
    Finset.mul_sum,Finset.sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [← neg_sub (energies L N g i) a]
  exact drop_term (sub_nonneg.mpr (ha.trans (E_le _ _ _ i))) hs hst ht _ _

private theorem area {f : ℝ → ℝ} (hi : Response.TimeIntegral f a)
    (hn : ∀ t, 0 ≤ t → 0 ≤ f t) (hs : 0 ≤ s) (hw : 0 < w)
    (lower : ∀ t, s ≤ t → t ≤ s+w → f s - 2*g*w ≤ f t)
    (upper : a ≤ K*w^2) : f s ≤ (K+2*g)*w := by
  have sub : Set.Ioc s (s+w) ⊆ Set.Ioi 0 := fun _ h => hs.trans_lt h.1
  have hn' : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hn t (le_of_lt ht)
  have h : (∫ _ in Set.Ioc s (s+w), f s - 2*g*w) ≤ K*w^2 := by
    refine (setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (hi.integrable.mono_set sub) measurableSet_Ioc
      (fun t ht => lower _ ht.1.le ht.2)).trans ?_
    refine (setIntegral_mono_set hi.integrable hn' (ae_of_all _ fun _ ht => sub ht)).trans ?_
    exact hi.value.le.trans upper
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (by linarith),smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hw
  linarith only [h]

private theorem local_bound (ha : a < E L N g) {x y : Fock L N → ℝ}
    (hx : moment g a x ≤ 2*g) (hy : moment g a y ≤ 2*g)
    (hn : ∀ t, 0 ≤ t → 0 ≤ x ⬝ᵥ evolve L N g a t *ᵥ y)
    (hr : ∀ t, 0 < t → x ⬝ᵥ resolvent L N g a t *ᵥ y ≤ K*w^2)
    (hs : 0 ≤ s) (hw : 0 < w) :
    x ⬝ᵥ evolve L N g a s *ᵥ y ≤ (K+2*g)*w := by
  have hi := Response.integrate_flow ha.le x y
    (fun i he => False.elim ((E_le _ _ _ i).not_gt (he.trans_lt ha)))
  refine area hi hn hs hw ?_ ?_
  · intro t hst ht
    have hh := drop_flow ha.le hs hst ht x y
    linarith only [hh,mul_le_mul_of_nonneg_left (add_le_add hx hy) hw.le]
  have hc : ContinuousAt (fun t => x ⬝ᵥ resolvent L N g a t *ᵥ y) 0 := by
    simp only [resolvent_diag]
    unfold ContinuousAt
    apply tendsto_finsetSum
    intro i _
    have hd : energies L N g i - a + 0 ≠ 0 := by
      rw [add_zero]
      exact (sub_pos.mpr (ha.trans_le (E_le _ _ _ _))).ne'
    exact ((continuousAt_const.add continuousAt_id).inv₀ hd).mul continuousAt_const
  apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hr t ht

private theorem large (hg : 36 ≤ g) (hm : μ ∈ Set.Icc (left g) (right g)) :
    Mott.ratio g μ ≤ 297/301 := by
  have ha : 14 ≤ left g ∧ 43/2 ≤ g-right g := by
    norm_num [left,right,xlo,xhi,excess,total,mix,blend,u,slack,p,ℓ,G,G₁,
      X,Y,ap,ah,θ,gm,cP,cA]
    constructor <;> linarith only [hg]
  have h₁ : 12/(g-μ) ≤ 12/(43/2) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (ha.2.trans (sub_le_sub_left hm.2 g))
  have h₂ : 6/μ ≤ 6/14 := div_le_div_of_nonneg_left
    (by norm_num) (by norm_num) (ha.1.trans hm.1)
  unfold Mott.ratio
  linarith only [h₁,h₂]

private theorem cost_remove (h : Interior L N g μ b) (x : Site L) :
    moment g (E L (N+1) g - μ) (remove N g x) ≤ 2*g := by
  have hsum := moment_sum N g μ x
  have hd : rho L (N+1) = 1 := by rw [h.filling,rho_one]
  rw [hd] at hsum
  have he := h.right
  rw [addCost] at he
  have hp : E L (N+1) g+μ ≤ E L (N+1+1) g := by linarith only [he,h.nonneg]
  have hn : 0 ≤ moment g (E L (N+1) g+μ) (create (N+1) g x) :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hp (norm_sq_nonneg _)).trans (rayleigh _ _))
  linarith only [hsum,hn,h.pos]

private theorem across (h : StripBound K) (hf : N+1 = sites L) (hg : gm ≤ g)
    (hm : μ ∈ Set.Icc (left g) (right g)) :
    Interior L N g μ 0 ∧ E L (N+1) g + μ < E L (N+1+1) g ∧
      E L (N+1) g - μ < E L N g := by
  have hh := h.positive L hg
  have hN : N = sites L-1 := by omega
  rw [corridor,lt_min_iff,← hN,← hf] at hh
  obtain ⟨ha,_,_,hb⟩ := R8_interior hg
  refine ⟨⟨hf,le_rfl,?_,?_,ha.trans_le hm.1,sub_pos.mpr (hm.2.trans_lt hb)⟩,?_,?_⟩
  · linarith only [hm.1,hh.1]
  · linarith only [hm.2,hh.2]
  · simp only [addCost] at hh
    linarith only [hm.2,hh.2]
  simp only [addCost] at hh
  linarith only [hm.1,hh.1]

private theorem bounded (h : StripBound K) (hk : 0 < K) (hf : N+1 = sites L) (hg : gm ≤ g)
    (hm : μ ∈ Set.Icc (left g) (right g)) (x y : Site L) :
    BoundedAt N g μ x y ((K+72) * max (Real.sqrt Walk.Advance.ratio) (297/301) ^ distance x y) := by
  obtain ⟨hi,hp,hn⟩ := across h hf hg hm
  let d := distance x y
  let r := Real.sqrt Walk.Advance.ratio
  have hr : 0 < r := Real.sqrt_pos.mpr Walk.Advance.ratio_pos
  have hcl : 0 < K+72 := by linarith
  rcases le_total g 36 with he|he
  · have hw : 0 < r^d := pow_pos hr _
    have hw' : (r^d)^2 = Walk.Advance.ratio^d := by
      unfold r
      rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt Walk.Advance.ratio_pos.le]
    have hu : (K+2*g)*r^d ≤ (K+72) * max r (297/301)^d :=
      mul_le_mul (by linarith only [he]) (pow_le_pow_left₀ hr.le (le_max_left _ _) d)
        hw.le hcl.le
    intro s hs
    constructor
    · refine le_trans (local_bound hp (hi.moment_le x) (hi.moment_le y)
        (fun t ht => (plus_pos _ _ _ _ ht).nn (ann_nonneg _)) ?_ hs hw) hu
      intro t ht
      rw [hw']
      exact (h hf g μ hg (h.positive L hg).le hm x y t ht).1
    refine le_trans (local_bound hn (cost_remove hi x) (cost_remove hi y)
      (fun t ht => (minus_pos _ _ _ _ ht).nn (ann_nonneg _)) ?_ hs hw) hu
    intro t ht
    rw [hw']
    have hh := (h hf g μ hg (h.positive L hg).le hm y x t ht).2
    rw [distance_swap y x] at hh
    exact hh
  have h0 : 0 ≤ Mott.ratio g μ := by
    have := hi.pos
    have := hi.sub
    unfold Mott.ratio
    positivity
  have hu : Mott.ratio g μ ^ d * 2 ≤ (K+72) * max r (297/301)^d := by
    rw [mul_comm _ (2:ℝ)]
    exact mul_le_mul (by linarith only [hk])
      (pow_le_pow_left₀ h0 ((large he hm).trans (le_max_right _ _)) _) (pow_nonneg h0 _) hcl.le
  intro s hs
  obtain ⟨ha,hb⟩ := hi.decay y d x le_rfl s hs
  exact ⟨ha.trans hu,hb.trans hu⟩

private theorem shift (N : ℕ) (g a b s : ℝ) (x y : Fock L N → ℝ) :
    x ⬝ᵥ evolve L N g a s *ᵥ y =
    (x ⬝ᵥ evolve L N g b s *ᵥ y) * Real.exp ((a-b)*s) := by
  simp only [evolve, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [mul_right_comm, ← Real.exp_add,show b*s+(a-b)*s = a*s by ring]

private def Both (N : ℕ) (g μ : ℝ) (x y : Site L) (s A : ℝ) : Prop :=
  plus (N+1) g μ y s (ann (N+1) x) ∈ Set.Icc 0 A ∧
    minus N g μ y s (ann N x) ∈ Set.Icc 0 A

private theorem inward {A : ℝ} (x y : Site L) (hs : 0 ≤ s)
    (h₁ : BoundedAt N g (right g) x y A) (h₂ : BoundedAt N g (left g) x y A)
    (hl : left g + b ≤ μ) (hr : μ ≤ right g - b) :
    Both N g μ x y s (A * Real.exp (-b*s)) := by
  have hp := (plus_pos (N+1) g (right g) y hs).nn (ann_nonneg x)
  have hn := (minus_pos N g (left g) y hs).nn (ann_nonneg x)
  refine ⟨⟨(plus_pos _ _ _ _ hs).nn (ann_nonneg _), ?_⟩,
    ⟨(minus_pos _ _ _ _ hs).nn (ann_nonneg _), ?_⟩⟩
  · change create (N+1) g x ⬝ᵥ evolve L (N+1+1) g (E L (N+1) g + μ) s *ᵥ create (N+1) g y ≤ _
    rw [shift _ _ _ (E L (N+1) g + right g)]
    exact mul_le_mul (h₁ s hs).1
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hr]) hs))
      (Real.exp_pos _).le (hp.trans (h₁ s hs).1)
  change remove N g x ⬝ᵥ evolve L N g (E L (N+1) g - μ) s *ᵥ remove N g y ≤ _
  rw [shift _ _ _ (E L (N+1) g - left g)]
  exact mul_le_mul (h₂ s hs).2
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hl]) hs))
    (Real.exp_pos _).le (hn.trans (h₂ s hs).2)

/-- The time exponent is half the certified width at the midpoint. On the
closed subinterval of the requested width one smaller exponent works even
at both endpoints. C and r are common to the entire coupling half-line. -/
private theorem refined :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ g : ℝ, 1547/50 ≤ g →
      let d : ℝ := 0.0000022858140544
      let a := left g + d
      let b := right g - d
      b-a = 123181/10^6 ∧ ∀ L, ∀ x y : Site L, ∀ s : ℝ, 0 ≤ s →
        Both (sites L-1) g ((a+b)/2) x y s
          (C * r^distance x y * Real.exp (-0.0615927858140544*s)) ∧
        ∀ m ∈ Set.Icc a b, Both (sites L-1) g m x y s
          (C * r^distance x y * Real.exp (-d*s)) := by
  obtain ⟨K,hk,h⟩ := Gas.of_windows checked_windows
  have hp := Real.sqrt_pos.mpr Walk.Advance.ratio_pos
  have ht : Real.sqrt Walk.Advance.ratio < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by simpa using Walk.Advance.ratio_lt)
  refine ⟨K+72,max (Real.sqrt Walk.Advance.ratio) (297/301),by positivity,
    lt_max_of_lt_left hp,max_lt ht (by norm_num),?_⟩
  intro g hg d a b
  have hh : right g - left g = 0.1231855716281088 := by
    rw [right,left,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
    norm_num [total,xhi,xlo,mix,blend,ℓ,G,G₁,θ,Y,ah,cA,gm]
  refine ⟨by dsimp only [a,b,d]; linarith only [hh],?_⟩
  intro L x y s hs
  have hf := Nat.sub_add_cancel (sites_pos L)
  have hle : left g ≤ right g := by linarith only [hh]
  have hui := bounded h hk hf hg (μ := right g) ⟨hle,le_rfl⟩ x y
  have hli := bounded h hk hf hg (μ := left g) ⟨le_rfl,hle⟩ x y
  refine ⟨inward x y hs hui hli ?_ ?_,fun m hm => inward x y hs hui hli hm.1 hm.2⟩ <;>
    dsimp only [a,b,d] <;> linarith only [hh]

private theorem combine {r x : ℝ} {n : ℕ} (hr : 0 ≤ r) (hx : 0 ≤ x)
    (hu : x ≤ r^n * 2) (ht : x ≤ 2 * Real.exp (-b*s)) :
    x ≤ 2 * Real.sqrt r ^ n * Real.exp (-(b/2)*s) := by
  have he : (Real.exp (-(b/2)*s))^2 = Real.exp (-b*s) := by
    rw [sq,← Real.exp_add]
    ring_nf
  have hp : (Real.sqrt r ^ n)^2 = r^n := by
    rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt hr]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,he,mul_pow,hp,sq x]
  exact (mul_le_mul hu ht hx (hx.trans hu)).trans_eq (by ring)

/-- Enumeration-free spacetime decay from the elementary line comparison. -/
private theorem ordinary {g : ℝ} (hg : 6*(3+2*Real.sqrt 2) < g) :
    let r := Real.sqrt (Mott.ratio g (centre g))
    0 < r ∧ r < 1 ∧ 0 < width g/4 ∧ ∀ L, ∀ x y : Site L, ∀ s : ℝ, 0 ≤ s →
      Both (sites L-1) g (centre g) x y s
        (2*r^distance x y * Real.exp (-(width g/4)*s)) := by
  have hi : threshold < g := hg
  have hr := ratio_pos hi
  have hw := width_pos hi
  refine ⟨Real.sqrt_pos.mpr hr,(Real.sqrt_lt' one_pos).mpr (by simpa using ratio_lt hi),
    by positivity,?_⟩
  intro L x y s hs
  have h := interior_L12 (Nat.sub_add_cancel (sites_pos L)) hi
  have hn := (minus_pos (sites L-1) g (centre g) y hs).nn (ann_nonneg x)
  have hp := (plus_pos (sites L-1+1) g (centre g) y hs).nn (ann_nonneg x)
  obtain ⟨h₁,h₂⟩ := h.decay y (distance x y) x le_rfl s hs
  obtain ⟨h₃,h₄⟩ := h.time x y hs
  rw [show width g/4 = width g/2/2 by ring]
  exact ⟨⟨hp,combine hr.le hp h₁ h₃⟩,
    ⟨hn,combine hr.le hn h₂ (h₄.trans (by linarith only [Real.exp_pos (-(width g/2)*s)]))⟩⟩

#print axioms ordinary
#print axioms refined

end Spacetime
