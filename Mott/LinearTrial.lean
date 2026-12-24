module

public import Mott.CrossTerms

/-! Linear choice of the two amplitudes and control of the unmodified neighbor subset. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

/-- The site being released is still vacant in the auxiliary ground state. T includes
the diagonal chemical potentials but excludes the rank-one term. -/
structure Setup (T : Rates L) (S P : Finset (Site L)) (v : Vec L) (t f μ lam : ℝ) : Prop where
  sym : ∀ x y, T x y = T y x
  nn : ∀ x y, x ≠ y → 0 ≤ T x y
  diag : ∀ i ∈ S, T i i = μ
  orig : P ⊆ S
  pos : 0 ≤ t
  norm : t^2*S.card = 1
  nonneg : 0 ≤ lam
  state : MinState (gas T - lam • modeNum P t) f v
  bound : ∀ i, corr v i i ≤ 4/3

def trialProfit (T : Rates L) (S : Finset (Site L)) (v : Vec L) (t f μ η q e : ℝ) :=
  profit (gas T) (gather S t b) v (sumUp S t η v + q • gather S t s v)
    (sumDown S t η v) f μ e

def linearValue (a lam e M : ℝ) :=
  2 + rising*M - e*(1+2*M) - lam*((1+4*M)*M+2*a*M)

variable {S P : Finset (Site L)} {T : Rates L} {t η q μ e f lam : ℝ} {v : Vec L}

theorem Setup.eigen (h : Setup T S P v t f μ lam) :
    gas T v = f • v + lam • modeNum P t v := by
  have he := h.state.eigen
  rw [LinearMap.sub_apply,LinearMap.smul_apply] at he
  exact sub_eq_iff_eq_add.mp he

theorem Setup.between (h : Setup T S P v t f μ lam) :
    pair v t P P ≤ pair v t S P ∧ pair v t S P ≤ pair v t S S := by
  refine ⟨pair_le h.state.nn t h.orig _,?_⟩
  rw [pair_swap v t S P]
  exact pair_le h.state.nn t h.orig _

theorem Setup.interval (h : Setup T S P v t f μ lam) :
    0 ≤ pair v t S S ∧ pair v t S S ≤ S.card*(4/3:ℝ) :=
  ⟨pair_nonneg h.state.nn _ _ _,pair_upper h.bound _ _ h.norm⟩

theorem Setup.expression (h : Setup T S P v t f μ lam) (η q e : ℝ) :
    trialProfit T S v t f μ η q e = total S t (gain T v η q e) -
      lam * ip v (sumQ S t η q (modeNum P t v)) :=
  gain_sum h.sym h.diag h.eigen _ _ _ _

theorem linear_params : Params 0 0 := by constructor <;> norm_num

theorem Setup.linearSum (h : Setup T S P v t f μ lam) (he : 0 ≤ e) :
    2 + rising * pair v t S S - e*(1+2*pair v t S S) + 2*cross v S t ≤
      total S t (gain T v 0 0 e) := by
  have hh := total_lower (S := S)
    (fun i _ => gain_linear h.state h.bound h.nn i e)
    (fun _ _ _ _ hxy => gain_off h.state h.bound h.nn linear_params he hxy) t
  refine le_trans (le_of_eq ?_) hh
  simp only [weighted_sub,weighted_add,weighted_scale,weighted_const,h.norm,
    mass_cross v S t,localMass,slope,F2,rising]
  ring

theorem Setup.linearRank (h : Setup T S P v t f μ lam) :
    ip v (sumQ S t 0 0 (modeNum P t v)) ≤
      (1+4*pair v t S S)*pair v t S S + 2*(t^2*P.card)*pair v t S S := by
  refine (rank_bound h.state h.orig h.pos h.norm linear_params).trans ?_
  have ha := h.between.1.trans h.between.2
  have hb := mul_le_mul_of_nonneg_left ha h.interval.1
  have hc := mul_le_mul_of_nonneg_left h.between.2 (show 0 ≤ t^2*(P.card:ℝ) by positivity)
  unfold F2
  linarith only [ha,hb,hc]

/-- Linear trial-amplitude choice before paying for the bonds to the initially ordinary subset `O`. -/
theorem B6 (h : Setup T S P v t f μ lam) (he : 0 ≤ e) :
    linearValue (t^2*P.card) lam e (pair v t S S) + 2*cross v S t ≤
      trialProfit T S v t f μ 0 0 e := by
  rw [h.expression,linearValue]
  linarith only [h.linearSum he,mul_le_mul_of_nonneg_left h.linearRank h.nonneg]

theorem Setup.old_bound (h : Setup T S P v t f μ lam) {ℓ : ℝ} (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 2) :
    ℓ*pair v t P P ≤ ℓ*(t^2*P.card)*(4/3)+2*cross v S t := by
  have hh := h.between.1.trans ((old_cross h.orig h.state.nn t).trans
    (add_le_add (mass_cap h.bound _ _) le_rfl))
  linarith only [mul_le_mul_of_nonneg_left hh hl,
    mul_le_mul_of_nonneg_right hl' (cross_nn h.state.nn S t)]

end Mott.Gas
