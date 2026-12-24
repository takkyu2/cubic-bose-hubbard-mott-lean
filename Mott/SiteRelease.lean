module

public import Mott.Isolated

/-! Complete the square before release and compare the actual minima, including the isolated case. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def locked (T : Rates L) (x : Site L) (P : Finset (Site L)) (t R ζ : ℝ) :=
  gas T + R • num x - ζ • (c x * gather P t b + gather P t c * b x)

def freed (T : Rates L) (x : Site L) (S : Finset (Site L)) (t μ ξ : ℝ) :=
  release x (rest T x) (gather S t b) (gather S t c) μ ξ

variable {x : Site L} {T : Rates L} {S P : Finset (Site L)}
  {t R ζ ξ f g e δ ℓ lam μ : ℝ} {v : Vec L}

theorem square (u w : Vec L) (hr : 0 < R) (he : ζ^2 = R*lam) :
    0 ≤ R*ip u u - ζ*(2*ip u w) + lam*ip w w := by
  have hh := pos (R • u - ζ • w)
  simp only [map_sub,map_smul,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,ip_comm w u] at hh
  apply nonneg_of_mul_nonneg_right _ hr
  linarith only [hh,congrArg (fun a => a*ip w w) he]

theorem complete_square (h : Lower (gas (bump T P t lam)) f) (hr : 0 < R)
    (he : ζ^2 = R*lam) (x : Site L) : Lower (locked T x P t R ζ) f := by
  intro v
  have hh := h v
  rw [bump_gas,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,
    smul_eq_mul,mode_pair,pair] at hh
  rw [locked,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,pair_line (gather_dual _ _ bc),
    ← corr_at,corr]
  linarith only [hh,square (b x v) (gather P t b v) hr he]

theorem Setup.bound_release (h : Setup T S P v t f μ lam)
    (hi : Isolated T x) (hx : x ∉ S) (hv : EmptyAt x v)
    (hp : lam = ℓ*ξ^2) (he : e = ξ^2*δ)
    (hpay : ∃ η q, ℓ * pair v t P P + δ ≤ trialProfit T S v t f μ η q e)
    (hg : Lower (freed T x S t μ ξ) g) : g ≤ f-e := by
  obtain ⟨η,q,hh⟩ := hpay
  let a := sumUp S t η v + q • gather S t s v
  let d := sumDown S t η v
  have ha : EmptyAt x a :=
    ((Remote.up_sum hx _ _).empty hv).add (((Remote.mark_sum hx _).empty hv).smul _)
  have hd : EmptyAt x d := (Remote.down_sum hx _ _).empty hv
  have hc : ip v (rest T x v) = f + ℓ*ξ^2*pair v t P P := by
    rw [← hi.on_empty h.sym hv,h.eigen,map_add,map_smul,map_smul,smul_eq_mul,
      smul_eq_mul,h.state.unit,mul_one,mode_pair,hp]
  apply B5 (fun i z => slot_rest T x i z) (Remote.b_sum hx t) (gather_dual _ _ bc)
    ha hv hd h.state.unit he hc _ hg
  rw [profit,cost,← hi.on_empty h.sym ha,← hi.on_empty h.sym hd]
  exact hh

/-- A one-site estimate with no lower bound assumed for the auxiliary Hamiltonian.
The all-sector ground state required in the calculation is constructed here. -/
theorem release_step (hi : Isolated T x) (hx : x ∉ S) (hsub : P ⊆ S)
    (hs : ∀ i j, T i j = T j i) (ht : ∀ i j, i ≠ j → 0 ≤ T i j)
    (hn : ∀ i ∈ S, T i i = μ) (hreg : Regular (bump T P t lam))
    (hf : ∀ i ∈ S, ∑ j ∈ away i, T i j * atten (bump T P t lam) j ≤ 81/500)
    (hk : S.card ≤ 6) (hw : 0 ≤ t) (hw' : t^2*S.card = 1)
    (hp : lam = ℓ*ξ^2) (he : e = ξ^2*δ) (hr : 0 < R) (hz : ζ^2 = R*lam)
    (hc : Admission (t^2*P.card) ℓ lam e δ) (hg : Lower (freed T x S t μ ξ) g) :
    Lower (locked T x P t R ζ) (g+e) := by
  obtain ⟨f,v,hv⟩ := grand hreg.nn hreg.sym
  have hem := (hi.bump_eq (fun h => hx (hsub h)) t lam).empty hreg hv
  have hl : 0 ≤ lam := hp.symm ▸ mul_nonneg hc.fee (sq_nonneg _)
  have h : Setup T S P v t f μ lam := by
    refine ⟨hs,ht,hn,hsub,hw,hw',hl,?_,cap hv hreg⟩
    rw [← bump_gas]; exact hv
  have hb (i) (hI : i ∈ S) : fieldSize T v i ≤ 81/500*Real.sqrt (4/3) :=
    (field_weighted ht (weighted_cap hv hreg) i).trans
      (mul_le_mul_of_nonneg_right (hf _ hI) (Real.sqrt_nonneg _))
  have hmin := h.bound_release hi hx hem hp he (choose_trial h hk hc hb) hg
  have hsquare := complete_square hv.floor hr hz x
  exact fun u => (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mp hmin) (pos u)).trans (hsquare u)

theorem isolated_release (hi : Isolated T x) (hs : ∀ i j, T i j = T j i)
    (ht : Regular T) (hr : 0 < R) (he : e ≤ 0) (hg : Lower (freed T x ∅ t μ 0) g) :
    Lower (locked T x ∅ t R 0) (g+e) := by
  obtain ⟨f,v,hv⟩ := grand ht.nn ht.sym
  have hem := hi.empty ht hv
  have h0 : EmptyAt x (0 : Vec L) := map_zero _
  have hc : ip v (rest T x v) = f + 0*(0:ℝ)^2*0 := by
    rw [← hi.on_empty hs hem,hv.eigen,map_smul,hv.unit]; simp
  have hmin : g ≤ f-0 := B5 (fun i z => slot_rest T x i z)
    (Remote.b_sum (by simp : x ∉ (∅ : Finset (Site L))) t) (gather_dual _ _ bc)
      h0 hem h0 hv.unit (by norm_num : (0:ℝ) = 0^2*0) hc (by simp [profit,cost]) hg
  have hl : Lower (gas (bump T ∅ t 0)) f := by
    rw [bump_gas,zero_smul]
    have he' : gas T - 0 = gas T := by abel
    rw [he']; exact hv.floor
  intro u
  exact (mul_le_mul_of_nonneg_right (by linarith : g+e ≤ f) (pos u)).trans
    (complete_square hl hr (by ring : (0:ℝ)^2 = R*0) x u)

end Mott.Gas
