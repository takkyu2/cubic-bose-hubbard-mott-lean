module

public import Mott.Collective

/-! The two applications of the repulsive four-point bound needed in the release estimate. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

variable {A : Ops L} {u : Vec L} {f : ℝ} {S P : Finset (Site L)}

theorem B4_local (h : MinState A f u) (i j : Site L) :
    ip (b i u) (num i (b j u)) ≤ 2 * corr u i i * corr u i j := by
  have he := h.four i i i j
  rw [(bc i).flip,← mul_apply_eq_comp (b i) (c i),ccr,sameSite,ite_eq_left rfl,
    one_smul,cb,LinearMap.add_apply,one_apply_eq_self,map_add] at he
  unfold corr at *
  linarith only [he]

theorem B4_partial (h : MinState A f u) (hp : P ⊆ S)
    (t : ℝ) (j l : Site L) :
    ip (gather S t c (b j u)) (gather P t c (b l u)) ≤
      ip (gather S t b u) (b j u) * ip (gather P t b u) (b l u) +
        (pair u t S P + t^2 * P.card) * corr u j l := by
  rw [gather_ip,gather_left,gather_left]
  have hb : ∑ i ∈ S, ∑ k ∈ P, ip (c i (b j u)) (c k (b l u)) ≤
      ∑ i ∈ S, ∑ k ∈ P, (corr u i j*corr u k l +
        (corr u i k + sameSite i k) * corr u j l) :=
    sum_le_sum fun i _ => sum_le_sum fun k _ => by rw [corr_comm u i k]; exact h.four _ _ _ _
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
  simp only [pair_eq,sum_add_distrib,← mul_sum,← sum_mul,gathered_delta hp]
  unfold corr
  ring

/-- Four-point bound for the full ordinary neighbor set and the initially ordinary subset `O`;
the delta contribution uses the cardinality of `O`, including on a double bond. -/
theorem B4 (h : MinState A f u) (hp : P ⊆ S) (t : ℝ) :
    ip (gather S t c (gather S t b u)) (gather P t c (gather P t b u)) ≤
      2 * pair u t S S * pair u t P P + (t^2*P.card) * pair u t S P := by
  have hb := sum_le_sum (s := S) fun j _ =>
    sum_le_sum (s := P) fun l _ => B4_partial h hp t j l
  have he : ip (gather S t c (gather S t b u)) (gather P t c (gather P t b u)) ≤
      pair u t S S * pair u t P P + (pair u t S P + t^2 * P.card) * pair u t S P := by
    rw [product_ip]
    refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
    simp only [sum_add_distrib,← mul_sum,← sum_mul]
    have hex (F : Finset (Site L)) :
        pair u t F F = t * ∑ i ∈ F, ip (gather F t b u) (b i u) := gather_right _ _ _ _ _
    rw [hex S,hex P,pair_eq u t S P]
    ring
  have hs := schwarz_sq (gather S t b u) (gather P t b u)
  change pair u t S P ^ 2 ≤ pair u t S S * pair u t P P at hs
  linarith only [he,hs]

end Mott.Gas
