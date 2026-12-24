module

public import Mott.Discount

/-! The two reading orders refund the full internal edge-accounting loss. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Advance

open Kernel Refined

variable {L n : ℕ}

def span (x : Route L n) (S : Done n) (T : Finset (Fin n)) (R : ℝ) :=
  ∑ i ∈ T, (R * avail x S i (x i)+eps)

theorem hold_split (x : Route L n) (S : Done n) :
    holding x S = span x S (up S) X + span x S (down S) Y := by
  simp only [holding,single,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    univ_inter,span]

theorem span_back (x : Route L n) (S : Done n) (T : Finset (Fin n)) (R : ℝ) :
    span (turn x) (mirror S) (turnSet T) R =
      ∑ i ∈ T, (R * avail (turn x) (mirror S) i.rev (x i)+eps) := by
  simp only [span,turnSet,sum_map,Equiv.toEmbedding_apply,Fin.revPerm_apply,turn,Fin.rev_rev]

def block (P H : Finset (Site L)) (a : Site L) := arc a H/6 + arc a P/Y

theorem block_nn (P H : Finset (Site L)) (a : Site L) : 0 ≤ block P H a :=
  add_nonneg (div_nonneg (arc_nn _ _) (by norm_num)) (div_nonneg (arc_nn _ _) (by norm_num [Y]))

theorem charge_image (x : Route L n) (T : Finset (Fin n)) (f : Site L → ℝ)
    (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ T.image x, f a ≤ ∑ i ∈ T, f (x i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [image_insert,sum_insert hi]
    by_cases h : x i ∈ T.image x
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (hf _))
    rw [sum_insert h]
    exact add_le_add le_rfl ih

theorem saved (x : Route L n) (S : Done n) (h : allowed x S)
    (T : Finset (Fin n)) {R : ℝ} (hr : 0 ≤ R) :
    span x S T R + span (turn x) (mirror S) (turnSet T) R +
      R * (links (T.image x) (holes x S)/6 + links (T.image x) (particles x S)/Y) ≤
    (T.card : ℝ) * (2*R+2*eps) := by
  have he : links (T.image x) (holes x S)/6 + links (T.image x) (particles x S)/Y =
      ∑ a ∈ T.image x, block (particles x S) (holes x S) a := by
    rw [links,links,Finset.sum_div,Finset.sum_div,← sum_add_distrib]; rfl
  rw [he]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (charge_image _ _ _ (block_nn _ _)) hr))
  rw [span_back,span,mul_sum,← sum_add_distrib,← sum_add_distrib,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  rw [block]
  linarith only [mul_le_mul_of_nonneg_left (two_avail x S h i) hr]

def refund (A P : Finset (Site L)) :=
  Y/6*(links A A/2) + X/Y*(links P P/2) + (X+6)/12*links A P

def loss (A P : Finset (Site L)) :=
  cA*(links A A/2) + (2*cP-D)*(links P P/2) + (cP+tax)*links A P

theorem refund_covers (A P : Finset (Site L)) {g : ℝ} (hg : gm ≤ g) :
    loss A P / g ≤ θ * refund A P := by
  obtain ⟨h1,h2,h3⟩ := adj_bounds hg
  rw [loss,refund]
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  linarith only [mul_le_mul_of_nonneg_right h1 (links_nn A A),
    mul_le_mul_of_nonneg_right h2 (links_nn P P),mul_le_mul_of_nonneg_right h3 (links_nn A P)]

theorem covered (x : Route L n) (S : Done n) (h : allowed x S) :
    (holding x S + holding (turn x) (mirror S))/2 + refund (holes x S) (particles x S) ≤
    (X+eps) * (up S).card + (Y+eps) * (down S).card := by
  have hu := saved x S h (up S) (R := X) (by norm_num [X])
  have hd := saved x S h (down S) (R := Y) (by norm_num [Y])
  rw [← show particles x S = (up S).image x from rfl,links_comm (particles x S) (holes x S)] at hu
  rw [← show holes x S = (down S).image x from rfl] at hd
  rw [hold_split,hold_split,up_mirror,down_mirror,refund]
  unfold X Y at *
  linarith only [hu,hd]

theorem refund_nn (A P : Finset (Site L)) : 0 ≤ refund A P := by
  have := links_nn A A
  have := links_nn P P
  have := links_nn A P
  unfold refund X Y
  positivity

def slowFast : Pair := ⟨ℓ,θ,by norm_num [ℓ],by norm_num [θ],theta_split⟩
def half : Pair := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num⟩

def dilation : ℝ := 1 + 1/10^10

theorem dilation_gt : 1 < dilation := by norm_num [dilation]
theorem dilation_pos : 0 < dilation := zero_lt_one.trans dilation_gt

/-- Rate after replacing surplus distinct-site charges by small reductions
of the pair repulsion and keeping the internal bonds. -/
def openRate (g m : ℝ) (x : Route L n) (S : Done n) :=
  (g-m+ap/g)*(up S).card + (m+ah/g)*(down S).card +
    (g-ap/g)*overlap x S - loss (holes x S) (particles x S)/g

def combined (a : Costs) (x : Route L n) (S : Done n) :=
  slowFast.mix (a.onCut x S) (half.mix (holding x S) (holding (turn x) (mirror S)))

structure Fits (g m : ℝ) (a : Costs) : Prop where
  pos : gm ≤ g
  particle : θ*X + ℓ*a.xp + 4/10^8 ≤ g-m+ap/g
  hole : θ*Y + ℓ*a.xm + 4/10^8 ≤ m+ah/g
  both : ℓ*a.both + 1/5000 ≤ g-ap/g
  xp : a.xp ≤ 33
  xm : a.xm ≤ 33
  rep : a.both ≤ 33

theorem Fits.dominates {g m : ℝ} {a : Costs} (f : Fits g m a) (x : Route L n)
    (S : Done n) (h : allowed x S) : dilation * combined a x S ≤ openRate g m x S := by
  have hup : dilation*(ℓ*a.xp + θ*(X+eps)) ≤ g-m+ap/g := by
    apply le_trans _ f.particle
    unfold dilation ℓ θ X eps
    linarith only [f.xp]
  have hdn : dilation*(ℓ*a.xm + θ*(Y+eps)) ≤ m+ah/g := by
    apply le_trans _ f.hole
    unfold dilation ℓ θ Y eps
    linarith only [f.xm]
  have hp : dilation*(ℓ*a.both) ≤ g-ap/g := by
    apply le_trans _ f.both
    unfold dilation ℓ
    linarith only [f.rep]
  have hr := (refund_covers (holes x S) (particles x S) f.pos).trans
    (le_mul_of_one_le_left (mul_nonneg (show 0 ≤ θ by norm_num [θ]) (refund_nn _ _)) dilation_gt.le)
  have hh := mul_le_mul_of_nonneg_left (covered x S h)
    (show 0 ≤ dilation*θ by norm_num [dilation,θ])
  simp only [combined,openRate,slowFast,half,Pair.mix,Costs.onCut]
  linarith only [hr,hh,mul_le_mul_of_nonneg_right hup (Nat.cast_nonneg (α := ℝ) (up S).card),
    mul_le_mul_of_nonneg_right hdn (Nat.cast_nonneg (α := ℝ) (down S).card),
    mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) (overlap x S))]

end Mott.Walk.Advance
