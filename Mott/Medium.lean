module

public import Mott.Stack
public import Mott.Erasure
public import Mott.Chronicle
public import Mott.Summation

/-! Canonical constrained background, with unit-occupation walls and the amplified displaced ladder. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Refined Switching

/-- A hole forces unit background occupation. A particle allows any
occupation at least one. -/
def admissible (A P : Finset (Site L)) (m : Fock L N) :=
  (∀ x ∈ A, occ m x = 1) ∧ ∀ x ∈ P, 1 ≤ occ m x

def diag (g : ℝ) (P : Finset (Site L)) (m : Fock L N) :=
  g * (pairs m + ∑ x ∈ P, ((occ m x : ℝ)-1))

def ladder (P : Finset (Site L)) (x : Site L) (n : ℕ) :=
  if x ∈ P then Real.sqrt (3/2*((n-1:ℕ):ℝ)) else Real.sqrt n

def jump (A P : Finset (Site L)) (m : Fock L N) (e : Edge L) :=
  if admissible A P m ∧ admissible A P (occupied m e) then
    ladder P (src e) (occ m (src e)) * ladder P (dst e) (occ m (dst e)+1) else 0

theorem ladder_nn (P : Finset (Site L)) (x : Site L) (n : ℕ) : 0 ≤ ladder P x n := by
  unfold ladder; split <;> exact Real.sqrt_nonneg _

theorem jump_nn (A P : Finset (Site L)) (m : Fock L N) (e : Edge L) : 0 ≤ jump A P m e := by
  unfold jump; split
  · exact mul_nonneg (ladder_nn _ _ _) (ladder_nn _ _ _)
  exact le_rfl

@[simp] theorem admissible_free (m : Fock L N) : admissible ∅ ∅ m := by simp [admissible]

@[simp] theorem diag_free (g : ℝ) (m : Fock L N) : diag g ∅ m = g * pairs m := by simp [diag]

@[simp] theorem jump_free (m : Fock L N) (e : Edge L) : jump ∅ ∅ m e = coeff m e := by
  simp [jump,ladder,coeff_value,Real.sqrt_mul]

def bonus (g : ℝ) (A P : Finset (Site L)) :=
  (ah*A.card + ap*P.card - loss A P)/g

def extra (g μ : ℝ) (x : Route L n) (S : Done n) :=
  (g-μ)*(up S).card + μ*(down S).card + g * overlap x S

theorem extra_bound {g μ : ℝ} {a : Costs} (f : Fits g μ a) (x : Route L n) (S : Done n)
    (hs : allowed x S) :
    (lineClock a x).rate S ≤ extra g μ x S + bonus g (holes x S) (particles x S) := by
  refine (f.clock x S hs).trans ?_
  have hp : 0 ≤ ap/g := div_nonneg (by norm_num [ap,cP]) (gm_pos.trans_le f.pos).le
  have he := mul_le_mul_of_nonneg_left (excess x S) hp
  rw [openRate,extra,bonus,holes_card x S hs]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

def energy (g : ℝ) (A P : Finset (Site L)) (m : Fock L N) :=
  if admissible A P m then diag g P m - E L N g - bonus g A P else 0

def form (g : ℝ) (A P : Finset (Site L)) (v : Fock L N → ℝ) (m : Fock L N) :=
  energy g A P m * v m - ∑ e, jump A P m e * v (occupied m e)

/-- Canonical background lower bound after restriction to the constrained canonical sector. Impossible rows and
columns are zero, so there is no extra minimization over non-physical states. -/
def B1 (L N : ℕ) (g : ℝ) : Prop :=
  ∀ A P : Finset (Site L), Disjoint A P → ∀ v : Fock L N → ℝ, (∀ m, 0 ≤ v m) →
    0 ≤ v ⬝ᵥ form g A P v

theorem B1.diagonal {g : ℝ} (h : B1 L N g) {A P : Finset (Site L)} (hd : Disjoint A P)
    (m : Fock L N) : 0 ≤ energy g A P m := by
  let v : Fock L N → ℝ := fun k => if k = m then 1 else 0
  have hv (k : Fock L N) : 0 ≤ v k := by dsimp [v]; split <;> norm_num
  have hh := h A P hd v hv
  rw [dotProduct,Fintype.sum_eq_single m (fun k hk => by simp [v,hk]),show v m = 1 by simp [v],
    one_mul,form,show v m = 1 by simp [v],mul_one] at hh
  exact (sum_nonneg fun e _ => mul_nonneg (jump_nn _ _ _ _) (hv _)).trans (sub_nonneg.mp hh)

end Mott.Bath
