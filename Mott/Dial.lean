module

public import Mott.Medium

/-! One background comparison for the ordinary and wall-retaining open lines. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

/-- Only two choices enter the chronological proof. Set z=false to
erase the open line without retaining any walls in the background. -/
def keep (z : Bool) (P : Finset (Site L)) := if z then P else ∅

theorem keep_admissible (z : Bool) {A P : Finset (Site L)} {m : Fock L N}
    (h : admissible A P m) : admissible (keep z A) (keep z P) m := by
  cases z
  · exact admissible_free _
  exact h

theorem keep_empty (z : Bool) : keep z (∅ : Finset (Site L)) = ∅ := by simp [keep]

theorem bonus_empty (L : ℕ) (g : ℝ) : bonus (L := L) g ∅ ∅ = 0 := by
  simp [bonus,loss,links]

/-- Both open clocks have exactly the same factors at insertion times.
Positive-rate recursion does not require that the real events be distinct in space. -/
def dial (z : Bool) (a : Costs) (x : Route L n) : Kernel.Clock (Event n) :=
  if z then lineClock a x else
    { a.clock x fullHeight with edge := realEdge x, nonneg := real_nn x }

theorem dial_edge (z : Bool) (a : Costs) (x : Route L n) (S : Done n) (j : Event n) :
    (dial z a x).edge S j = realEdge x S j := by cases z <;> rfl

def series (z : Bool) (a : Costs) (x y : Site L) (n : ℕ) :=
  ∑ w : Steps n, if route x w (Fin.last n) = y then (dial z a (route x w)).value else 0

theorem series_nn (z : Bool) (a : Costs) (x y : Site L) (n : ℕ) : 0 ≤ series z a x y n := by
  refine sum_nonneg fun _ _ => ?_
  split
  · exact Kernel.Clock.value_nn _
  exact le_rfl

def boundAll (z : Bool) (a : Costs) (x y : Site L) := ∑' n, series z a x y n

structure Covered (z : Bool) (g μ : ℝ) (a : Costs) : Prop where
  pos : 0 < g
  rate : ∀ {L n : ℕ} (x : Route L n) (S : Done n), allowed x S →
    (dial z a x).rate S ≤ extra g μ x S + bonus g (keep z (holes x S)) (keep z (particles x S))

theorem paid_full {g μ : ℝ} {a : Costs} (h : Fits g μ a) : Covered true g μ a where
  pos := Refined.gm_pos.trans_le h.pos
  rate x S hx := extra_bound h x S hx

def Stable (z : Bool) (L N : ℕ) (g : ℝ) : Prop :=
  ∀ A P : Finset (Site L), Disjoint A P → ∀ v : Fock L N → ℝ, (∀ m, 0 ≤ v m) →
    0 ≤ v ⬝ᵥ form g (keep z A) (keep z P) v

theorem stable_full {g : ℝ} (h : B1 L N g) : Stable true L N g := h

/-- The plain choice needs only the Rayleigh principle in the original
number sector, with no grand canonical or chemical potential input. -/
theorem stable_plain (L N : ℕ) (g : ℝ) : Stable false L N g := by
  intro A P _ v _
  have he : form g (∅ : Finset (Site L)) ∅ v = H L N g *ᵥ v - E L N g • v := by
    funext m
    simp only [form,energy,admissible_free,ite_true,diag_free,bonus_empty,sub_zero,
      jump_free,← hop_sum,H,sub_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec_diagonal]
    change _ = g * pairs m * v m - (∑ k, transfers L N m k * v k) - _
    ring
  change 0 ≤ v ⬝ᵥ form g ∅ ∅ v
  rw [he,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  exact sub_nonneg.mpr (rayleigh g v)

theorem Stable.diagonal {z : Bool} {g : ℝ} (h : Stable z L N g)
    {A P : Finset (Site L)} (hd : Disjoint A P) (m : Fock L N) :
    0 ≤ energy g (keep z A) (keep z P) m := by
  let v : Fock L N → ℝ := fun k => if k = m then 1 else 0
  have hv (k : Fock L N) : 0 ≤ v k := by dsimp [v]; split <;> norm_num
  have hh := h A P hd v hv
  rw [dotProduct,Fintype.sum_eq_single m (fun k hk => by simp [v,hk]),show v m = 1 by simp [v],
    one_mul,form,show v m = 1 by simp [v],mul_one] at hh
  exact (sum_nonneg fun e _ => mul_nonneg (jump_nn _ _ _ _) (hv _)).trans (sub_nonneg.mp hh)

end Mott.Bath
