module

public import Mott.Dial

/-! The canonical background lower bound suffices for all proper time cuts, and the outer cuts give the two regulated physical resolvents. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ} {z : Bool}

open Walk Walk.Advance Refined Switching

/-- Cut energy minus the canonical background comparison value, with the open cut charge added
back. The external denominator retains its original regulator. -/
def source (z : Bool) (g ε : ℝ) (a : Costs) (x : Route L n) (S : Done n) (m : Fock L N) :=
  if S = ∅ ∨ S = univ then denom g (E L N g) ε m
  else (dial z a x).rate S + if allowed x S then energy g (keep z (holes x S)) (keep z (particles x S)) m else 0

def transit (z : Bool) (x : Route L n) (S : Done n) (m : Fock L N) (e : Edge L) :=
  if allowed x S then jump (keep z (holes x S)) (keep z (particles x S)) m e else 0

theorem transit_free (x : Route L n) (S : Done n) (he : S = ∅ ∨ S = univ)
    (m : Fock L N) (e : Edge L) : transit z x S m e = coeff m e := by
  rcases he with rfl|rfl <;> simp [transit,keep_empty,allowed,holes,particles,up,down]

variable {g ε : ℝ}

def system (b : Stable z L N g) (hε : 0 < ε) (Ω : Fock L N) (a : Costs) (x : Route L n) :
    Stream.System (Event n) (Fock L N) (Edge L) where
  clock := dial z a x
  den := source z g ε a x
  amp := transit z x
  next := occupied
  base := Ω
  den_pos := by
    intro S m
    rw [source]
    split
    · exact denom_pos le_rfl hε m
    next h =>
      refine add_pos_of_pos_of_nonneg ((dial z a x).positive _
        (nonempty_iff_ne_empty.mpr (not_or.mp h).1) (not_or.mp h).2) ?_
      split
      · exact b.diagonal (apart _ _ ‹_›) _
      exact le_rfl
  amp_nn := by
    intro S m e
    rw [transit]
    split
    · exact jump_nn _ _ _ _
    exact le_rfl

variable (b : Stable z L N g) (hε : 0 < ε) (Ω : Fock L N) (a : Costs) (x : Route L n)

theorem quadratic : (system b hε Ω a x).Coercive := by
  intro S hs hu v hv
  have he : ¬ (S = ∅ ∨ S = univ) := not_or.mpr ⟨hs.ne_empty,hu⟩
  change (dial z a x).rate S * _ ≤ _
  by_cases hoc : allowed x S
  · have h := b _ _ (apart x S hoc) v hv
    have eq : (system b hε Ω a x).apply S v =
        (dial z a x).rate S • v + form g (keep z (holes x S)) (keep z (particles x S)) v := by
      funext m
      simp only [Stream.System.apply,Stream.System.backPart,system,source,transit,
        he,ite_false,hoc,ite_true,form,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq,dotProduct_add,dotProduct_smul,smul_eq_mul]
    exact le_add_of_nonneg_right h
  have eq : (system b hε Ω a x).apply S v = (dial z a x).rate S • v := by
    funext m
    simp [Stream.System.apply,Stream.System.backPart,system,source,transit,he,hoc]
  rw [eq,dotProduct_smul,smul_eq_mul]

theorem free_apply (S : Done n) (he : S = ∅ ∨ S = univ) (v : Fock L N → ℝ) :
    (system b hε Ω a x).apply S v = shift L N g (E L N g) ε *ᵥ v := by
  funext m
  change source z g ε a x S m * v m - (∑ e, transit z x S m e * v (occupied m e)) = _
  simp only [source,ite_eq_left he,transit_free x S he,← hop_sum,denom,shift,H,sub_mulVec,
    Matrix.smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec_diagonal]
  change _ = g * pairs m * v m - (∑ k, transfers L N m k * v k) - _
  ring

def column (g ε : ℝ) (Ω : Fock L N) := fun m => resolvent L N g (E L N g) ε Ω m

theorem boundaries : (system b hε Ω a x).Ends (column g ε Ω) where
  nonneg := resolvent_nonneg le_rfl hε Ω
  right := by
    intro m
    rw [free_apply _ _ _ _ _ _ (Or.inr rfl)]
    have h := congrArg (fun A : Op L N => A m Ω) (resolvent_pair (g := g)
      (L := L) (N := N) le_rfl hε).1
    have hv : column g ε Ω = fun i => resolvent L N g (E L N g) ε i Ω := by
      funext i
      change (resolvent L N g (E L N g) ε)ᵀ i Ω = _
      rw [resolvent_symm]
    rw [hv]
    calc
      _ = (1 : Op L N) m Ω := h
      _ = _ := by by_cases he : m = Ω <;> simp [Matrix.one_apply,Stream.System.final,system,he]
  left := by
    intro u
    rw [free_apply _ _ _ _ _ _ (Or.inl rfl)]
    change (resolvent L N g (E L N g) ε *ᵥ (shift L N g (E L N g) ε *ᵥ u)) Ω = _
    rw [mulVec_mulVec,(resolvent_pair le_rfl hε).2,one_mulVec]
    rfl

theorem column_dot (g ε : ℝ) (Ω : Fock L N) :
    let R := resolvent L N g (E L N g) ε
    column g ε Ω ⬝ᵥ column g ε Ω = (R * R) Ω Ω := by
  intro R
  have he : Rᵀ = R := resolvent_symm _ _ _ _ _
  calc
    _ = (R * Rᵀ) Ω Ω := rfl
    _ = _ := by rw [he]

end Mott.Bath
