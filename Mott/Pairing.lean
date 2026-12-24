module

public import Mott.StartEnd

/-! Factor the entire product into the labeled open edges and background ladders. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ} {z : Bool}

open Walk Walk.Advance Switching

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ} {w : Wiring V} {p : V} {x : Route L n}

namespace Ribbon

variable (R : Ribbon D p w x)

def paired (z : Bool) (D : Film V (Site L)) (p : V) (w : Wiring V) (i : V) :=
  D.combined z p w (.inl i) * D.combined z p w (.inr i)

def inside (p : V) (w : Wiring V) := univ.filter (live p w)

omit [DecidableEq V] in
@[simp] theorem mem_inside {i : V} : i ∈ inside p w ↔ live p w i := by simp [inside]

include R in
omit [DecidableEq V] in
theorem path_weight :
    (∏ v ∈ inside p w, paired z D p w v) =
    ∏ i : Fin n, D.tagged p w (tail p w i) * D.tagged p w (head p w i) := by
  simp only [paired,prod_mul_distrib]
  congr 1
  · symm
    refine prod_bij (fun i _ => vert p w i) (fun i _ => mem_inside.mpr (R.living _))
      (fun _ _ _ _ e => R.injective e) ?_ ?_
    · intro v hv
      obtain ⟨i,hi⟩ := R.enumerate (mem_inside.mp hv)
      exact ⟨i,mem_univ _,hi⟩
    intro i _
    rw [Film.combined,ite_eq_left (show Film.inPath p w (.inl (vert p w i)) from R.living i)]
    rfl
  symm
  refine prod_bij (fun i _ => w (vert p w i))
    (fun i _ => mem_inside.mpr ((live_step _ _ _).mpr (R.living _)))
    (fun _ _ _ _ e => R.injective (w.injective e)) ?_ ?_
  · intro v hv
    obtain ⟨j,rfl⟩ := w.surjective v
    obtain ⟨i,hi⟩ := R.enumerate ((live_step _ _ _).mp (mem_inside.mp hv))
    exact ⟨i,mem_univ _,congrArg w hi⟩
  intro i _
  have h : Film.inPath p w (.inr (w (vert p w i))) := (live_step _ _ _).mpr (R.living _)
  rw [Film.combined,ite_eq_left h]
  rfl

theorem split_all (r : D.Runs h) (a : Costs) :
    (∏ e, D.combined z p w e) =
      (∏ j, (dial z a x).edge (R.cut (R.time j)) j) * ∏ i ∈ closed p w, paired z D p w i := by
  rw [← R.path_product r a,← R.path_weight,Fintype.prod_sum_type,← prod_mul_distrib,inside,closed,
    prod_filter_mul_prod_filter_not]
  rfl

theorem open_count (e : Port V) :
    (Switching.line D.board p w e).card = pile x (R.cut (D.top e)) (D.site e) := by
  rw [Switching.line,Film.active_top R.good,R.open_particles,card_image_of_injective _ R.injective]
  rfl

omit [DecidableEq V] in
include R in
theorem back_level (r : D.Runs h) (e : Port V) :
    1 + (spare D.board p w e).card = D.back p w (D.top e) (D.site e) := by
  rw [Film.back,r.stock_top R.good]
  rw [add_comm]
  have eq (s : Finset V) (f : V → Prop) (a b : DecidablePred f) :
      @Finset.filter V f a s = @Finset.filter V f b s := by rw [Subsingleton.elim a b]
  unfold spare Film.side
  exact congrArg (· + (1:ℕ)) (congrArg Finset.card (eq _ _ _ _))

theorem closed_price (r : D.Runs h) {e : Port V} (he : ¬Film.inPath p w e) :
    D.combined z p w e =
      ladder (keep z (particles x (R.cut (D.top e)))) (D.site e) (D.back p w (D.top e) (D.site e)) := by
  rw [Film.combined,ite_eq_right he,R.open_count,ladder,← R.back_level r,changed]
  cases z
  · simp [keep,bose,add_comm]
  simp only [keep,ite_true,← pile_pos]
  by_cases hz : pile x (R.cut (D.top e)) (D.site e) = 0
  · simp [hz,bose,add_comm]
  simp [hz,Nat.pos_of_ne_zero hz]

end Ribbon

end Mott.Bath
