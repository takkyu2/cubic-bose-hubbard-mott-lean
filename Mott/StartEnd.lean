module

public import Mott.Marking

/-! Move the two square roots of two to the initial port of each upward line and take all products over events. -/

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

def begin (i : Fin n) := if i.succ ∉ R.post i.castSucc
  then launch fullHeight x (R.post i.castSucc) i else 1

def stopCost (i : Fin n) := if i.castSucc ∈ R.post i.succ
  then land fullHeight x (R.post i.succ) i else 1

omit [Fintype V] [DecidableEq V] in
theorem start_identity (i : Fin n) :
    (∏ j : Event n, if i.castSucc = j ∧ i.succ ∉ R.post j then
      launch fullHeight x (R.post j) i else 1) = R.begin i := by
  rw [Fintype.prod_eq_single i.castSucc]
  · simp [begin]
  intro j hj; simp [Ne.symm hj]

omit [Fintype V] [DecidableEq V] in
theorem stop_identity (i : Fin n) :
    (∏ j : Event n, if i.succ = j ∧ i.castSucc ∈ R.post j then
      land fullHeight x (R.post j) i else 1) = R.stopCost i := by
  rw [Fintype.prod_eq_single i.succ]
  · simp [stopCost]
  intro j hj; simp [Ne.symm hj]

omit [DecidableEq V] in
theorem split_price (r : D.Runs h) (a : Costs) :
    (∏ j, (dial z a x).edge (R.cut (R.time j)) j) =
      (∏ i, R.begin i) * ∏ i, R.stopCost i := by
  have he (j : Event n) :
      (dial z a x).edge (R.cut (R.time j)) j =
      (∏ i ∈ departure (R.post j) j, launch fullHeight x (R.post j) i) *
        ∏ i ∈ arrival (R.post j) j, land fullHeight x (R.post j) i := by
    rw [dial_edge,realEdge,ite_eq_left (R.ok r _),← R.cut_after,splitFactor,
      ite_eq_left (R.ok r _)]
    rfl
  simp only [he,prod_mul_distrib,departure,arrival,prod_filter]
  congr 1
  · rw [prod_comm]; exact prod_congr rfl fun i _ => R.start_identity i
  rw [prod_comm]; exact prod_congr rfl fun i _ => R.stop_identity i

theorem line_card (i : Fin n) (hi : D.high (head p w i)) :
    (Switching.line D.board p w (head p w i)).card = (group x (R.post i.succ) i).card + 1 := by
  have hh := R.good.mem (R.needed i hi)
  rw [head,owner_sink'] at hh
  have hc := card_erase_add_one hh
  rw [show Sum.inr (w (vert p w i)) = head p w i from rfl] at hc
  rw [← hc,R.head_group i hi,
    card_image_of_injective _ R.injective]

theorem tag_price (i : Fin n) :
    D.tagged p w (tail p w i) * D.tagged p w (head p w i) = R.begin i * R.stopCost i := by
  have he : D.high (tail p w i) ↔ D.high (head p w i) := (R.good (vert p w i)).2.1
  rw [Film.tagged,Film.tagged,begin,stopCost]
  by_cases hi : D.high (head p w i)
  · rw [ite_eq_left (he.mpr hi),ite_eq_left hi,
      ite_eq_left ((R.tail_active i).mp (he.mpr hi)),ite_eq_left ((R.head_active i).mp hi),
      endShare,endShare,R.tail_mark,R.head_mark i hi,R.tail_group,card_image_of_injective _ R.injective,
      R.line_card i hi,launch,land]
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
  rw [ite_eq_right (mt he.mp hi),ite_eq_right hi,
    ite_eq_right (mt (R.tail_active i).mpr (mt he.mp hi)),ite_eq_right (mt (R.head_active i).mpr hi)]

theorem path_product (r : D.Runs h) (a : Costs) :
    (∏ i : Fin n, D.tagged p w (tail p w i) * D.tagged p w (head p w i)) =
      ∏ j, (dial z a x).edge (R.cut (R.time j)) j := by
  rw [R.split_price r a,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => R.tag_price i

end Ribbon

end Mott.Bath
