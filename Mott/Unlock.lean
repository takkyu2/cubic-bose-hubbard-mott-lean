module

public import Mott.GasMap

/-! Pass from the collective release lemma back to the shifted periodic-lattice Hamiltonian. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {x i j : Site L} {O C A P : Finset (Site L)} {r g : ℝ}

theorem before_site (p : Bool) (hx : x ∉ C) (hp : x ∉ P) :
    onSite x (grid r O C (plusP p x P) x x) =
      onSite x (-padRate) + spring p r (arc x O) • num x := by
  cases p <;> simp [onSite,grid,hx,plusP,hp,pSlope,spring] <;> module

theorem after_site (x : Site L) (μ : ℝ) :
    atSite x (normal μ) = onSite x μ + μ • (1 : Ops L) := by
  apply on_ket; intro s
  simp only [onSite,num,at_ket,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    one_apply_eq_self,normal,smul_smul]
  module

theorem grid_before (p : Bool) (ho : O ⊆ C) (hx : x ∉ C) (hp : x ∉ P) :
    gas (grid r O C (plusP p x P)) =
      locked (bed r O C P x) x (nbr x O) (scale (nbr x C)) (spring p r (arc x O))
        (oldDrive p (arc x O) (coupling (nbr x C) (mult L) r)) := by
  rw [split_drive (grid_sym _ _ _ _) (around_before p ho hx hp),rest_before,
    before_site p hx hp,locked,(bed_isolated r ho hx hp).gas_eq (bed_sym _ _ _ _ _)]
  abel

theorem grid_after (ho : O ⊆ C) (hx : x ∉ C) (hp : x ∉ P) :
    freed (bed r O C P x) x (nbr x C) (scale (nbr x C)) Refined.u
      (coupling (nbr x C) (mult L) r) =
      gas (grid r O (insert x C) P) + Refined.u • (1 : Ops L) := by
  rw [freed,release,after_site,split_drive (grid_sym _ _ _ _) (around_after ho hx hp),
    rest_after,show grid r O (insert x C) P x x = Refined.u by simp [grid]]
  abel

def stage (r : ℝ) (O C P : Finset (Site L)) (g : ℝ) :=
  Lower (gas (grid r O C P)) (g - Refined.u * C.card)

theorem Lower.shift {A : Ops L} (h : Lower A g) (a : ℝ) :
    Lower (A + a • (1 : Ops L)) (g+a) := by
  intro v
  rw [LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,map_smul,
    smul_eq_mul,add_mul]
  exact add_le_add (h v) le_rfl

/-- A single step comparing the actual, shifted, unbounded lattice Hamiltonians. -/
theorem unlock (p : Bool) (hr : 0 ≤ r) (hr' : r ≤ edgeMax)
    (ho : O ⊆ C) (hd : Disjoint C P) (hx : x ∉ C) (hp : x ∉ P)
    (h : stage r O (insert x C) P g) :
    stage r O C (plusP p x P) (g + earn p (arc x C) (arc x O)*r^2) := by
  have hg := Lower.shift h Refined.u
  rw [← grid_after ho hx hp,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,
    show g-Refined.u*((C.card:ℝ)+1)+Refined.u = g-Refined.u*C.card by ring] at hg
  have hb := (bed_mild hr hr' ho hd hx hp).compare (bed_isolated r ho hx hp)
    (by simp [nbr]) (nbr_sub x ho) p hr hr' (mult L) (mult_cases L) (arc_bounds x C) hg
  rw [stage,grid_before p ho hx hp,arc_nbr x C,arc_nbr x O,add_sub_right_comm]
  exact hb

end Mott.Gas
