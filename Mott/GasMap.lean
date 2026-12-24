module

public import Mott.DropEdge

/-! Identify the rest and the two couplings before and after release. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {x i j : Site L} {O C A P : Finset (Site L)} {r g : ℝ}

def plusP (p : Bool) (x : Site L) (P : Finset (Site L)) := if p then insert x P else P

theorem plusP_away (p : Bool) (P : Finset (Site L)) (hi : i ≠ x) :
    i ∈ plusP p x P ↔ i ∈ P := by cases p <;> simp [plusP,hi]

theorem rest_congr {T Z : Rates L} (h : ∀ i j, i ≠ x → j ≠ x → T i j = Z i j) :
    rest T x = rest Z x := by
  unfold rest
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [h i j (mem_away.mp hi) (mem_away.mp hj)]

theorem rest_before (p : Bool) (x : Site L) (O C P : Finset (Site L)) (r : ℝ) :
    rest (grid r O C (plusP p x P)) x = rest (bed r O C P x) x := by
  apply rest_congr
  intro i j hi hj
  simp [bed,grid,wire,hi,plusP_away p P hi,plusP_away p P hj]

theorem rest_after (x : Site L) (O C P : Finset (Site L)) (r : ℝ) :
    rest (grid r O (insert x C) P) x = rest (bed r O C P x) x := by
  apply rest_congr
  intro i j hi hj
  simp [bed,grid,wire,hi,hj]

theorem around_before (p : Bool) (ho : O ⊆ C) (hx : x ∉ C) (hp : x ∉ P) (a : Site L → Ops L) :
    around (grid r O C (plusP p x P)) x a =
      oldDrive p (arc x O) (coupling (nbr x C) (mult L) r) •
      gather (nbr x O) (scale (nbr x C)) a := by
  have hxO : x ∉ O := fun h => hx (ho h)
  cases p with
  | false =>
    rw [oldDrive,ite_eq_right (by simp),zero_smul]
    exact sum_eq_zero fun j hj => by
      rw [grid_off (mem_away.mp hj).symm]; simp [wire,plusP,hx,hp,hxO]
  | true =>
    have he : around (grid r O C (plusP true x P)) x a =
        boost • (coupling (nbr x O) (mult L) r • gather (nbr x O) (scale (nbr x O)) a) := by
      rw [← row_sum,around,smul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [grid_off (mem_away.mp hj).symm]
      by_cases h : j ∈ O <;> simp [wire,plusP,hx,hxO,h,smul_smul]
    rw [he]
    rcases eq_empty_or_nonempty (nbr x O) with h|h
    · simp [h,gather]
    have hh := h.mono (nbr_sub x ho)
    have ha : arc x O ≠ 0 := by
      rw [arc_nbr]
      have hn := card_pos.mpr h
      have ht : 0 < mult L := by rcases mult_cases L with h|h <;> omega
      positivity
    have hw (B : Finset (Site L)) (hb : B.Nonempty) :
        coupling B (mult L) r * scale B = mult L * r := by
      have hn := card_pos.mpr hb
      unfold coupling scale; field_simp
    simp only [gather,oldDrive,ha,ne_eq,not_false_eq_true,and_self,ite_true,smul_smul,
      ← mul_assoc]
    rw [mul_assoc boost,mul_assoc (Real.sqrt _),hw _ h,hw _ hh]
    rfl

theorem around_after (ho : O ⊆ C) (hx : x ∉ C) (hp : x ∉ P) (a : Site L → Ops L) :
    around (grid r O (insert x C) P) x a =
      coupling (nbr x C) (mult L) r • gather (nbr x C) (scale (nbr x C)) a := by
  rw [← row_sum,around]
  refine sum_congr rfl fun j hj => ?_
  rw [grid_off (mem_away.mp hj).symm]
  simp [wire,hp,show x ∉ O from fun h => hx (ho h),mem_away.mp hj]

theorem split_drive {T : Rates L} (hs : ∀ i j, T i j = T j i)
    {t z : ℝ} {B : Finset (Site L)}
    (he : ∀ a, around T x a = z • gather B t a) :
    gas T = rest T x + onSite x (T x x) -
      z • (c x * gather B t b + gather B t c * b x) := by
  have hc : b x * around T x c = around T x c * b x := by
    simp only [around,mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc]
    refine sum_congr rfl fun j hj => ?_
    rw [ccr,sameSite,ite_eq_right (mem_away.mp hj).symm,zero_smul,add_zero]
  rw [split_gas hs,hc,he,he,mul_smul_comm,smul_mul_assoc,smul_add]

end Mott.Gas
