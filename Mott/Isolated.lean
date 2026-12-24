module

public import Mott.Calibration

/-! Freeze one site and identify the rank-one Schur correction on the unbounded domain. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

/-- The removed mode is retained as an isolated auxiliary mode. Its residual
one-particle energy is strictly positive. -/
structure Isolated (T : Rates L) (x : Site L) : Prop where
  diag : T x x = -padRate
  off : ∀ y, x ≠ y → T x y = 0

variable {x : Site L} {T : Rates L} {S P : Finset (Site L)} {t f lam : ℝ} {v : Vec L}

theorem Isolated.empty (h : Isolated T x) (ht : Regular T) (hv : MinState (gas T) f v) :
    EmptyAt x v := by
  have he := B2 hv ht.sym ht.nn x
  have hh : fieldSize T v x = 0 := sum_eq_zero fun i hi => by
    rw [h.off i (mem_away.mp hi).symm,zero_mul]
  rw [hh,mul_zero,add_zero,h.diag,neg_mul] at he
  have ha : corr v x x = 0 := by
    have hn := corr_nn v x
    by_contra hn'
    linarith only [mul_pos pad_positive (hn.lt_of_ne (Ne.symm hn')),he,fact_nn v x]
  exact (empty_iff x v).mpr (definite ha)

theorem Isolated.around_eq (h : Isolated T x) (a : Site L → Ops L) :
    around T x a = 0 := sum_eq_zero fun i hi => by
  rw [h.off i (mem_away.mp hi).symm,zero_smul]

theorem Isolated.gas_eq (h : Isolated T x) (ht : ∀ i j, T i j = T j i) :
    gas T = rest T x + onSite x (-padRate) := by
  rw [split_gas ht x,h.diag,h.around_eq,h.around_eq,mul_zero,mul_zero]
  abel

theorem Isolated.on_empty (h : Isolated T x) (ht : ∀ i j, T i j = T j i)
    (hv : EmptyAt x v) : gas T v = rest T x v := by
  have he : onSite x (-padRate) v = 0 := by
    rw [← hv,onSite,num,LinearMap.sub_apply,LinearMap.smul_apply,site_slot,site_slot]
    simp [pot]
  rw [h.gas_eq ht,LinearMap.add_apply,he,add_zero]

/-- The normalized rank-one operator extends across all sectors, including the diagonal. -/
def bump (T : Rates L) (P : Finset (Site L)) (t lam : ℝ) : Rates L :=
  Matrix.of fun i j => T i j + if i ∈ P ∧ j ∈ P then lam*t^2 else 0

theorem mode_expand (P : Finset (Site L)) (t : ℝ) :
    modeNum P t = t^2 • ∑ i ∈ P, ∑ j ∈ P, c i * b j := by
  rw [modeNum,gather,gather,smul_mul_assoc,mul_smul_comm,smul_smul,← sq,sum_mul]
  simp only [mul_sum]

theorem bump_gas (T : Rates L) (P : Finset (Site L)) (t lam : ℝ) :
    gas (bump T P t lam) = gas T - lam • modeNum P t := by
  have he : (∑ i, ∑ j, (if i ∈ P ∧ j ∈ P then lam*t^2 else 0) • (c i * b j)) =
      lam • modeNum P t := by
    rw [mode_expand,smul_smul,smul_sum]
    simp only [ite_smul,zero_smul,← sum_filter]
    rw [← sum_filter_of_ne (p := fun i => i ∈ P) (s := univ)]
    · simp only [filter_mem_eq_inter,univ_inter]
      refine sum_congr rfl fun i hi => ?_
      simp [hi,smul_sum]
    intro i _ hi
    by_contra hn
    simp [hn] at hi
  simp only [gas,bump,of_apply,add_smul,sum_add_distrib,he]
  abel

theorem Isolated.bump_eq (h : Isolated T x) (hx : x ∉ P) (t lam : ℝ) :
    Isolated (bump T P t lam) x := by
  constructor
  · simp [bump,hx,h.diag]
  intro i hi
  simp [bump,hx,h.off i hi]

theorem Remote.down_sum (hx : x ∉ S) (t η : ℝ) : Remote x (sumDown S t η) := by
  apply Remote.gathered
  intro i hi
  have he : i ≠ x := by rintro rfl; exact hx hi
  apply Remote.add
  · intro k w; unfold b lower; apply slot_gate he
  apply Remote.scale
  intro k w; unfold r unitOp; apply slot_gate he

theorem Remote.up_sum (hx : x ∉ S) (t η : ℝ) : Remote x (sumUp S t η) := by
  apply Remote.gathered
  intro i hi
  have he : i ≠ x := by rintro rfl; exact hx hi
  apply Remote.add
  · intro k w; unfold c raise; apply slot_gate he
  apply Remote.scale
  intro k w; unfold s unitOp; apply slot_gate he

theorem Remote.mark_sum (hx : x ∉ S) (t : ℝ) : Remote x (gather S t s) := by
  apply Remote.gathered
  intro i hi k w
  unfold s unitOp
  apply slot_gate (show i ≠ x by rintro rfl; exact hx hi)

theorem Remote.b_sum (hx : x ∉ S) (t : ℝ) : Remote x (gather S t b) := by
  apply Remote.gathered
  intro i hi k w
  unfold b lower
  apply slot_gate (show i ≠ x by rintro rfl; exact hx hi)

end Mott.Gas
