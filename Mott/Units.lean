module

public import Mott.Mixed

/-! Matrix units, empty modes and the exact isometries for a three-component trial state. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

/-- Single-mode matrix units. Their products with finitely supported states stay in the domain. -/
def unitOp (x : Site L) (m n : ℕ) :=
  gate x (fun _ => m) (fun k => if k = n then 1 else 0)
def slot (x : Site L) (n : ℕ) := unitOp x n 0
def EmptyAt (x : Site L) (u : Vec L) : Prop := slot x 0 u = u

variable {x y : Site L} {v u : Vec L} {j k : ℕ}

theorem unit_ket (x : Site L) (m n : ℕ) (s : Config L) :
    unitOp x m n (ket s) = if s x = n then ket (Function.update s x m) else 0 := by
  by_cases h : s x = n <;> simp [unitOp,h]

theorem unit_dual (x : Site L) (m n : ℕ) : Dual (unitOp x m n) (unitOp x n m) := by
  apply Dual.basis
  intro s t
  have he : s x = n ∧ Function.update s x m = t ↔ t x = m ∧ Function.update t x n = s := by
    constructor
    · rintro ⟨h,rfl⟩; simp [← h]
    rintro ⟨h,rfl⟩; simp [← h]
  simp only [unitOp,gate_ket,Finsupp.smul_apply,smul_eq_mul,ket_apply]
  by_cases hh : s x = n ∧ Function.update s x m = t
  · obtain ⟨a,b'⟩ := he.mp hh
    rw [ite_eq_left hh.1,ite_eq_left hh.2,ite_eq_left a,ite_eq_left b']
  have ht := mt he.mpr hh
  push Not at hh ht
  by_cases hs : s x = n <;> by_cases hk : t x = m <;> simp [hs,hk,hh,ht] at *

theorem unit_mul (x : Site L) (i j k l : ℕ) :
    unitOp x i j * unitOp x k l = if j = k then unitOp x i l else 0 := by
  apply on_ket
  intro s
  by_cases h : j = k <;> by_cases hs : s x = l <;>
    simp [mul_apply_eq_comp,unit_ket,h,hs,eq_comm (a := k) (b := j)]

theorem proj_diag (x : Site L) (n : ℕ) :
    unitOp x n n = atSite x (fun k => if k = n then 1 else 0) := by
  apply on_ket; intro s
  by_cases h : s x = n
  · rw [unit_ket,ite_eq_left h,at_ket,ite_eq_left h,one_smul,← h,Function.update_eq_self]
  simp [unit_ket,h]

theorem unit_pos (x : Site L) (i j : ℕ) (h : 0 ≤ u) : 0 ≤ unitOp x i j u := by
  apply pos_ket _ h
  intro s; rw [unit_ket]; split; exact ket_nn _; exact le_rfl

theorem empty_iff (x : Site L) (u : Vec L) : EmptyAt x u ↔ b x u = 0 := by
  constructor
  · intro h
    have he : b x * slot x 0 = 0 := by
      apply on_ket; intro s
      rw [mul_apply_eq_comp,slot,unit_ket]
      split
      · exact b_empty x _ (by simp)
      exact map_zero _
    rw [← h,← mul_apply_eq_comp,he,LinearMap.zero_apply]
  intro h
  have hn : num x u = 0 := by
    rw [← cb,mul_apply_eq_comp,h,map_zero]
  unfold EmptyAt slot
  rw [proj_diag]
  ext s
  rw [atSite,diag_apply]
  by_cases hs : s x = 0
  · simp [hs]
  have hv := congrArg (fun w : Vec L => w s) hn
  simp only [num,atSite,diag_apply,Finsupp.zero_apply] at hv
  simp [hs,(mul_eq_zero.mp hv).resolve_left (by exact_mod_cast hs)]

theorem slot_IP (hv : EmptyAt x v) (i j : ℕ) (u : Vec L) :
    ip (slot x i u) (slot x j v) = if i = j then ip u v else 0 := by
  unfold slot
  rw [unit_dual,← mul_apply_eq_comp,unit_mul]
  unfold EmptyAt slot at hv
  by_cases h : i = j <;> simp [h,hv]

theorem site_unit (x : Site L) (f : ℕ → ℝ) (i j : ℕ) :
    atSite x f * unitOp x i j = f i • unitOp x i j := by
  apply on_ket; intro s
  by_cases h : s x = j <;> simp [mul_apply_eq_comp,unit_ket,h]

theorem unit_site (x : Site L) (f : ℕ → ℝ) (i j : ℕ) :
    unitOp x i j * atSite x f = f j • unitOp x i j := by
  apply on_ket; intro s
  by_cases h : s x = j <;> simp [mul_apply_eq_comp,unit_ket,h]

theorem b_slot (x : Site L) (i : ℕ) (u : Vec L) :
    b x (slot x i u) = amp i • slot x (i-1) u := by
  suffices b x * slot x i = amp i • slot x (i-1) by
    rw [← mul_apply_eq_comp,this,LinearMap.smul_apply]
  apply on_ket; intro s
  by_cases h : s x = 0 <;> by_cases hi : i = 0 <;>
    simp [mul_apply_eq_comp,slot,unit_ket,b,lower,h,hi]

theorem site_slot (x : Site L) (f : ℕ → ℝ) (i : ℕ) (u : Vec L) :
    atSite x f (slot x i u) = f i • slot x i u := by
  rw [← mul_apply_eq_comp,slot,site_unit,LinearMap.smul_apply]

theorem slot_rest (T : Rates L) (x : Site L) (i : ℕ) (u : Vec L) :
    rest T x (slot x i u) = slot x i (rest T x u) := by
  have h : rest T x * slot x i = slot x i * rest T x :=
    sub_eq_zero.mp (bracket_rest T x (fun _ => i) (fun k => if k = 0 then 1 else 0))
  exact DFunLike.congr_fun h u

theorem EmptyAt.resting (h : EmptyAt x u) (T : Rates L) : EmptyAt x (rest T x u) := by
  rw [EmptyAt,← slot_rest,h]

theorem EmptyAt.add (h : EmptyAt x u) (k : EmptyAt x v) : EmptyAt x (u+v) := by
  rw [EmptyAt,map_add,h,k]

theorem EmptyAt.smul (h : EmptyAt x u) (r : ℝ) : EmptyAt x (r • u) := by
  rw [EmptyAt,map_smul,h]

theorem slot_gate (h : y ≠ x) (f : ℕ → ℕ) (a : ℕ → ℝ) (i : ℕ) (u : Vec L) :
    gate y f a (slot x i u) = slot x i (gate y f a u) :=
  DFunLike.congr_fun (gate_comm h f (fun _ => i) a (fun k => if k = 0 then 1 else 0)).eq u

end Mott.Gas
