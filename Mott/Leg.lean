module

public import Mott.Events
public import Mott.Switch

/-! Monotonicity of a marked vertical endpoint before collecting both square roots. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

/-- Only the second and higher crossings of a site feel the onset discount. -/
def load (r : Rates) (m : ℕ) : ℝ :=
  if m ≤ 1 then 1 else (r.β:ℝ)/10000 * height m

def leg (r : Rates) (m : ℕ) := Real.sqrt (load r m)
def rebate (r : Rates) (m : ℕ) (b : Bool) : ℝ := mark r m b / (10000:ℝ)
def endFactor (r : Rates) (m : ℕ) (b : Bool) := leg r m * rebate r m b

theorem load_nn (r : Rates) (m : ℕ) : 0 ≤ load r m := by
  rw [load]
  split
  · norm_num
  · exact mul_nonneg (by positivity) (height_pos (by omega)).le

theorem load_square (r : Rates) (m : ℕ) : leg r m ^ 2 = load r m :=
  Real.sq_sqrt (load_nn _ _)

theorem leg_nn (r : Rates) (m : ℕ) : 0 ≤ leg r m := Real.sqrt_nonneg _

theorem leg_pos {r : Rates} (h : 0 < r.β) (m : ℕ) : 0 < leg r m := by
  apply Real.sqrt_pos.mpr
  rw [load]
  split
  · norm_num
  · exact mul_pos (by positivity) (height_pos (by omega))

def selectedMark (r : Rates) (m : ℕ) : ℝ :=
  if r.β = 9844 then heldMark m else saving m

theorem selected_bounds (r : Rates) (m : ℕ) : 0 < selectedMark r m ∧ selectedMark r m ≤ 1 := by
  unfold selectedMark; split
  · exact held_bounds m
  exact saving_bounds m

theorem selected_monotone (r : Rates) {k m : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) :
    height k * (selectedMark r k)^2 ≤ height m * (selectedMark r m)^2 := by
  unfold selectedMark; split
  · exact held_monotone hm hk
  exact mark_monotone hm hk

theorem rebate_eq (r : Rates) (m : ℕ) (b : Bool) :
    rebate r m b = if r.marked && b then selectedMark r m else 1 := by
  unfold rebate mark selectedMark heldMark saving
  split_ifs <;> norm_num

theorem rebate_bounds (r : Rates) (m : ℕ) (b : Bool) :
    0 ≤ rebate r m b ∧ rebate r m b ≤ 1 := by
  rw [rebate_eq]
  split
  · exact ⟨(selected_bounds r m).1.le,(selected_bounds r m).2⟩
  norm_num

theorem endFactor_nn (r : Rates) (m : ℕ) (b : Bool) : 0 ≤ endFactor r m b :=
  mul_nonneg (leg_nn _ _) (rebate_bounds _ _ _).1

theorem load_anti (r : Rates) {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) :
    load r k ≤ load r m := by
  have hb : (r.β:ℝ) / 10000 ≤ 1 := by
    rw [div_le_iff₀ (by norm_num),one_mul]; exact_mod_cast r.onset
  by_cases he : m = 1
  · subst m
    rw [load,load,ite_eq_left (by decide : (1:ℕ) ≤ 1)]
    split
    · exact le_rfl
    have h := height_anti (by decide : 0 < 1) hk
    rw [show height 1 = 1 by norm_num [height]] at h
    exact (mul_le_of_le_one_left (height_pos hk).le hb).trans h
  simp only [load,ite_eq_right (show ¬m ≤ 1 by omega),ite_eq_right (show ¬k ≤ 1 by omega)]
  exact mul_le_mul_of_nonneg_left (height_anti hm hk) (by positivity)

theorem endFactor_anti (r : Rates) {m k : ℕ} {b c : Bool}
    (hm : 1 ≤ m) (hk : m ≤ k) (ht : b → c) (hb : b → 2 ≤ m) :
    endFactor r k c ≤ endFactor r m b := by
  apply le_of_sq_le_sq _ (endFactor_nn _ _ _)
  rw [endFactor,endFactor,mul_pow,mul_pow,load_square,load_square]
  by_cases he : r.marked && b
  · obtain ⟨hr,hb'⟩ := Bool.and_eq_true _ _ |>.mp he
    have hm' := hb hb'
    simp only [rebate_eq,hr,hb',ht hb',Bool.and_self,ite_true,load,
      ite_eq_right (show ¬m ≤ 1 by omega),ite_eq_right (show ¬k ≤ 1 by omega),mul_assoc]
    exact mul_le_mul_of_nonneg_left (selected_monotone r hm' hk) (by positivity)
  have hl : rebate r k c ^ 2 ≤ 1 := pow_le_one₀ (rebate_bounds _ _ _).1 (rebate_bounds _ _ _).2
  rw [rebate_eq r m b,ite_eq_right he,one_pow,mul_one]
  exact (mul_le_of_le_one_right (load_nn _ _) hl).trans (load_anti r hm hk)

variable {C : Type} [DecidableEq C] {n : ℕ}

def startFlag (x : Fin n → C) (S : Done n) (i : Fin n) :=
  decide (∃ j ∈ group x S i, i < j)
def endFlag (x : Fin n → C) (S : Done n) (i : Fin n) :=
  decide (∃ j ∈ group x S i, j < i)

def departure (S : Done n) (j : Event n) :=
  (univ : Finset (Fin n)).filter fun i => i.castSucc = j ∧ i.succ ∉ S
def arrival (S : Done n) (j : Event n) :=
  (univ : Finset (Fin n)).filter fun i => i.succ = j ∧ i.castSucc ∈ S

@[simp] theorem mem_departure (S : Done n) (j : Event n) (i : Fin n) :
    i ∈ departure S j ↔ i.castSucc = j ∧ i.succ ∉ S := by simp [departure]

@[simp] theorem mem_arrival (S : Done n) (j : Event n) (i : Fin n) :
    i ∈ arrival S j ↔ i.succ = j ∧ i.castSucc ∈ S := by simp [arrival]

theorem dep_one {S : Done n} {j : Event n} {i : Fin n} (hi : i ∈ departure S j) :
    departure S j = {i} := by
  obtain ⟨rfl,h⟩ := (mem_departure _ _ _).mp hi
  ext a; simp; grind

theorem arr_one {S : Done n} {j : Event n} {i : Fin n} (hi : i ∈ arrival S j) :
    arrival S j = {i} := by
  obtain ⟨rfl,h⟩ := (mem_arrival _ _ _).mp hi
  ext a; simp; grind

def launch (r : Rates) (x : Fin n → C) (S : Done n) (i : Fin n) :=
  2 * endFactor r (group x S i).card (startFlag x S i)
def land (r : Rates) (x : Fin n → C) (S : Done n) (i : Fin n) :=
  endFactor r ((group x S i).card+1) (endFlag x S i)

def splitFactor (r : Rates) (x : Fin n → C) (S : Done n) (j : Event n) :=
  if allowed x S then
    (∏ i ∈ departure S j, launch r x S i) * ∏ i ∈ arrival S j, land r x S i
  else 0

theorem launch_nn (r : Rates) (x : Fin n → C) (S : Done n) (i : Fin n) :
    0 ≤ launch r x S i := mul_nonneg (by norm_num) (endFactor_nn _ _ _)

theorem land_nn (r : Rates) (x : Fin n → C) (S : Done n) (i : Fin n) :
    0 ≤ land r x S i := endFactor_nn _ _ _

theorem splitFactor_nn (r : Rates) (x : Fin n → C) (S : Done n) (j : Event n) :
    0 ≤ splitFactor r x S j := by
  unfold splitFactor
  split
  · exact mul_nonneg (prod_nonneg fun _ _ => launch_nn _ _ _ _)
      (prod_nonneg fun _ _ => land_nn _ _ _ _)
  exact le_rfl

def balancedEvents (r : Rates) (x : Fin n → C) : Kernel.Clock (Event n) where
  rate := cutRate r x
  edge S i := splitFactor r x (insert i S) i
  empty := cutRate_empty _ _
  full := cutRate_full _ _
  positive := cutRate_pos _ _
  nonneg _ _ := splitFactor_nn _ _ _ _

theorem rise_eq (r : Rates) (x : Fin n → C) (S : Done n) (i : Fin n) (hi : i ∈ up S) :
    timesR 1 (rise r x S i) = launch r x S i * leg r (group x S i).card := by
  rw [launch,endFactor,mul_right_comm _ _ (leg _ _),mul_assoc 2,← mul_assoc (leg _ _),← sq,load_square]
  by_cases h : (group x S i).card ≤ 1
  · have hf : startFlag x S i = false := decide_eq_false (fun hm =>
      (not_le.mpr (start_multiple hi hm)) h)
    norm_num [timesR,rise,h,load,hf,rebate,mark]
  simp only [timesR,rise,load,ite_eq_right h,startMark,startFlag,height,rebate,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

end Mott.Walk
