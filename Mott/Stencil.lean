module

public import Mott.StartMasks

/-! One boolean test for all event-ordering inequalities, excluding only the full-state terminal sum. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

variable {C : Type} [DecidableEq C] {r : Rates} {s : Fin n → C} {v : ℕ}

def proper (w n : ℕ) := unite fun j : Event n => stripe w (n+1) j.val

theorem proper_ok (hw : 0 < w) (n : ℕ) :
    Valid w (proper w n) (fun S : Done n => S ≠ univ) := by
  intro S
  refine (shows_unite (fun j : Event n =>
    Shows.of_flag (read_stripe hw S j))).iff ?_
  simp [Finset.eq_univ_iff_forall]

def numerator (r : Rates) (s : Fin n → C) (v : ℕ) :=
  acc (flow r s v) &&& (accept width s &&& proper width n)

def required (r : Rates) (s : Fin n → C) (v : ℕ) (S : Done n) :=
  if allowed s S ∧ S ≠ univ then ∑ j, due r s v j S else 0

theorem Sized.sum_bound (h : Sized n r v) (s : Fin n → C) (S : Done n) :
    (∑ j, due r s v j S) < 2^(width-1) := by
  have ht (j : Event n) : due r s v j S ≤ (16*den)*(10000*rangeMax) :=
    Nat.mul_le_mul (begin_limit h.len r s S j)
      (Nat.mul_le_mul (end_limit r s S j) (h.prev j S))
  refine lt_of_le_of_lt (sum_le_card_nsmul _ _ _ (fun j _ => ht j)) ?_
  rw [card_univ,Fintype.card_fin,smul_eq_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.succ_le_succ h.len)) (by decide)

theorem Sized.read_num (h : Sized n r v) (s : Fin n → C) :
    Read width (numerator r s v) (required r s v) := by
  have ha : Valid width (accept width s) (fun S => allowed s S = true) :=
    fun S => shows_accept width_pos s S
  have hb := Read.sum (h.flow_ok s) (fun S => lt_of_lt_of_le (h.sum_bound s S) (by decide))
  exact (ha.and (proper_ok width_pos n)).select hb

def check (r : Rates) (s : Fin n → C) (v : ℕ) :=
  decide (n ≤ 15) && decide (r.γ ≤ 10000) && fit width (2^(n+1)) 47 v &&
  decide (scale ≤ v % 2^width) &&
  covers width (2^(n+1)) (denominator r s v) (numerator r s v)

structure Checked (r : Rates) (s : Fin n → C) (v : ℕ) : Prop extends Sized n r v where
  origin : scale ≤ col width v (∅ : Done n)
  price : ∀ S, required r s v S ≤ den*6*(rate r s S*col width v S)

theorem checked (h : check r s v) : Checked r s v := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl,hp⟩,hf⟩,h0⟩,hc⟩ := h
  have hs : Sized n r v := ⟨hl,hp,hf⟩
  refine ⟨hs,by simpa [col,lane,addr] using h0,?_⟩
  refine (hs.read_den s).covers (hs.read_num s) width_pos ?_ hc
  intro S
  unfold required
  split
  · exact hs.sum_bound s S
  decide

def total (n v : ℕ) :=
  acc fun j : Event n => (v >>> (width * ((2^(n+1)-1)-2^j.val))) % 2^width

theorem total_eq (n v : ℕ) :
    total n v = ∑ j : Event n, col width v (univ.erase j) := by
  rw [total,acc_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : 2^j.val + addr (univ.erase j) = addr (univ : Done n) :=
    add_sum_erase _ (fun i : Event n => (2:ℕ)^i.val) (mem_univ j)
  have hh := addr_all (n+1)
  rw [col,lane_right,show (2^(n+1)-1)-2^j.val = addr (univ.erase j) by omega]

end Mott.Walk.Lanes
