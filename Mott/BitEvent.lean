module

public import Mott.Stripes
public import Mott.Table

/-! Every event subset occurs exactly once, and deleting an event is a fixed shift. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

def addr (S : Finset (Fin n)) := ∑ j ∈ S, 2^j.val

theorem single_bit (x i : ℕ) : lane 1 i x = (x.testBit i).toNat := by
  simp only [lane,Nat.testBit_eq_decide_div_mod_eq,pow_one]
  have he := Nat.mod_lt (x / 2^i) (by decide : 0 < 2)
  rcases (show ∀ t : ℕ, t < 2 → t = 0 ∨ t = 1 by omega) _ he with h|h <;> simp [h]

theorem addr_bit (S : Finset (Fin n)) (j : Fin n) :
    (addr S).testBit j.val = decide (j ∈ S) := by
  induction S using Finset.induction_on generalizing j with
  | empty => simp [addr]
  | @insert a S ha ih =>
    have he (k : ℕ) (hk : k < n) :
        lane 1 k (2^a.val) + lane 1 k (addr S) < 2^1 := by
      rw [single_bit,single_bit,Nat.testBit_two_pow,show (addr S).testBit k = _ from ih ⟨k,hk⟩]
      by_cases h : a.val = k
      · subst k; simp [ha]
      simp only [h,decide_false,Bool.toNat_false,zero_add]
      cases decide ((⟨k,hk⟩ : Fin n) ∈ S) <;> decide
    rw [show addr (insert a S) = 2^a.val + addr S from sum_insert ha]
    have h := lane_add he j.isLt
    rw [single_bit,single_bit,single_bit,Nat.testBit_two_pow,ih] at h
    apply (show ∀ x y : Bool, x.toNat = y.toNat → x = y by decide)
    by_cases hh : j = a
    · subst j
      simp [ha] at h ⊢
      exact h
    simpa [hh,show a.val ≠ j.val from fun he => hh (Fin.ext he).symm] using h

theorem addr_all (n : ℕ) : addr (univ : Finset (Fin n)) + 1 = 2^n := by
  have he : addr (univ : Finset (Fin n)) = ∑ i ∈ range n, 2^i := by
    rw [addr,sum_fin_eq_sum_range]
    exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
  rw [he]
  clear he
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ]; omega

theorem addr_lt (S : Finset (Fin n)) : addr S < 2^n := by
  rw [← addr_all]
  exact Nat.lt_succ_of_le (sum_le_sum_of_subset (subset_univ _))

def address (n : ℕ) (S : Finset (Fin n)) : Fin (2^n) := ⟨addr S,addr_lt S⟩

theorem address_bij (n : ℕ) : Function.Bijective (address n) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp⟩
  intro S T h
  ext j
  have he : addr S = addr T := congrArg Fin.val h
  simpa [addr_bit] using congrArg (fun a : ℕ => a.testBit j.val) he

theorem read_present (hw : 0 < w) (S : Finset (Fin n)) (j : Fin n) :
    lane w (addr S) (present w n j.val) = flag w (j ∈ S) := by
  rw [lane_present hw (addr_lt S) j.isLt,addr_bit]
  simp [flag]

theorem read_stripe (hw : 0 < w) (S : Finset (Fin n)) (j : Fin n) :
    lane w (addr S) (stripe w n j.val) = flag w (j ∉ S) := by
  rw [lane_stripe hw (addr_lt S) j.isLt,addr_bit]
  simp [flag]

theorem erase_shift {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S) (w x : ℕ) :
    lane w (addr S) (x <<< (w*2^j.val)) = lane w (addr (S.erase j)) x := by
  have he : 2^j.val + addr (S.erase j) = addr S := add_sum_erase _ (fun t : Fin n => (2:ℕ)^t.val) hj
  rw [lane_up,ite_eq_right (by omega),show addr S-2^j.val = addr (S.erase j) by omega]

end Mott.Walk.Lanes
