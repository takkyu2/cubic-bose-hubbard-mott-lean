module

public import Mott.Register

/-! Select the exact height and mark at each endpoint, stopping the lookup at the observed site frequency. -/

@[expose] public section
section

open Classical Finset

namespace Mott.Walk.Lanes

variable {n w i j x y z a b : ℕ}

variable {C : Type} [DecidableEq C] {r : Rates} {s : Fin n → C} {v : ℕ}

def freq (s : Fin n → C) (i : Fin n) := acc fun j => if s j = s i then 1 else 0

def multiplicity (s : Fin n → C) (i : Fin n) :=
  timesCount (fun j => if s j = s i then upMask width j else 0) (ones width (2^(n+1)))

theorem acc_sum {k : ℕ} (f : Fin k → ℕ) : acc f = ∑ j, f j := by
  induction k with
  | zero => simp [acc]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc,← ih]
    rfl

theorem freq_eq (s : Fin n → C) (i : Fin n) :
    freq s i = (univ.filter fun j => s j = s i).card := by
  rw [freq,acc_sum,← sum_filter]; simp

theorem freq_le (s : Fin n → C) (i : Fin n) : freq s i ≤ n := by
  rw [freq_eq]; exact count_le _

theorem group_le (s : Fin n → C) (S : Done n) (i : Fin n) :
    (group s S i).card ≤ freq s i := by
  rw [freq_eq]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

theorem multiplicity_read (hn : n ≤ 15) (s : Fin n → C) (i : Fin n) :
    Read width (multiplicity s i) (fun S => (group s S i).card) := by
  have ho : Read width (ones width (2^(n+1))) (fun _ : Done n => 1) :=
    fun S => lane_ones width_pos (addr_lt S)
  have h (j : Fin n) : Valid width (if s j = s i then upMask width j else 0)
      (fun S => j ∈ group s S i) := by
    intro S
    exact (Shows.guard _ (shows_up width_pos S j)).iff (by simp [group,and_comm])
  refine (read_count h ho ?_).congr (by simp)
  intro S
  rw [mul_one]
  exact lt_of_le_of_lt ((count_le _).trans hn) (by decide)

def selected (tag a b x : ℕ) := if a = b then a*x else mux tag (a*x) (b*x)

theorem selected_ok {P : Done n → Prop} [DecidablePred P] {f : Done n → ℕ}
    (ht : Valid width z P) (h : Read width x f)
    (ha : ∀ S, a*f S < 2^width) (hb : ∀ S, b*f S < 2^width) :
    Read width (selected z a b x) (fun S => (if P S then a else b) * f S) := by
  rw [selected]
  split
  · next e => subst b; simpa using h.scale ha
  exact (ht.mux (h.scale ha) (h.scale hb)).congr (by simp [ite_mul])

def grouped (s : Fin n → C) (i : Fin n) (tag x : ℕ) (price : ℕ → Bool → ℕ) :=
  byCount n (multiplicity s i)
    (fun k => selected tag (price k true) (price k false) x) (freq s i)

theorem grouped_ok {P : Done n → Prop} [DecidablePred P] {f : Done n → ℕ}
    {price : ℕ → Bool → ℕ} {i : Fin n}
    (hn : n ≤ 15) (ht : Valid width z P) (h : Read width x f)
    (hp : ∀ k ≤ 15, ∀ b S, price k b * f S < 2^width) :
    Read width (grouped s i z x price)
      (fun S => price (group s S i).card (decide (P S)) * f S) := by
  have hf := (freq_le s i).trans hn
  have hh (k) (hk : k ≤ freq s i) := selected_ok ht h
    (hp k (hk.trans hf) true) (hp k (hk.trans hf) false)
  apply (byCount_ok (multiplicity_read hn s i)
    (fun S => (count_le _).trans hn) hf hh).congr
  intro S
  rw [min_eq_right (group_le s S i)]
  by_cases hs : P S <;> simp [hs]

end Mott.Walk.Lanes
