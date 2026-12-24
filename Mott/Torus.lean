module

public import Mott.Universal
public import Mott.Mono

/-! Domination by labeled walks in the covering cubic lattice. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

open Kernel

variable {C D : Type} [DecidableEq C] [DecidableEq D] {n : ℕ}

def quotientPart {x : Fin n → C} {y : Fin n → D}
    (h : ∀ i j, y i = y j → x i = x j) : Part x y where
  seg := Function.Embedding.refl _
  time := Function.Embedding.refl _
  mono := fun _ _ e => e
  left _ := rfl
  right _ := rfl
  same := h

omit [DecidableEq C] [DecidableEq D] in
theorem quotientPart_pull {x : Fin n → C} {y : Fin n → D}
    (h : ∀ i j, y i = y j → x i = x j) (S : Done n) :
    pull (quotientPart h).time S = S := by
  ext i; rw [mem_pull]; rfl

/-- Adding coincidences can only decrease the balanced weight, including
for a start or end whose marked status changes. -/
theorem integral_quotient {x : Fin n → C} {y : Fin n → D}
    {r : Rates} (hr : 0 < r.β) (hx : Proper x)
    (h : ∀ i j, y i = y j → x i = x j) : integral r x ≤ integral r y := by
  let J := quotientPart h
  rw [← balanced_integral hr hx,← balanced_integral hr (J.proper hx)]
  apply Clock.value_le
  · intro S
    have hs : rate r y S ≤ rate r x S := by
      simp only [sum_localRate]
      apply sum_le_sum
      intro i _
      have he := (quotientPart h).localRate_le r S i
      rw [quotientPart_pull] at he
      exact he
    change cutRate r y S ≤ cutRate r x S
    rw [cutRate,cutRate]
    gcongr
  intro S i _
  let T := insert i S
  change splitFactor r x T i ≤ splitFactor r y T i
  by_cases ht : allowed x T
  · have he := (quotientPart h).product r T i (mem_insert_self _ _) ht
    rw [quotientPart_pull] at he
    rw [prod_localFactor r x _ _ ht]
    exact he
  rw [splitFactor,ite_eq_right ht]
  exact splitFactor_nn _ _ _ _

def wrap (L : ℕ) (a : Point) : Fin 3 → ZMod (L+2) := fun j => (a j : ZMod (L+2))

theorem wrap_add (L : ℕ) (a b : Point) : wrap L (a+b) = wrap L a + wrap L b := by
  ext; simp [wrap]

theorem wrap_step (L : ℕ) (d : Dir) : wrap L (step d) ≠ 0 := by
  intro h
  have h' := congrFun h (axis d)
  simp only [wrap,step,Pi.single_eq_same,sign,Pi.zero_apply] at h'
  let _ : Fact (1 < L+2) := ⟨by omega⟩
  split at h' <;> simp at h'

theorem torus_proper (L : ℕ) {w : Word} (hn : n ≤ w.length+1) :
    Proper (wrap L ∘ path n w) := by
  intro i j hij e
  rw [Function.comp_apply,Function.comp_apply,path_next hn i j hij,wrap_add] at e
  exact wrap_step L _ ((add_left_cancel ((add_zero _).trans e)).symm)

/-- L indexes side L+2. Directions remain labeled even for the double edges at side 2. -/
theorem torus_integral (L : ℕ) {r : Rates} (hr : 0 < r.β)
    {w : Word} (hn : n ≤ w.length+1) :
    integral r (wrap L ∘ path n w) ≤ integral r (path n w) :=
  integral_quotient hr (torus_proper L hn) (fun _ _ e => congrArg (wrap L) e)

end Mott.Walk
