module

public import Mott.Defer

/-! Verified lists of admissible prices checked in parallel on a radix-six block. -/

@[expose] public section
noncomputable section

open Classical Finset Mott.Walk.Lanes Mott.Walk.Plan.Envelope

namespace Mott.Walk.Plan.Grid

variable {a b d : Dir} {p u v w : Word} {n m i j k x y g s : ℕ} {r : Rates} {G : ℝ}

variable {a b q z : ℕ} {l : List (ℕ × ℕ)}

/-- Multiple existential decisions may cover the same spatial word. -/
def Offer (r : Rates) (g s k b q : ℕ) :=
  Price r g s k b q ∧ b < 2^63 ∧ 0 < q ∧ q < 2^32

theorem offered {key v : ℕ}
    (h : checkedPair r g s k b a q key v && decide (b < 2^63 ∧ a < 2^63 ∧ 0 < q ∧ q < 2^32)) :
    Offer r g s k b q ∧ Offer r g s k a q := by
  obtain ⟨hh,hc⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨hp,hr⟩ := pair_price hh
  obtain ⟨hb,ha,hq⟩ := of_decide_eq_true hc
  exact ⟨⟨hp,hb,hq⟩,hr,ha,hq⟩

def Menu (r : Rates) (g s k : ℕ) (l : List (ℕ × ℕ)) :=
  ∀ t ∈ l, Offer r g s k t.1 t.2

theorem empty (r : Rates) (g s k : ℕ) : Menu r g s k [] := by simp [Menu]

theorem add (a : Offer r g s k b q) (h : Menu r g s k l) :
    Menu r g s k ((b,q)::l) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|he
  · exact a
  exact h t he

def scan (p : Word) (m s x y : ℕ) : List (ℕ × ℕ) → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 fun t _ z => ok p m s t.1 t.2 x y ||| z

theorem shop (hn : p.length+m = n+1) (hm : n+1 < 15)
    (hk : 1 ≤ k) (hk' : k ≤ n+2) (hs : 0 < s) (hs' : s < 2^32)
    (hx : small m x) (hy : small m y)
    (h : After (run r (g/10000) n i) p m k y)
    (ht : Menu r g s k l) :
    Covered (run r (g/10000) n i) p m x (scan p m s x y l) := by
  induction l with
  | nil =>
    intro w hw he
    change high _ 0 = _ at he
    simp [high] at he
  | cons t l ih =>
    obtain ⟨b,q⟩ := t
    refine Covered.union (u := ok _ _ _ _ _ _ _) ?_
      (ih (fun t ht' => ht t (List.mem_cons_of_mem _ ht')))
    obtain ⟨hp,hb,hq,hq'⟩ := ht (b,q) (List.mem_cons_self)
    intro w hw he
    obtain ⟨ha,hc⟩ := pass (k := k) hw (by omega) (by omega) hb hx hy hs' hq' he
    have hu : (p++w).length = n+1 := by simp [hw,hn]
    have hv := h w hw
    have ht : 0 < lane 64 (index w) y := (pos _ _ _ _ _).trans_le hv
    refine row hu hk hk' hs ?_ (hp _ (by omega) ha) hv hc
    exact Nat.pos_of_mul_pos_left ((Nat.mul_pos hq ht).trans_le hc)

end Mott.Walk.Plan.Grid
