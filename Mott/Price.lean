module

public import Mott.ReflectPrice
public import Mott.BridgeDP

/-! Integer block prices from event-ordering witnesses, reused on reversed words and on refinements of the same equality pattern. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Plan

variable {a b c : Dir} {u v w : Word} {n m : ℕ}

/- The first fourteen increments can contain returns only in pairs of
indices of the same parity. The price may use a subset of equalities,
so no converse about the displacement of the walk is required. -/

def slot (i j : ℕ) := (i-1)^2/4 + j/2

theorem slot_fits : ∀ i j : Fin 15, j < i → j.val%2 = i.val%2 →
    slot i.val j.val < 49 := by decide +kernel

def tested (b i j : ℕ) : Prop :=
  j < i ∧ j%2 = i%2 ∧ b.testBit (slot i j)

def Matches (w : Word) (k b : ℕ) : Prop :=
  ∀ i j : Fin k, tested b i.val j.val → path k w i = path k w j

def Price (r : Rates) (g s k b q : ℕ) : Prop :=
  ∀ w : Word, k ≤ w.length + 1 → Matches w k b →
    cap (mass r (g/10000)) w k * s ≤ q

def flipAt (t : Bool) (i : Fin n) := if t then i.rev else i

def every {d : ℕ} (p : Fin d → Bool) : Bool :=
  Nat.rec (motive := fun k => (Fin k → Bool) → Bool) (fun _ => true)
    (fun k t f => t (fun i => f i.castSucc) && f (Fin.last k)) d p

theorem every_iff {d : ℕ} (p : Fin d → Bool) : every p ↔ ∀ i, p i := by
  induction d with
  | zero => simp [every]
  | succ d ih =>
    change (every (fun i : Fin d => p i.castSucc) && p (Fin.last d)) = true ↔ _
    rw [Bool.and_eq_true,ih]
    exact ⟨fun ⟨h,e⟩ i => Fin.lastCases e h i,fun h => ⟨fun _ => h _,h _⟩⟩

def tagged (f : Fin n → ℕ) (b : ℕ) (t : Bool) :=
  every fun i => every fun j =>
    if j < i ∧ f (flipAt t i) = f (flipAt t j) then
      decide (j.val%2 = i.val%2) && b.testBit (slot i.val j.val)
    else true

theorem tagged_rel {f : Fin n → ℕ} {b : ℕ} {t : Bool} (h : tagged f b t) :
    ∀ i j : Fin n, j < i → f (flipAt t i) = f (flipAt t j) →
    j.val%2 = i.val%2 ∧ b.testBit (slot i.val j.val) := by
  simp only [tagged,every_iff] at h
  intro i j hji he
  simpa only [ite_eq_left (And.intro hji he),Bool.and_eq_true,decide_eq_true_eq] using h i j

theorem tag_rel {f : Fin n → ℕ} {b : ℕ} {t : Bool} (h : tagged f b t)
    (hw : Matches w n b) (i j : Fin n) (he : f (flipAt t i) = f (flipAt t j)) :
    path n w i = path n w j := by
  have ht := tagged_rel h
  rcases lt_trichotomy i j with hl|hl|hl
  · exact (hw j i ⟨hl,ht _ _ hl he.symm⟩).symm
  · rw [hl]
  exact hw i j ⟨hl,ht _ _ hl he⟩

theorem tagged_bound {r : Rates} (hr : 0 < r.β) {f : Fin n → ℕ} {b : ℕ} {t : Bool}
    (h : tagged f b t) (hn : n ≤ w.length+1) (hw : Matches w n b) :
    integral r (path n w) ≤ integral r f := by
  cases t
  · exact integral_quotient hr (path_proper hn) (tag_rel h hw)
  rw [turn_integral hr (path_proper hn)]
  apply integral_quotient hr (turn_proper (path_proper hn))
  intro i j e
  exact tag_rel h hw i.rev j.rev (by simpa [flipAt] using e)

theorem cap_scaled {r : Rates} {G : ℝ} (hn : 1 ≤ n) (hw : n ≤ w.length+1) :
    cap (mass r G) w n = (36/G)^n * integral r (path n w) := by
  have hl : (w.take (n-1) ++ [0]).length = n := by
    simp only [List.length_append,List.length_take,List.length_singleton,
      min_eq_left (show n-1 ≤ w.length by omega)]
    omega
  have hp : path n (w.take (n-1) ++ [0]) = path n w := by
    funext i
    rw [path,path,List.take_append_of_le_length (by rw [List.length_take]; omega),List.take_take,
      min_eq_left (by omega)]
  rw [cap,mass,hl,scaled,hp]

def fullPrice (g s k q v : ℕ) :=
  360000^k * Lanes.total k v * s ≤ q * (g^k * scale)

def codeAt (k key : ℕ) (i : Fin k) := (key >>> (4*i.val)) % 16

def testPrice (r : Rates) (g s k b q key v : ℕ) (t : Bool) :=
  decide (1 ≤ k) && decide (0 < g) && decide (0 < r.β) &&
    tagged (codeAt k key) b t && Lanes.check r (codeAt k key) v &&
    decide (360000^k * Lanes.total k v * s ≤ q * (g^k * scale))

theorem money {g s q v : ℕ} (hg : 0 < g) (hp : fullPrice g s n q v) :
    (36/((g:ℝ)/10000))^n * (Lanes.total n v / (scale:ℝ)) * s ≤ q := by
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  have hs := scale_pos
  rw [div_div_eq_mul_div,show (36:ℝ)*10000=360000 by norm_num,div_pow,
    div_mul_div_comm,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact_mod_cast hp

theorem price_of_check {r : Rates} {g s k b q key v : ℕ} {t : Bool}
    (h : testPrice r g s k b q key v t) : Price r g s k b q := by
  simp only [testPrice,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hk,hg⟩,hr⟩,ht⟩,hc⟩,hp⟩ := h
  intro w hw hm
  rw [cap_scaled hk hw]
  refine le_trans ?_ (money (n := k) (v := v) hg hp)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left
    ((tagged_bound hr ht hw hm).trans (Lanes.stencil hc)) (by positivity)

def checkedPair (r : Rates) (g s k b d q key v : ℕ) :=
  testPrice r g s k b q key v false && tagged (codeAt k key) d true

theorem pair_price {r : Rates} {g s k b d q key v : ℕ}
    (h : checkedPair r g s k b d q key v) :
    Price r g s k b q ∧ Price r g s k d q := by
  obtain ⟨hf,ht⟩ := Bool.and_eq_true _ _ |>.mp h
  refine ⟨price_of_check hf,price_of_check (key := key) (v := v) (t := true) ?_⟩
  simp only [testPrice,Bool.and_eq_true] at hf ⊢
  exact ⟨⟨⟨hf.1.1.1,ht⟩,hf.1.2⟩,hf.2⟩

end Mott.Walk.Plan
