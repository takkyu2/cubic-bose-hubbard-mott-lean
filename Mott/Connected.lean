module

public import Mott.Block

/-! Every parity component is connected via the configuration where all labels meet. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

variable {ι : Type} [DecidableEq ι]

theorem pair_closed (P : Finset ι → Prop)
    (hc : ∀ s, P s → ∀ i j, P (both i j s)) (s t : Finset ι) (hs : P s)
    (hp : parity s = parity t) : P t := by
  cases isEmpty_or_nonempty ι with
  | inl h => rwa [show t = s by exact Subsingleton.elim _ _]
  | inr h =>
    let k := Classical.choice h
    have hb (u : Finset ι) (i j : ι) : P (both i j u) ↔ P u :=
      ⟨fun hh => by simpa only [both_both] using hc _ hh i j,fun hh => hc _ hh i j⟩
    let Q := fun b : ℝ => if b = 1 then P ∅ else P (flip k ∅)
    have ha (u : Finset ι) : (P u ↔ Q (parity u)) ∧ (P (flip k u) ↔ Q (-parity u)) := by
      induction u using Finset.induction_on with
      | empty => norm_num [Q,parity]
      | @insert i u hi ih =>
        rw [parity_insert hi,neg_neg,show insert i u = flip i u by simp [flip,hi]]
        constructor
        · rw [← ih.2,← hb (flip k u) k i,both,flip_flip]
        · exact (hb u i k).trans ih.1
    exact (ha t).1.mpr (hp ▸ (ha s).1.mp hs)

theorem block_connects (L M : ℕ) (p : ℝ) (hg : 0 < g) :
    Connects (block L M p g) := by
  intro e f hf he a ha
  have hz (x : Part L M p) (hx : f x = 0) : turns f x = 0 ∧ hops f x = 0 := by
    have h := congrFun he x
    rw [block_eq,Pi.smul_apply,smul_eq_mul,hx,mul_zero,mul_zero] at h
    have h1 := (add_eq_zero_iff_of_nonneg
      (mul_nonneg (by positivity : 0 ≤ g/4) (turns_nn hf x)) (hops_nn hf x)).mp
      (by linarith only [h])
    exact ⟨(mul_eq_zero.mp h1.1).resolve_left (by positivity),h1.2⟩
  have hall (s : {s : Mask M // parity s = p}) (X : Labels L M) (hX : f (X,s) = 0) :
      ∀ Y, f (Y,s) = 0 := by
    apply reach_closed (fun Z => f (Z,s) = 0) X hX
    intro Y hY i j
    let b : Part L M p := (Y,s)
    have h := (hz b hY).2
    have h1 := (sum_eq_zero_iff_of_nonneg (fun j _ => sum_nonneg fun i _ =>
      add_nonneg (hf (move i j b)) (hf ((move i j).symm b)))).mp h j (mem_univ _)
    have h2 := (sum_eq_zero_iff_of_nonneg (fun i _ =>
      add_nonneg (hf (move i j b)) (hf ((move i j).symm b)))).mp h1 i (mem_univ _)
    exact ((add_eq_zero_iff_of_nonneg (hf _) (hf _)).mp h2).1
  let P := fun s : Mask M => ∀ hs : parity s = p, f (0,⟨s,hs⟩) = 0
  have hP (s) (h : P s) (i j : Fin M) : P (both i j s) := by
    by_cases hij : i = j
    · subst j; simpa only [both,flip_flip] using h
    intro hs
    let b : Part L M p := (0,⟨s,(parity_both i j s).symm.trans hs⟩)
    have h0 := (hz b (h b.2.property)).1
    have h1 := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (collision_nn b.1 i j) (hf (twistPair i j b)))).mp h0 i (mem_univ _)
    have h2 := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (collision_nn b.1 i j) (hf (twistPair i j b)))).mp h1 j (mem_univ _)
    rw [show collision b.1 i j = 1 by simp [collision,b,hij],one_mul] at h2
    exact h2
  funext y
  have h0 : P a.2 := fun _ => hall _ _ ha 0
  have hy := pair_closed P hP a.2 y.2 h0 (a.2.property.trans y.2.property.symm)
  exact hall y.2 0 (hy y.2.property) y.1

theorem block_pf (L M : ℕ) {p : ℝ} (hp : ∃ s : Mask M, parity s = p) (hg : 0 < g) :
    ∃ (e : ℝ) (f : Part L M p → ℝ), (∀ j, 0 < f j) ∧ block L M p g f = e • f ∧
    ∀ (a : ℝ) u, u ≠ 0 → block L M p g u = a • u →
      e ≤ a ∧ (a = e → ∃ c : ℝ, u = c • f) := by
  obtain ⟨s,hs⟩ := hp
  let _ : Nonempty (Part L M p) := ⟨(0,⟨s,hs⟩)⟩
  exact pf (block_symm _ _ _ _) (block_at_zero _ _ _ hg.le) (block_connects _ _ _ hg)

end Mott.Rep
