module

public import Mott.Book

/-! Reduce every local test, including the following credit, to canonical representatives. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Plan

variable {a b c : Dir} {u v w : Word} {n m : ℕ}

namespace Book

variable {B : Book} {lo hi : ℝ} {r : Rates} {G : ℝ}

def lift (B : Book) : Book :=
  ⟨B.V ∘ norm,B.k ∘ norm,B.q ∘ norm,B.d ∘ norm⟩

theorem liftLetter {α : Type} (f : Word → α) (g : Frame) (w : Word) :
    (f ∘ norm) (g.act w) = (f ∘ norm) w := by simp

theorem base_act (B : Book) (f : Frame) (w : Word) (n : ℕ) :
    B.lift.base n (f.act w) = B.lift.base n w := by
  have h₁ : (f.act w).take n = f.act (w.take n) := List.map_take.symm
  have h₂ (k) : (f.act w).drop k = f.act (w.drop k) := List.map_drop.symm
  simp only [base,lift,h₁,h₂,liftLetter]

theorem ext_act (B : Book) (f : Frame) (w : Word) (n : ℕ) :
    B.lift.ext n (f.act w) = B.lift.ext n w := by
  rw [ext,ext,base_act]
  simp [lift]

theorem next_act (B : Book) (f : Frame) (w : Word) (n : ℕ) :
    B.lift.next n (f.act w) = B.lift.next n w := by
  have h₁ : (f.act w).take n = f.act (w.take n) := List.map_take.symm
  have h₂ (k) : (f.act w).drop k = f.act (w.drop k) := List.map_drop.symm
  have h₃ : B.lift.k (f.act (w.take n)) = B.lift.k (w.take n) := liftLetter _ _ _
  simp only [next,h₁,h₂,h₃,ext_act]
  simp [lift]

theorem alt_act (B : Book) (f : Frame) (w : Word) (n : ℕ) :
    B.lift.alt (mass r G) n (f.act w) = B.lift.alt (mass r G) n w := by
  rw [alt,alt,f.cap_eq]

/-- Tests on one representative of each orbit. The extension averages
count each label, including multiple copies of the same child. -/
structure Reduced (B : Book) (r : Rates) (G : ℝ) (n : ℕ) (lo hi : ℝ) : Prop where
  pos : 0 < lo
  avgV : ∀ w : Word, Canon w → w.length < n →
    avg (fun a => B.V (w++[clip (used w) a])) ≤ B.V w
  block : ∀ w ∈ cone n [], 1 ≤ B.k w ∧ B.k w ≤ n+1 ∧ cap (mass r G) w (B.k w) ≤ B.q w
  budget : ∀ w ∈ cone n [],
    B.q w * B.V (norm (w.drop (B.k w))) -
      (∑ a, B.d (w++[clip (used w) a]))/36 ≤ B.V w
  bounds : ∀ u ∈ cone (n+1) [], lo ≤ B.lift.ext n u ∧ B.lift.ext n u ≤ hi
  credit : ∀ u ∈ cone (n+1) [], 0 ≤ B.d u ∧
    (0 < B.d u → ∃ a, B.d u + B.lift.alt (mass r G) n (u++[a]) ≤ B.lift.next n (u++[a]))

theorem mem_norm (hw : w.length = n) : norm w ∈ cone n [] :=
  (root_mem _).2 ⟨canon_norm w,by simpa⟩

theorem Reduced.good (h : B.Reduced r G n lo hi) : B.lift.Good (mass r G) n lo hi where
  pos := h.pos
  avgV w hw := by
    simp only [lift,Function.comp_apply,avg_clip]
    exact h.avgV _ (canon_norm _) (by simpa)
  block w hw := by
    obtain ⟨h1,h2,h3⟩ := h.block _ (mem_norm hw)
    rw [show cap (mass r G) (norm w) (B.k (norm w)) = _ from
      (align w).cap_eq r G w (B.k (norm w))] at h3
    exact ⟨h1,h2,h3⟩
  budget w hw := by
    have he := h.budget _ (mem_norm hw)
    rw [drop_norm] at he
    have hh : (∑ a, B.d (norm (w++[a]))) =
        ∑ a, B.d (norm w++[clip (used (norm w)) a]) := by
      have h' := avg_clip B.d w
      unfold avg at h'
      linarith only [h']
    simp only [lift,Function.comp_apply,hh]
    exact he
  bounds u hu := by
    have he := h.bounds _ (mem_norm hu)
    rw [show B.lift.ext n (norm u) = _ from B.ext_act (align u) u n] at he
    exact he
  credit u hu := by
    obtain ⟨hd,hc⟩ := h.credit _ (mem_norm hu)
    refine ⟨hd,fun hp => ?_⟩
    obtain ⟨a,ha⟩ := hc hp
    obtain ⟨b,rfl⟩ := (align u).letter.surjective a
    have he : norm u ++ [(align u).letter b] = (align u).act (u++[b]) := by
      rw [Frame.act_append,Frame.act_one]; rfl
    rw [he,alt_act,next_act] at ha
    exact ⟨b,ha⟩

end Book

end Mott.Walk.Plan
