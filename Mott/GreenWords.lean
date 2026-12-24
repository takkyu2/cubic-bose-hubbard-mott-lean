module

public import Mott.Segments

/-! Expand a matrix product on finite rectangles of the three hopping strings before taking the regulator limits. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching Stream.Rules Filter Topology

theorem partial_words (g b ε : ℝ) (j : ℕ) (m k : Fock L N) :
    partialGreen L N g b ε j m k =
      ∑ l ∈ strings (Edge L) j, history g b ε k l m := by
  induction j generalizing m with
  | zero => simp [pg_zero,show strings (Edge L) 0 = ∅ from rfl]
  | succ j ih =>
    let _ : DecidableEq (Edge L) := fun i j => Classical.propDecidable (i = j)
    have hd : Set.PairwiseDisjoint (↑(univ : Finset (Edge L)))
        (fun e => (strings (Edge L) j).image (List.cons e)) := by
      intro e _ e' _ he
      apply disjoint_left.mpr
      intro l hl hl'
      obtain ⟨t,_,rfl⟩ := mem_image.mp hl
      obtain ⟨t',_,ht⟩ := mem_image.mp hl'
      exact he (List.cons.inj ht).1.symm
    rw [strings_succ,sum_insert (by simp),sum_biUnion hd,hist_nil,
      pg_succ,transferStep,of_apply,hop_sum,add_div,sum_div]
    congr 1
    refine sum_congr rfl fun e _ => ?_
    rw [sum_image (fun _ _ _ _ he => (List.cons.inj he).2),ih,mul_sum,sum_div]
    exact sum_congr rfl fun _ _ => rfl

theorem partial_eq (L N : ℕ) (g b ε : ℝ) (j : ℕ) :
    partialGreen L N g b ε j = ∑ l ∈ strings (Edge L) j, mono N g b ε l := by
  ext m k
  rw [partial_words,Matrix.sum_apply]; rfl

variable {M : ℕ}

def matrixTerm (g c b ε τ : ℝ) (U : Matrix (Fock L N) (Fock L M) ℝ)
    (V : Matrix (Fock L M) (Fock L N) ℝ) (t : Triple L) :=
  mono N g c ε t.1 * (U * (mono M g b τ t.2.1 * (V * mono N g c ε t.2.2)))

def rectangle (L j : ℕ) :=
  let T := strings (Edge L) j
  T ×ˢ T ×ˢ T

theorem three_words (g c b ε τ : ℝ) (U : Matrix (Fock L N) (Fock L M) ℝ)
    (V : Matrix (Fock L M) (Fock L N) ℝ) (j : ℕ) :
    partialGreen L N g c ε j * (U * partialGreen L M g b τ j * V) *
      partialGreen L N g c ε j =
    ∑ t ∈ rectangle L j, matrixTerm g c b ε τ U V t := by
  simp only [rectangle,sum_product,matrixTerm,partial_eq,Matrix.mul_assoc]
  rw [Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_sum]
  exact sum_congr rfl fun k _ => by simp only [Matrix.mul_sum]

def Converges {α β : Type} (A : ℕ → Matrix α β ℝ) (B : Matrix α β ℝ) :=
  ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (B i j))

theorem Converges.mul {α β γ : Type} [Fintype β]
    {A : ℕ → Matrix α β ℝ} {B : Matrix α β ℝ}
    {C : ℕ → Matrix β γ ℝ} {D : Matrix β γ ℝ}
    (ha : Converges A B) (hc : Converges C D) :
    Converges (fun j => A j * C j) (B * D) := by
  intro i k
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun j _ => (ha i j).mul (hc j k)

theorem Converges.const {α β : Type} (A : Matrix α β ℝ) : Converges (fun _ => A) A :=
  fun _ _ => tendsto_const_nhds

theorem converge {g b ε : ℝ} (hb : b ≤ E L N g) (hε : 0 < ε) :
    Converges (partialGreen L N g b ε) (resolvent L N g b ε) := partial_limit hb hε

end Mott.Bath
