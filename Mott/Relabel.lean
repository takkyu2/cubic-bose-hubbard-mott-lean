module

public import Mott.Flux

/-! Transport a clock under simultaneous relabeling and a cut-dependent change of weights. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Kernel

variable {ι κ η : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
  [Fintype ι] [Fintype κ] [Fintype η]

namespace Clock

variable {A : Clock ι} {B : Clock κ} (e : ι ≃ κ)

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem map_full : univ.map e.toEmbedding = univ := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  simp

omit [Fintype ι] [Fintype κ] in
theorem map_pre (S : Finset ι) (i : ι) :
    (S.erase i).map e.toEmbedding = (S.map e.toEmbedding).erase (e i) := by
  ext j
  obtain ⟨k,rfl⟩ := e.surjective j
  simp

omit [DecidableEq ι] [DecidableEq κ] in
theorem map_full_iff (S : Finset ι) :
    S.map e.toEmbedding = univ ↔ S = univ := by
  constructor
  · intro h
    ext i
    simpa using (show e i ∈ S.map e.toEmbedding by rw [h]; exact mem_univ _)
  intro h; rw [h,map_full]

theorem conjugate (v : Finset ι → ℝ) (v0 : v ∅ = 1)
    (hr : ∀ S, A.rate S = B.rate (S.map e.toEmbedding))
    (he : ∀ S i, i ∉ S →
      A.edge S i * v S = B.edge (S.map e.toEmbedding) (e i) * v (insert i S))
    (S : Finset ι) :
    A.past S = B.past (S.map e.toEmbedding) * v S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h,v0]
    have hn : (S.map e.toEmbedding).Nonempty := Finset.Nonempty.map h
    have hd : A.price S = B.price (S.map e.toEmbedding) := by
      simp only [price,map_full_iff,hr]
    rw [A.past_step h,B.past_step hn,next,next,hd,div_mul_eq_mul_div]
    congr 1
    rw [incoming,incoming,sum_map,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have he' := he _ i (notMem_erase i S)
    rw [insert_erase hi,map_pre] at he'
    rw [ih _ (erase_ssubset hi),map_pre,mul_left_comm,he']
    simp only [Equiv.toEmbedding_apply]
    ring

theorem transport (v : Finset ι → ℝ) (v0 : v ∅ = 1) (v1 : v univ = 1)
    (hr : ∀ S, A.rate S = B.rate (S.map e.toEmbedding))
    (he : ∀ S i, i ∉ S →
      A.edge S i * v S = B.edge (S.map e.toEmbedding) (e i) * v (insert i S)) :
    A.value = B.value := by
  simpa [value,v1] using conjugate e v v0 hr he univ

theorem reverse_value [Nonempty ι] (C : Clock ι) : C.reverse.value = C.value := by
  rw [C.value_eq,future,compl_empty]; rfl

end Clock

end Mott.Kernel
