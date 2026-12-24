module

public import Mott.Excited
public import Mott.Plateau

/-! Exact neutral comparison, strict convexity and the finite-volume plateau at every positive repulsion. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

theorem mode_gt (g : ℝ) {i : Fock L N} (hi : i ≠ ground L N g) :
    E L N g < energies L N g i := by
  refine (E_le _ _ _ _).lt_of_ne fun he => hi ?_
  exact min_unique (fun k => he ▸ E_le L N g k) (ground_le _ _ _)

theorem excited_exists (L N : ℕ) (hN : 0 < N) (g : ℝ) :
    ∃ i : Fock L N, E L N g < energies L N g i := by
  let x := step L 0
  have hx : x ≠ 0 := step_ne_zero _ _
  let a : Fock L N := pack (fun _ => 0)
  let b : Fock L N := pack (fun _ => x)
  have hab : a ≠ b := by
    intro h
    obtain ⟨σ,hσ⟩ := (pack_eq_iff _ _).mp h
    exact hx (congrFun hσ ⟨0,hN⟩)
  by_cases ha : a = ground L N g
  · exact ⟨b,mode_gt g (by rw [← ha]; exact hab.symm)⟩
  exact ⟨a,mode_gt g ha⟩

theorem neutral_attained (L : ℕ) (g : ℝ) :
    ∃ i, E L (sites L) g < energies L (sites L) g i ∧
      neutral L g = energies L (sites L) g i - E L (sites L) g ∧
      ∀ j, E L (sites L) g < energies L (sites L) g j →
        energies L (sites L) g i ≤ energies L (sites L) g j := by
  let S := {e | e ∈ Set.range (energies L (sites L) g) ∧ E L (sites L) g < e}
  have hf : S.Finite := (Set.finite_range _).subset fun _ h => h.1
  obtain ⟨i,hi⟩ := excited_exists L (sites L) (sites_pos _) g
  obtain ⟨e,he,hle⟩ := exists_min_image hf.toFinset id
    ⟨_,hf.mem_toFinset.mpr ⟨Set.mem_range_self i,hi⟩⟩
  have hmin : IsLeast S e :=
    ⟨hf.mem_toFinset.mp he,fun x hx => hle x (hf.mem_toFinset.mpr hx)⟩
  obtain ⟨j,rfl⟩ := hmin.1.1
  exact ⟨j,hmin.1.2,congrArg (· - E L (sites L) g) hmin.csInf_eq,
    fun k hk => hmin.2 ⟨Set.mem_range_self k,hk⟩⟩

theorem charge_pos (L : ℕ) {g : ℝ} (hg : 0 < g) : 0 < charge L g := by
  have h := Rep.strict_convex L (sites L-1) hg
  rw [show sites L-1+2 = sites L+1 by have := sites_pos L; omega,
    Nat.sub_add_cancel (sites_pos L)] at h
  exact sub_pos.mpr h

theorem neutral_strict (L : ℕ) {g : ℝ} (hg : 0 < g) : charge L g < neutral L g := by
  obtain ⟨i,hi,he,_⟩ := neutral_attained L g
  have h : ∀ n, ∀ j, E L (n+1) g < energies L (n+1) g j →
      E L (n+1+1) g + E L n g < energies L (n+1) g j + E L (n+1) g :=
    fun _ _ hj => Rep.excited_bound hg hj
  specialize h (sites L-1)
  rw [Nat.sub_add_cancel (sites_pos L)] at h
  rw [he,charge]
  linarith only [h i hi]

theorem addCost_mono (L : ℕ) {g : ℝ} (hg : 0 < g) : StrictMono (fun n => addCost L n g) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [addCost]
  linarith only [Rep.strict_convex L n hg]

def middle (L : ℕ) (g : ℝ) :=
  (addCost L (sites L - 1) g + addCost L (sites L) g) / 2

/-- The exact finite-box plateau against all particle numbers. -/
theorem full_plateau (L : ℕ) {g : ℝ} (hg : 0 < g) :
    plateau L g (middle L g) (charge L g) := by
  apply from_steps (F := fun n => E L n g)
  · intro k hk
    have h := (addCost_mono L hg).monotone (show k ≤ sites L - 1 by omega)
    simp only [middle,charge,addCost,Nat.sub_add_cancel (sites_pos L)] at h ⊢
    linarith only [h]
  · intro k hk
    have h := (addCost_mono L hg).monotone hk
    simp only [middle,charge,addCost,Nat.sub_add_cancel (sites_pos L)] at h ⊢
    linarith only [h]

end Mott
