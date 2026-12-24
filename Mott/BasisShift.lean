module

public import Mott.LocalPack

/-! Each nonzero constrained jump moves exactly the corresponding quantum in the displaced basis. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {x i j : Site L} {O C A P : Finset (Site L)} {r g : ℝ}

open Bath

variable {m a : Fock L N} {v : Fock L N → ℝ} {e : Edge L}

theorem jump_support (he : Bath.jump A P m e ≠ 0) :
    admissible A P m ∧ admissible A P (occupied m e) ∧ coeff m e ≠ 0 := by
  unfold Bath.jump at he
  split at he
  · next h =>
    refine ⟨h.1,h.2,?_⟩
    have hh : occ m (src e) ≠ 0 := by
      intro hz; apply he
      simp [ladder,hz]
    rw [coeff_value]
    positivity
  contradiction

theorem jump_no_holes (he : Bath.jump A P m e ≠ 0) : src e ∉ A ∧ dst e ∉ A := by
  obtain ⟨h,ha,hc⟩ := jump_support he
  constructor
  · intro hi
    have hh := coeff_occ hc (src e)
    simp [h.1 _ hi,ha.1 _ hi,src_ne_dst] at hh
  intro hi
  have hh := coeff_occ hc (dst e)
  simp [h.1 _ hi,ha.1 _ hi,(src_ne_dst e).symm] at hh

theorem moved (he : Bath.jump A P m e ≠ 0) (i : Site L) :
    disp A P m i + (if i = dst e then 1 else 0) =
      disp A P (occupied m e) i + (if i = src e then 1 else 0) := by
  obtain ⟨h,ha,hc⟩ := jump_support he
  have hh := coeff_occ hc i
  have h1 := disp_add h i
  have h2 := disp_add ha i
  omega

theorem displace_ladder (h : admissible A P m) (hi : i ∉ A) (n : ℕ) :
    ladder P i (occ m i + n) =
      stepScale (A ∪ P)ᶜ P i * amp (disp A P m i + n) := by
  by_cases hp : i ∈ P
  · have hh := h.2 i hp
    have hq : occ m i + n - 1 = occ m i - 1 + n := by omega
    simp [ladder,stepScale,disp,boost,amp,hp,hq,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3/2)]
  simp [ladder,stepScale,disp,amp,hi,hp]

theorem move_ket (he : Bath.jump A P m e ≠ 0) :
    c (dst e) (b (src e) (ket (disp A P m))) =
      (amp (disp A P m (src e)) * amp (disp A P m (dst e) + 1)) •
        ket (disp A P (occupied m e)) := by
  have hs := moved he (src e)
  have hd := moved he (dst e)
  simp only [src_ne_dst,(src_ne_dst e).symm,ite_true,ite_false,add_zero] at hs hd
  have hn : disp A P m (src e) ≠ 0 := by omega
  have hh : Function.update
      (Function.update (disp A P m) (src e) (disp A P m (src e)).pred)
      (dst e) (disp A P m (dst e)+1) = disp A P (occupied m e) := by
    funext i
    by_cases hi : i = dst e
    · subst i; simp [hd]
    by_cases hj : i = src e
    · subst i
      rw [Function.update_of_ne hi,Function.update_self,hs]
      rfl
    simpa [hi,hj] using moved he i
  simp only [b,c,lower,raise,gate_ket,ite_eq_right hn,map_smul,
    Function.update_of_ne (src_ne_dst e).symm,hh,smul_smul]

theorem jump_action (he : Bath.jump A P m e ≠ 0) :
    (stepScale (A ∪ P)ᶜ P (src e) * stepScale (A ∪ P)ᶜ P (dst e)) •
        ((c (dst e) * b (src e)) (ket (disp A P m))) =
      Bath.jump A P m e • ket (disp A P (occupied m e)) := by
  obtain ⟨h,ha,_⟩ := jump_support he
  obtain ⟨hi,hj⟩ := jump_no_holes he
  rw [mul_apply_eq_comp,move_ket he,smul_smul,Bath.jump,ite_eq_left ⟨h,ha⟩,
    displace_ladder h hj 1,show ladder P (src e) (occ m (src e)) = _ from displace_ladder h hi 0]
  apply congrArg (fun a : ℝ => a • ket (disp A P (occupied m e)))
  simp only [Nat.add_zero]
  ring

end Mott.Gas
