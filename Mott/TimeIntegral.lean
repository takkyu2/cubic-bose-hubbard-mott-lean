module

public import Mott.Sections
public import Mott.Spatial

/-! Integrating the spectral expansion. The zero eigenvalue is removed by current orthogonality. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Response

variable {L N : ℕ}

open MeasureTheory

structure TimeIntegral (f : ℝ → ℝ) (v : ℝ) : Prop where
  integrable : IntegrableOn f (Set.Ioi (0:ℝ))
  value : (∫ s in Set.Ioi (0:ℝ), f s) = v

variable {f k : ℝ → ℝ} {a b : ℝ}

theorem TimeIntegral.zero : TimeIntegral (fun _ => 0) 0 :=
  ⟨by simp [IntegrableOn],by simp⟩

theorem TimeIntegral.add (hf : TimeIntegral f a) (hk : TimeIntegral k b) :
    TimeIntegral (fun s => f s + k s) (a+b) :=
  ⟨hf.integrable.add hk.integrable,by rw [integral_add hf.integrable hk.integrable,hf.value,hk.value]⟩

theorem TimeIntegral.sum {ι : Type} [Fintype ι] (p : ι → ℝ → ℝ) (w : ι → ℝ)
    (h : ∀ i, TimeIntegral (p i) (w i)) :
    TimeIntegral (fun s => ∑ i, p i s) (∑ i, w i) := by
  have hi (i : ι) (_ : i ∈ univ) := (h i).integrable
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun i _ => (h i).value

theorem TimeIntegral.bound (hf : TimeIntegral f a) (hk : TimeIntegral k b)
    (hle : ∀ s, 0 ≤ s → |f s| ≤ k s) : |a| ≤ b := by
  rw [← hf.value,← hk.value]
  apply abs_integral_le_integral_abs.trans
  exact setIntegral_mono_on hf.integrable.abs hk.integrable measurableSet_Ioi
    (fun s hs => hle _ (le_of_lt hs))

theorem integrate_decay {b : ℝ} (hb : 0 < b) (c : ℝ) :
    TimeIntegral (fun s => Real.exp (-b*s) * c) (c/b) := by
  refine ⟨(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).mul_const c,?_⟩
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr hb) 0,mul_zero,Real.exp_zero]
  ring

theorem integrate_flow {g a : ℝ} (ha : a ≤ E L N g) (u v : Fock L N → ℝ)
    (h : ∀ i, energies L N g i = a → ((modes L N g)ᵀ *ᵥ u) i = 0) :
    TimeIntegral (fun s => u ⬝ᵥ evolve L N g a s *ᵥ v)
      (u ⬝ᵥ resolvent L N g a 0 *ᵥ v) := by
  let w := fun i => ((modes L N g)ᵀ *ᵥ u) i * ((modes L N g)ᵀ *ᵥ v) i
  have he : u ⬝ᵥ resolvent L N g a 0 *ᵥ v = ∑ i, w i / (energies L N g i - a) := by
    rw [resolvent,frame,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
      dotProduct]
    refine sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal,add_zero,div_eq_mul_inv]; unfold w; ring
  rw [he]
  simp_rw [flow_eq]
  apply TimeIntegral.sum (fun i s => Real.exp ((a - energies L N g i)*s) * w i)
  intro i
  rcases (ha.trans (E_le _ _ _ i)).eq_or_lt with hi|hi
  · simp only [w,h i hi.symm,zero_mul,mul_zero,zero_div]
    exact TimeIntegral.zero
  rw [← neg_sub (energies L N g i) a]
  exact integrate_decay (sub_pos.mpr hi) _

theorem integrate_current (g : ℝ) {u : Fock L N → ℝ} (hu : ψ L N g ⬝ᵥ u = 0)
    (v : Fock L N → ℝ) :
    TimeIntegral (fun s => u ⬝ᵥ evolve L N g (E L N g) s *ᵥ v) (u ⬝ᵥ red L N g *ᵥ v) :=
  integrate_flow le_rfl u v (fun _ hi => perp_coord hu hi)

theorem P6 (N : ℕ) (g : ℝ) (j : Axis) {c d : ZMod (L+2)} (hcd : c ≠ d) :
    drude L N g 0 j = -2 * (L+2:ℝ)^2 / Mott.volume L *
      ∫ s in Set.Ioi (0:ℝ), (current N j (slice j c) *ᵥ ψ L N g) ⬝ᵥ
        evolve L N g (E L N g) s *ᵥ current N j (slice j d) *ᵥ ψ L N g := by
  rw [two_cuts N g j hcd,(integrate_current _ (perp g j (slice j c)) _).value]

theorem red_ground (g : ℝ) (v : Fock L N → ℝ) : ψ L N g ⬝ᵥ red L N g *ᵥ v = 0 := by
  rw [red_form]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : energies L N g i = E L N g
  · rw [hi,sub_self,div_zero]
  have hh : i ≠ ground L N g := fun he => hi (he ▸ (E_ground _ _ _).symm)
  have he : mode g i ⬝ᵥ ψ L N g = 0 := by
    obtain ⟨r,hr,hr'⟩ := ground_mode L N g
    have h := mode_ortho g i (ground L N g)
    rw [hr,dotProduct_smul,smul_eq_mul,ite_eq_right hh] at h
    exact (mul_eq_zero.mp h).resolve_left (by intro hz; rw [hz] at hr'; norm_num at hr')
  exact div_eq_zero_iff.mpr (Or.inl (mul_eq_zero_of_left he _))

theorem integrate_connected (g : ℝ) (u v : Fock L N → ℝ) :
    TimeIntegral (fun s => Rep.connected g s u v) (u ⬝ᵥ red L N g *ᵥ v) := by
  let w := u - (u ⬝ᵥ ψ L N g) • ψ L N g
  have hw : ψ L N g ⬝ᵥ w = 0 := by
    unfold w
    rw [dotProduct_sub,dotProduct_smul,ψ_unit,smul_eq_mul,
      mul_one,dotProduct_comm,sub_self]
  have h := integrate_current g hw v
  have hr : w ⬝ᵥ red L N g *ᵥ v = u ⬝ᵥ red L N g *ᵥ v := by
    unfold w
    rw [sub_dotProduct,smul_dotProduct,red_ground,smul_zero,sub_zero]
  have hc (s : ℝ) : w ⬝ᵥ evolve L N g (E L N g) s *ᵥ v = Rep.connected g s u v := by
    have he : ψ L N g ⬝ᵥ evolve L N g (E L N g) s *ᵥ v = ψ L N g ⬝ᵥ v := by
      rw [dotProduct_mulVec,← mulVec_transpose,evolve_symm,Rep.evolve_ψ]
    unfold w
    rw [sub_dotProduct,smul_dotProduct,he,smul_eq_mul,Rep.connected]
  simpa only [hr,hc] using h

end Mott.Response
