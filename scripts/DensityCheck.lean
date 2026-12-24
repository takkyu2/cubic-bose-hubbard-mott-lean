module

import Solution

/-!
# Unit density in the thermodynamic limit

Post-build corollary over the entire closed subinterval of exact width
`123181 / 10⁶`. The coupling, chemical potential, and normalized complex
full-Fock state may all depend on the box size; finite grand-canonical energy
already implies finite mean particle number, and vanishing excess grand energy
per site forces convergence to unit density in mean absolute deviation.
-/

open Filter Topology Mott Mott.Refined Mott.Full

namespace Density

variable {L : ℕ} {g m d e : ℝ}

private theorem summation (hd : 0 < d)
    (h : ∀ k : ℕ, E L (sites L) g - m*sites L + d*|(k:ℝ)-sites L| ≤ E L k g - m*k)
    (z : (k : ℕ) → Fock L k → ℂ) (hn : HasSum (fun k => weight (z k)) 1)
    (he : HasSum (fun k => form g m (z k)) e) :
    let B := E L (sites L) g - m*sites L
    let dev := fun k => |rho L k - 1| * weight (z k)
    let dens := fun k => rho L k * weight (z k)
    Summable dev ∧ Summable dens ∧ |(∑' k, dens k)-1| ≤ ∑' k, dev k ∧
      (∑' k, dev k) ≤ (e-B) / volume L / d := by
  intro B dev dens
  have hv := volume_pos L
  have h0 (k : ℕ) : 0 ≤ dev k := mul_nonneg (abs_nonneg _) (weight_nn _)
  have hs := ((he.sub (hn.mul_left B)).mul_left (d*volume L)⁻¹)
  have hb (k : ℕ) :
      dev k ≤ (d*volume L)⁻¹ * (form g m (z k) - B * weight (z k)) := by
    apply (le_inv_mul_iff₀ (mul_pos hd hv)).mpr
    have hr : volume L * |rho L k - 1| = |(k:ℝ) - sites L| := by
      rw [← abs_of_pos hv,← abs_mul]
      congr 1
      rw [rho,mul_sub,mul_div_cancel₀ _ hv.ne',mul_one,volume_sites]
    change (d*volume L) * (|rho L k - 1| * weight (z k)) ≤ _
    rw [mul_assoc,← mul_assoc (volume L),hr]
    have hh : (B+d*|(k:ℝ)-sites L|) * weight (z k) ≤ form g m (z k) :=
      (mul_le_mul_of_nonneg_right (h k) (weight_nn _)).trans (sector g m (z k))
    linarith only [hh]
  have hf := Summable.of_nonneg_of_le h0 hb hs.summable
  have hhi (k : ℕ) : dens k ≤ weight (z k) + dev k := by
    have hh := mul_le_mul_of_nonneg_right (le_abs_self (rho L k-1)) (weight_nn (z k))
    dsimp only [dev,dens]
    linarith only [hh]
  have hlo (k : ℕ) : weight (z k) - dev k ≤ dens k := by
    have hh := mul_le_mul_of_nonneg_right (neg_le_abs (rho L k-1)) (weight_nn (z k))
    dsimp only [dev,dens]
    linarith only [hh]
  have hρ : Summable dens := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (div_nonneg (Nat.cast_nonneg k) hv.le) (weight_nn (z k)))
    hhi (hn.summable.add hf)
  refine ⟨hf,hρ,?_,(hasSum_le hb hf.hasSum hs).trans_eq ?_⟩
  · have hu := hasSum_le hhi hρ.hasSum (hn.add hf.hasSum)
    have hl := hasSum_le hlo (hn.sub hf.hasSum) hρ.hasSum
    rw [abs_le]
    constructor <;> linarith only [hu,hl]
  ring

/-- The width and margin are independent of both the side and the coupling. -/
private theorem stable :
    let d : ℝ := 0.0000022858140544
    ∀ g : ℕ → ℝ, (∀ L, 1547/50 ≤ g L) →
    let a := fun L => left (g L) + d
    let b := fun L => right (g L) - d
    (∀ L, b L - a L = 123181/10^6) ∧
    ∀ m : ℕ → ℝ, (∀ L, m L ∈ Set.Icc (a L) (b L)) →
    ∀ (z : (L k : ℕ) → Fock L k → ℂ) (e : ℕ → ℝ),
      (∀ L, HasSum (fun k => weight (z L k)) 1) →
      (∀ L, HasSum (fun k => form (g L) (m L) (z L k)) (e L)) →
      let excess := fun L => (e L - (E L (sites L) (g L)-m L*sites L)) / volume L
      let dev := fun L k => |rho L k - 1| * weight (z L k)
      let dens := fun L k => rho L k * weight (z L k)
      (∀ L, Summable (dev L) ∧ Summable (dens L) ∧
        |(∑' k, dens L k)-1| ≤ ∑' k, dev L k ∧ (∑' k, dev L k) ≤ excess L / d) ∧
      (Tendsto excess atTop (𝓝 0) →
        Tendsto (fun L => ∑' k, dev L k) atTop (𝓝 0) ∧
        Tendsto (fun L => ∑' k, dens L k) atTop (𝓝 1)) := by
  intro d g hg a b
  have hd : 0 < d := by norm_num [d]
  obtain ⟨_,_,h⟩ := Gas.of_windows checked_windows
  constructor
  · intro L
    have hv : right (g L) - left (g L) = 0.1231855716281088 := by
      rw [right,left,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
      norm_num [total,xhi,xlo,mix,blend,ℓ,G,G₁,θ,Y,ah,cA,gm]
    dsimp only [a,b,d]
    linarith only [hv]
  intro m hm z e hn he excess dev dens
  have steps (L k : ℕ) : E L (sites L) (g L) - m L*sites L + d*|(k:ℝ)-sites L| ≤
      E L k (g L) - m L*k := by
    have hma : left (g L)+d ≤ m L := (hm L).1
    have hmb : m L ≤ right (g L)-d := (hm L).2
    have hmid : |m L - (left (g L)+right (g L))/2| ≤ (right (g L)-left (g L))/2-d := by
      rw [abs_le]
      constructor
      · linear_combination hma
      · linear_combination hmb
    have ht := mul_le_mul_of_nonneg_right hmid (abs_nonneg ((k:ℝ)-sites L))
    rw [← abs_mul] at ht
    have ha := (le_abs_self _).trans ht
    have hp := (h.gaps (hg L) L).2.2 k
    linear_combination ha + hp
  have hh (L : ℕ) := summation hd (steps L) (z L) (hn L) (he L)
  refine ⟨hh,?_⟩
  intro hex
  have hdiv : Tendsto (fun L => excess L / d) atTop (𝓝 0) := by
    simpa only [zero_div] using hex.div_const d
  have hdev : Tendsto (fun L => ∑' k, dev L k) atTop (𝓝 0) :=
    squeeze_zero (fun L => tsum_nonneg (fun k => mul_nonneg (abs_nonneg _) (weight_nn _)))
      (fun L => (hh L).2.2.2) hdiv
  refine ⟨hdev,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ => norm_nonneg _) (fun L => by
    rw [Real.norm_eq_abs]
    exact (hh L).2.2.1) hdev

#print axioms stable

end Density
