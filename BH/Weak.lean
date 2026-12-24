module

public import BH.Observables

/-!
# Public theorems for the canonical cubic Bose–Hubbard gas

All model definitions used below come from the proof modules.
-/

@[expose] public section
noncomputable section

open Classical Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace BH

theorem nonvacuity (L N : ℕ) :
    Fintype.card (Site L) = (L+3)^3 ∧ Nonempty (Fock L N) ∧
    Fintype.card (Fock L N) = Nat.choose ((L+3)^3 + N - 1) N ∧
    (∀ m : Fock L N, ∑ x, occ m x = N) ∧ (∀ x : Site L, ∃ m : Fock L N, occ m x = N) ∧
    ((B L N).map Complex.ofReal)ᴴ * (B L N).map Complex.ofReal = 1 ∧
    ∀ f : Labels L N → ℂ, (∃ v, (B L N).map Complex.ofReal *ᵥ v = f) ↔
      ∀ (σ : Equiv.Perm (Fin N)) X, f (X ∘ σ) = f X :=
  ⟨card_site L, ⟨pack (fun _ => 0)⟩, card_fock L N, occupation_sum,
    all_on_one_site N, symmetric_isometry L N, complex_symmetric⟩

theorem cubic_model (L N : ℕ) (t U : ℝ) (ht : 0 < t) :
    (∀ j, step L j ≠ 0) ∧ (∀ (x y : Site L) (j k : Axis),
      (x = y ∧ x + step L j = y + step L k ∨ x = y + step L k ∧ x + step L j = y) ↔
        x = y ∧ j = k) ∧
    physical L N t U = -(t • ∑ j, dia L N j) +
      diagonal (fun m => U/2 * ∑ x, (occ m x : ℝ) * (occ m x - (1 : ℝ))) ∧
    ∀ x y : Site L, hop N x x = diagonal (fun m => (occ m x : ℝ)) ∧
      (ann N x)ᵀ * ann N y = hop (N+1) x y ∧
      ann N x * (ann N y)ᵀ = hop N y x + (if x = y then (1 : ℝ) else 0) • 1 ∧
      ann N x * ann (N+1) y = ann N y * ann (N+1) x :=
  ⟨step_ne_zero L, unique_bond, fock_H L N ht U,
    fun x y => ⟨number N x, cre_ann N x y, ann_cre N x y, ann_ann N x y⟩⟩

theorem canonical (L N : ℕ) (t U T : ℝ) (hT : 0 ≤ T) :
    let g := U/t
    let R := NormedSpace.exp ((-T⁻¹) • H L N g)
    (state L N g T).PosSemidef ∧ (state L N g T).trace = 1 ∧
    (∀ m n, 0 < state L N g T m n) ∧
    (0 < T → 0 < R.trace ∧ state L N g T = R.trace⁻¹ • R ∧
      ∀ j, freePhysical L N t U T j 0 = -(t*T) * Real.log R.trace) :=
  ⟨state_pos L N _ _, state_trace L N _ _, positive_entries _ hT, fun h =>
    ⟨partition_pos L N _ h, state_eq_gibbs L N _ h, gibbs_free L N t U h⟩⟩

theorem ground_state (L N : ℕ) (g : ℝ) :
    ∃ e : ℝ, ∃ v : Fock L N → ℝ,
      (∀ j, free 0 (twisted L N g j 0) = e) ∧
      H L N g *ᵥ v = e • v ∧ v ⬝ᵥ v = 1 ∧ (∀ m, 0 < v m) ∧
      (∀ w : Fock L N → ℂ, e * (star w ⬝ᵥ w).re ≤
        (star w ⬝ᵥ (H L N g).map Complex.ofReal *ᵥ w).re) ∧
      (∀ w, (H L N g).map Complex.ofReal *ᵥ w = (e:ℂ) • w →
        ∃ r : ℂ, w = r • (Complex.ofReal ∘ v)) ∧
      ∀ m n, state L N g 0 m n = v m * v n :=
  complex_ground_state L N g

theorem one_body (L N : ℕ) (g T : ℝ) (hn : 0 < N) (hT : 0 ≤ T) :
    let Γ := Matrix.of (gamma (L := L) N g T)
    let u := fun _ : Site L => (Real.sqrt (volume L))⁻¹
    Γ.PosSemidef ∧ Γ.trace = N ∧
    (∀ x y, Γ x x = rho L N ∧ 0 < Γ x y ∧ Γ x y ≤ rho L N ∧
      ∀ a, Γ (x+a) (y+a) = Γ x y) ∧
    q L N g T ∈ Set.Icc 0 1 ∧ (u ⬝ᵥ u = 1 ∧ q L N g T = (u ⬝ᵥ Γ *ᵥ u) / N) ∧
    ∀ w : Site L → ℂ, (star w ⬝ᵥ Γ.map Complex.ofReal *ᵥ w).re ≤ q L N g T * N * (star w ⬝ᵥ w).re :=
  ⟨gamma_psd L N g T, gamma_trace L N g T,
    fun x y => ⟨gamma_diag _ _ _ _, gamma_positive hn g hT _ _, gamma_le _ _ _ _ _,
      fun a => gamma_translate _ _ _ a x y⟩, q_bounds L hn g T, q_constant_mode L N g T,
    complex_one_body hn g hT⟩

open scoped Matrix.Norms.L2Operator in
theorem peierls (L N : ℕ) (t U T : ℝ) (hT : 0 ≤ T) (j : Axis) :
    let g := U/t
    let A := twisted L N g j
    (∀ a, (A a).IsHermitian ∧
      A a = (H L N g).map Complex.ofReal -
        ((Complex.exp (a * Complex.I) - 1) • (forward L N j).map Complex.ofReal +
         (Complex.exp (-(a:ℂ) * Complex.I) - 1) • (forward L N j)ᵀ.map Complex.ofReal) ∧
      ∃ z : ℝ, 0 < z ∧ (NormedSpace.exp ((-(T:ℂ))⁻¹ • A a)).trace = ↑z) ∧
    (HasDerivAt A (Complex.I • (skew L N j).map Complex.ofReal) 0 ∧
      HasDerivAt (deriv A) ((dia L N j).map Complex.ofReal) 0) ∧
    HasDerivAt (freePhysical L N t U T j) 0 0 ∧
    DifferentiableAt ℝ (deriv (freePhysical L N t U T j)) 0 :=
  ⟨fun a => ⟨twisted_hermitian _ _ _ j a, peierls_phase _ _ _ j a, twist_partition _ _ _ T j a⟩,
    twisted_current L N _ j, (physical_derivs L N t U hT j).1,
    (physical_derivs L N t U hT j).2.differentiableAt⟩

theorem responses (L N : ℕ) (t U T : ℝ) (ht : 0 < t) (hT : 0 ≤ T) (j : Axis) :
    let g := U/t
    let E := energies L N g
    let J := (modes L N g)ᵀ * skew L N j * modes L N g
    0 ≤ stiffness L N t U T j / t ∧
    (stiffness L N t U T j / t ≤ drude L N g T j ∧ drude L N g T j ≤ 2*rho L N) ∧
    drude L N g 0 j = stiffness L N t U 0 j / t ∧
    (0 < T → drude L N g T j = stiffness L N t U T j / t +
      (∑ i, ∑ k, if E i = E k then prob E T i / T * (J i k)^2 else 0) / volume L) :=
  ⟨stiffness_nonneg L N ht U hT j, optical_chain L N ht U hT j,
    ground_optical L N ht U j, fun _ => optical_identity L N ht U hT j⟩

theorem optics (L N : ℕ) (g T : ℝ) (hT : 0 ≤ T) (j : Axis) :
    let μ := optical L N g T j
    0 ≤ drude L N g T j ∧ (∀ i k : Fock L N, 0 ≤ strength g T j i k) ∧
    μ {0} = ENNReal.ofReal (drude L N g T j) ∧
    μ Set.univ = ENNReal.ofReal (avg g T (dia L N j) / volume L) ∧
    μ Set.univ ≤ ENNReal.ofReal (2 * rho L N) ∧
    (∀ z : ℂ, 0 < z.im → conductivity L N g T j z = ∫ w, Complex.I / (z - w) ∂μ) ∧
    Tendsto (fun r : ℝ => (r:ℂ) * conductivity L N g T j (r * Complex.I))
      (𝓝[>] 0) (𝓝 (drude L N g T j : ℂ)) :=
  ⟨drude_nonneg L N g hT j, strength_nonneg g hT j, optical_atom L N g T j,
    optical_mass L N g hT j, optical_bound L N g hT j, response_transform L N g hT j,
    conductivity_limit L N g hT j⟩

/-- Linear response in the occupation basis and the two-sided absorption spectrum. -/
theorem linear_response (L N : ℕ) (g T : ℝ) (hT : 0 ≤ T) (j : Axis) (z : ℂ) (hz : 0 < z.im) :
    let A := (H L N g).map Complex.ofReal
    let P := (state L N g T).map Complex.ofReal
    let J := Complex.I • (skew L N j).map Complex.ofReal
    let law := fun R : COp L N => z • R = A * R - R * A + (J * P - P * J)
    (∃! R, law R) ∧ (∀ R, law R → conductivity L N g T j z =
      Complex.I / z * ((↑(avg g T (dia L N j)) + (J * R).trace) / ↑(volume L))) ∧
    ∀ f : CompactlySupportedContinuousMap ℝ ℝ,
      Tendsto (fun r : ℝ => ∫ x : ℝ, f x * (conductivity L N g T j (x + r * Complex.I)).re)
        (𝓝[>] 0) (𝓝 (Real.pi * ∫ w, f w ∂optical L N g T j)) :=
  ⟨Kubo.resolvent L N g T j hz, fun _ hR => Kubo.optical_current hz hR,
    Kubo.boundary_value L N g hT j⟩

theorem cooling (L N : ℕ) (t U : ℝ) (ht : 0 < t) (j : Axis) :
    let g := U/t
    Tendsto (fun β => q L N g β⁻¹) atTop (𝓝 (q L N g 0)) ∧
    (∀ x y : Site L, Tendsto (fun β => gamma N g β⁻¹ x y) atTop (𝓝 (gamma N g 0 x y))) ∧
    Tendsto (fun β => stiffness L N t U β⁻¹ j / t) atTop (𝓝 (stiffness L N t U 0 j / t)) ∧
    Tendsto (fun β => drude L N g β⁻¹ j) atTop (𝓝 (drude L N g 0 j)) :=
  ⟨q_limit L N _, fun x y => avg_limit _ (hop N x y),
    stiffness_limit L N ht U j, drude_limit L N _ j⟩

theorem ideal (L N : ℕ) (t : ℝ) (ht : 0 < t) (hn : 0 < N) (j : Axis) :
    free 0 (twisted L N 0 j 0) = -(6*N) ∧ q L N 0 0 = 1 ∧
    (∀ x y : Site L, gamma N 0 0 x y = rho L N) ∧
    stiffness L N t 0 0 j / t = 2*rho L N ∧ drude L N 0 0 j = 2*rho L N :=
  ⟨ideal_free_ground L N j, free_q L hn, free_gamma N, free_stiffness L N ht j, free_drude L N j⟩

/-- All periodic sides L+3, at every integer particle number in the specified density range. -/
theorem uniform_order (L N : ℕ) (t U T : ℝ) (ht : 0 < t) (hρ : 0 < rho L N)
    (hr : rho L N ≤ 2) (hg : 0 < U/t) (hs : U/t ≤ 1/2^26) (hT : 0 ≤ T)
    (hu : T ≤ (U/t)*rho L N/2^18) :
    4/5 ≤ q L N (U/t) T ∧
    (∀ x y : Site L, 3 * rho L N / 5 ≤ gamma N (U/t) T x y) ∧
    ∀ j : Axis, 8 * rho L N / 5 ≤ stiffness L N t U T j / t ∧
      stiffness L N t U T j / t ≤ drude L N (U/t) T j ∧ drude L N (U/t) T j ≤ 2 * rho L N := by
  have hn : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp [rho] at hρ)
  have h := all_sides hn hr ht hg hs hT hu
  unfold orderBounds at h
  rwa [mul_div_cancel₀ U ht.ne'] at h

theorem quantitative (L N : ℕ) (t g T : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (ht : 0 < t)
    (hg : 0 < g) (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) :
    83/100 ≤ q L N g T ∧ (∀ x y : Site L, 33*rho L N/50 ≤ gamma N g T x y) ∧
    ∀ j, 161*rho L N/100 ≤ stiffness L N t (t*g) T j / t :=
  quantitative_bounds hn hr ht hg hs hT hu

/-- Any target density, with upward rounding of the particle number and T fixed. -/
theorem density_limit {t g T r : ℝ} (ht : 0 < t) (hg : 0 < g) (hs : g ≤ 1/2^26)
    (hr : 0 < r) (hu : r ≤ 2) (hT : 0 ≤ T) (hw : T ≤ g*r/2^18)
    (x y : (L : ℕ) → Site L) (j : ℕ → Axis) :
    let n := fun L => ⌈r * volume L⌉₊
    let S := fun L => stiffness L (n L) t (t*g) T (j L) / t
    let D := fun L => drude L (n L) g T (j L)
    Tendsto (fun L => rho L (n L)) atTop (𝓝 r) ∧
      4/5 ≤ liminf (fun L => q L (n L) g T) atTop ∧
      3*r/5 ≤ liminf (fun L => gamma (n L) g T (x L) (y L)) atTop ∧
      8*r/5 ≤ liminf S atTop ∧ liminf S atTop ≤ liminf D atTop ∧ limsup D atTop ≤ 2*r :=
  rounded_limit ht hg hs hr hu hT hw x y j

theorem unit_filling (L : ℕ) (t g : ℝ) (ht : 0 < t) (hg : 0 < g) (hs : g ≤ 1/2^26) :
    let n := (L+3)^3
    let T := g^2/2
    rho L n = 1 ∧ 0 < T ∧ 4/5 ≤ q L n g T ∧
    (∀ x y : Site L, 3/5 ≤ gamma n g T x y) ∧
    ∀ j, 8/5 ≤ stiffness L n t (t*g) T j / t ∧
      stiffness L n t (t*g) T j / t ≤ drude L n g T j ∧ drude L n g T j ≤ 2 := by
  refine ⟨rho_unit L, ?_⟩
  simpa only [orderBounds, rho_unit, mul_one] using all_unit ht hg hs L

/-- Fixed positive temperature, with arbitrary moving sites and directions. -/
theorem unit_limit {t g : ℝ} (ht : 0 < t) (hg : 0 < g) (hs : g ≤ 1/2^26)
    (x y : (L : ℕ) → Site L) (j : ℕ → Axis) :
    let T := g^2/2
    let n := fun L : ℕ => (L+3)^3
    let S := fun L => stiffness L (n L) t (t*g) T (j L) / t
    let D := fun L => drude L (n L) g T (j L)
    0 < T ∧
      4/5 ≤ liminf (fun L => q L (n L) g T) atTop ∧
      3/5 ≤ liminf (fun L => gamma (n L) g T (x L) (y L)) atTop ∧
      8/5 ≤ liminf S atTop ∧ liminf S atTop ≤ liminf D atTop ∧
      limsup D atTop ≤ 2 :=
  unit_thermodynamic ht hg hs x y j

/-- Existence of a vague limit point and persistence of the optical atom in every such limit. -/
theorem bulk_optical {g : ℝ} (hg : 0 < g) (hs : g ≤ 1/2^26) (j : ℕ → Axis) :
    let μ := fun L => optical L ((L+3)^3) g (g^2/2) (j L)
    (∃ ν : FiniteMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Spectra.Converges (μ ∘ φ) ν) ∧
    ∀ (ν : FiniteMeasure ℝ) (φ : ℕ → ℕ), Spectra.Converges (μ ∘ φ) ν →
      ENNReal.ofReal (8/5) ≤ (ν : Measure ℝ) {0} :=
  Spectra.unit_optical hg hs j

end BH
