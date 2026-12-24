module

public import Mathlib

/-!
# Canonical Bose–Hubbard model on a periodic cubic lattice

The lattice side length is `L + 2` throughout, and columns of `B` are the
normalized orbit sums over all particle labelings of a multiset of `N` sites.
Here `g = U / t` is the dimensionless on-site interaction and `T = k_B T_phys / t`
is the dimensionless temperature. Dimensionless energies, frequencies, and the
optical Drude weight `D` are expressed in units of `t`, while the physical
Hamiltonian, free energy, and superfluid stiffness retain the factor `t`.
-/

@[expose] public section
noncomputable section

open Classical Matrix Filter Topology
open scoped ComplexConjugate

namespace Mott

abbrev Axis := Fin 3
abbrev Site (L : ℕ) := Axis → ZMod (L + 2)
abbrev Labels (L N : ℕ) := Fin N → Site L
abbrev Fock (L N : ℕ) := Sym (Site L) N
abbrev Op (L N : ℕ) := Matrix (Fock L N) (Fock L N) ℝ
abbrev COp (L N : ℕ) := Matrix (Fock L N) (Fock L N) ℂ

def volume (L : ℕ) : ℝ := Fintype.card (Site L)
def rho (L N : ℕ) : ℝ := N / volume L
def step (L : ℕ) (j : Axis) : Site L := Pi.single j 1

variable {L N : ℕ}

def pack (X : Labels L N) : Fock L N := Sym.ofVector (List.Vector.ofFn X)
def occ (m : Fock L N) (x : Site L) : ℕ := (m : Multiset (Site L)).count x
def copies (m : Fock L N) : ℝ :=
  Fintype.card {X : Labels L N // pack X = m}
def B (L N : ℕ) : Matrix (Labels L N) (Fock L N) ℝ :=
  Matrix.of fun X m => if pack X = m then (Real.sqrt (copies m))⁻¹ else 0

/-- Sum of the `N` single-particle matrix units `|x⟩⟨y|` restricted to the symmetric Fock space. -/
def hop (N : ℕ) (x y : Site L) : Op L N :=
  (B L N)ᵀ * (∑ i : Fin N, Matrix.of fun X Y : Labels L N =>
    if X i = x ∧ Function.update X i y = Y then (1 : ℝ) else 0) * B L N

def forward (L N : ℕ) (j : Axis) : Op L N :=
  ∑ x : Site L, hop N x (x + step L j)
def dia (L N : ℕ) (j : Axis) : Op L N := forward L N j + (forward L N j)ᵀ

/-- Real skew-symmetric current matrix; multiplying by `i` yields the Hermitian current operator. -/
def skew (L N : ℕ) (j : Axis) : Op L N := (forward L N j)ᵀ - forward L N j

def pairs (m : Fock L N) : ℝ :=
  (∑ x, (occ m x : ℝ) * (occ m x - (1 : ℝ))) / 2

def H (L N : ℕ) (g : ℝ) : Op L N :=
  diagonal (fun m => g * pairs m) - ∑ j, dia L N j
def physical (L N : ℕ) (t U : ℝ) : Op L N := t • H L N (U / t)

/-- Twisted Hamiltonian with Peierls phase `a` per bond along axis `j` (total twist `(L + 2) a`). -/
def twisted (L N : ℕ) (g : ℝ) (j : Axis) (a : ℝ) : COp L N :=
  (H L N g).map Complex.ofReal +
    ((1 - Real.cos a : ℝ) : ℂ) • (dia L N j).map Complex.ofReal +
    ((Real.sin a : ℂ) * Complex.I) • (skew L N j).map Complex.ofReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Lowest complex Rayleigh quotient of a Hermitian matrix. -/
def bottom (A : Matrix ι ι ℂ) : ℝ :=
  sInf {e | ∃ v : ι → ℂ, star v ⬝ᵥ v = 1 ∧ e = (star v ⬝ᵥ A *ᵥ v).re}
def free (T : ℝ) (A : Matrix ι ι ℂ) : ℝ :=
  if T = 0 then bottom A
  else -T * Real.log (NormedSpace.exp ((-(T : ℂ))⁻¹ • A)).trace.re

def freePhysical (L N : ℕ) (t U T : ℝ) (j : Axis) (φ : ℝ) : ℝ :=
  t * free T (twisted L N (U / t) j (φ / (L + 2 : ℝ)))
def stiffness (L N : ℕ) (t U T : ℝ) (j : Axis) : ℝ :=
  (L + 2 : ℝ)^2 * deriv (deriv (freePhysical L N t U T j)) 0 / volume L

theorem H_hermitian (L N : ℕ) (g : ℝ) : (H L N g).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, H, transpose_sub,
    diagonal_transpose, transpose_sum]
  simp only [dia, transpose_add, transpose_transpose, add_comm]

/-- Real orthonormal eigenvectors of the untwisted Hamiltonian `H L N g`, stored as columns. -/
def modes (L N : ℕ) (g : ℝ) : Op L N :=
  (H_hermitian L N g).eigenvectorUnitary
def energies (L N : ℕ) (g : ℝ) : Fock L N → ℝ := (H_hermitian L N g).eigenvalues

def factor (E : ι → ℝ) (T : ℝ) (i : ι) : ℝ :=
  if T = 0 then (if ∀ k, E i ≤ E k then 1 else 0) else Real.exp (-E i / T)
def prob (E : ι → ℝ) (T : ℝ) (i : ι) : ℝ := factor E T i / ∑ k, factor E T k

/-- Canonical Gibbs density matrix at `T > 0`, and the normalized lowest spectral projector at `T = 0`. -/
def state (L N : ℕ) (g T : ℝ) : Op L N :=
  modes L N g * diagonal (prob (energies L N g) T) * (modes L N g)ᵀ

def avg (g T : ℝ) (A : Op L N) : ℝ := (state L N g T * A).trace
def gamma (N : ℕ) (g T : ℝ) (x y : Site L) : ℝ := avg g T (hop N x y)

/-- Zero-momentum condensate fraction for `N > 0`, where the constant mode has amplitude `1 / √V` at every site (returning `0` at `N = 0` by Lean's division convention). -/
def q (L N : ℕ) (g T : ℝ) : ℝ :=
  (∑ x : Site L, ∑ y, gamma N g T x y) / (volume L * N)
def line (E : ι → ℝ) (T : ℝ) (J : Matrix ι ι ℝ) (i k : ι) : ℝ :=
  if E i = E k then 0 else (prob E T i - prob E T k) / (E k - E i) * (J i k)^2

/-- Two-sided optical Drude weight in hopping units under the convention `Re σ = π dM`.
The sum runs over ordered eigenstate pairs and omits equal-energy transitions. -/
def drude (L N : ℕ) (g T : ℝ) (j : Axis) : ℝ :=
  let J := (modes L N g)ᵀ * skew L N j * modes L N g
  (avg g T (dia L N j) - ∑ i, ∑ k, line (energies L N g) T J i k) / volume L

/-- Rectangular bosonic annihilation matrix mapping the `(N + 1)`-particle sector to the `N`-particle sector. -/
def ann (N : ℕ) (x : Site L) : Matrix (Fock L N) (Fock L (N+1)) ℝ :=
  Matrix.of fun m n => if x ::ₛ m = n then Real.sqrt (occ m x + (1:ℝ)) else 0

open MeasureTheory

def transition (g : ℝ) (i k : Fock L N) := energies L N g k - energies L N g i
def strength (g T : ℝ) (j : Axis) (i k : Fock L N) :=
  line (energies L N g) T ((modes L N g)ᵀ * skew L N j * modes L N g) i k / volume L

/-- Two-sided optical spectral measure in hopping units, normalized by `Re σ = π dM`. -/
def optical (L N : ℕ) (g T : ℝ) (j : Axis) : Measure ℝ :=
  ENNReal.ofReal (drude L N g T j) • Measure.dirac 0 +
    ∑ i : Fock L N, ∑ k, ENNReal.ofReal (strength g T j i k) • Measure.dirac (transition g i k)

/-- Spatially uniform complex optical conductivity for `Im z > 0`. -/
def conductivity (L N : ℕ) (g T : ℝ) (j : Axis) (z : ℂ) :=
  let J := (modes L N g)ᵀ * skew L N j * modes L N g
  let p := prob (energies L N g) T
  Complex.I / z * (↑(avg g T (dia L N j) / volume L) + ∑ i, ∑ k,
    ↑((p i - p k) * (J i k)^2 / volume L) / (z - transition g i k))

def Spectra.Converges (a : ℕ → Measure ℝ) (ν : Measure ℝ) :=
  ∀ f : CompactlySupportedContinuousMap ℝ ℝ,
    Tendsto (fun n => ∫ x, f x ∂a n) atTop (𝓝 (∫ x, f x ∂ν))


def sites (L : ℕ) := (L+2)^3
def E (L N : ℕ) (g : ℝ) := sInf (Set.range (energies L N g))
def addCost (L N : ℕ) (g : ℝ) := E L (N+1) g - E L N g
def charge (L : ℕ) (g : ℝ) := E L (sites L+1) g + E L (sites L-1) g - 2 * E L (sites L) g
def neutral (L : ℕ) (g : ℝ) :=
  sInf {e | e ∈ Set.range (energies L (sites L) g) ∧ E L (sites L) g < e} - E L (sites L) g

/-- Characterization of the exact `N`-particle bosonic sector without any local occupation cutoff,
including both directed bond labels at side length `2`, the physical Hamiltonian and ladder
operators, and the unique strictly positive normalized zero-temperature ground state. -/
theorem sector_model (L N : ℕ) (t U : ℝ) (ht : 0 < t) :
    (∀ f : Site L → ℕ, (∃ m : Fock L N, occ m = f) ↔ ∑ x, f x = N) ∧
    (∀ (m : Fock L N) x, occ m x ≤ N) ∧ (∀ x : Site L, ∃ m : Fock L N, occ m x = N) ∧
    (∀ j, step L j ≠ 0) ∧ (∀ (x : Site 0) j, x + step 0 j = x - step 0 j) ∧
    physical L N t U = -(t • ∑ j, dia L N j) +
      diagonal (fun m => U/2 * ∑ x, (occ m x : ℝ)*(occ m x - (1:ℝ))) ∧
    (∀ x y : Site L, (ann N x)ᵀ * ann N y = hop (N+1) x y) ∧
    ∃ v : Fock L N → ℝ, H L N (U/t) *ᵥ v = E L N (U/t) • v ∧
      v ⬝ᵥ v = 1 ∧ (∀ m, 0 < v m) ∧
      (∀ w, H L N (U/t) *ᵥ w = E L N (U/t) • w → ∃ r : ℝ, w = r • v) ∧
      ∀ m n, state L N (U/t) 0 m n = v m * v n := by sorry

/-- Quadratic addition-cost bound in every particle-number sector for all `g ≥ 6`; whenever
`g > 6 (3 + 2 √2)`, this excludes a nonempty open interval around `(g - 6) / 2`. -/
theorem line_exclusion (L N : ℕ) {g : ℝ} (hg : 6 ≤ g) :
    g^2 - 36*g + 36 ≤ (2 * addCost L N g - (g-6))^2 := by sorry

/-- Enumeration-free Mott plateau at unit filling for `U / t > 6 (3 + 2 √2)`, establishing the
explicit gap bound `√(g² - 36 g + 36)` and strict grand-canonical minimality against every
nonnegative total particle number. -/
theorem unbounded_plateau (L : ℕ) (t U : ℝ) (ht : 0 < t) (hg : 6*(3+2*Real.sqrt 2) < U/t) :
    let g := U/t
    let b := Real.sqrt (g^2-36*g+36)
    let μ := (g-6)/2
    0 < b ∧ b ≤ charge L g ∧ t*b ≤ t*charge L g ∧
    (∀ k : ℕ, μ*((k:ℝ)-sites L) + b/2 * |(k:ℝ)-sites L| ≤ E L k g - E L (sites L) g) ∧
    ∀ m, |m-μ| < b/2 → ∀ k : ℕ, k ≠ sites L →
      E L (sites L) g - m * sites L < E L k g - m * k := by sorry

/-- Exact finite-volume gap inequalities for all `g > 0`: strict monotonicity of the addition
costs, strict positivity of the charge gap, strict dominance of the neutral gap over the charge
gap, attainment of the first excited level, and the exact all-sector grand-canonical plateau. -/
theorem exact_gaps (L : ℕ) {g : ℝ} (hg : 0 < g) :
    let n := sites L
    let μ := (addCost L (n-1) g + addCost L n g)/2
    StrictMono (fun k => addCost L k g) ∧
    0 < charge L g ∧ charge L g < neutral L g ∧
    (∃ i, E L n g < energies L n g i ∧ neutral L g = energies L n g i - E L n g ∧
      ∀ j, E L n g < energies L n g j → energies L n g i ≤ energies L n g j) ∧
    (∀ k : ℕ, μ*((k:ℝ)-n) + charge L g/2 * |(k:ℝ)-n| ≤ E L k g - E L n g) ∧
    ∀ m, |m-μ| < charge L g/2 → ∀ k : ℕ, k ≠ n →
      E L n g - m * n < E L k g - m * k := by sorry

/-- Uniform exponential spatial decay of the zero-temperature one-body density matrix in periodic
graph distance and `O(V⁻¹)` vanishing of the condensate fraction for `g > 6 (3 + 2 √2)`. -/
theorem spatial_decay {g : ℝ} (hg : 6*(3+2*Real.sqrt 2) < g) :
    let μ := (g-6)/2
    let r := 12/(g-μ) + 6/μ
    0 < r ∧ r < 1 ∧
    (∀ L (x y : Site L), 0 ≤ gamma (sites L) g 0 x y ∧
      gamma (sites L) g 0 x y ≤ r^(∑ j, min (x j-y j).val (y j-x j).val) * 2) ∧
    (∀ L, q L (sites L) g 0 ≤ (2/(1-r))^3 * 2 / volume L) ∧
    Tendsto (fun L => q L (sites L) g 0) atTop (𝓝 0) := by sorry

/-- Zero-temperature unit-filling comparison across all periodic boxes of side length `L + 3`,
showing persistent order and stiffness for `0 < U / t ≤ 2⁻²⁶` and proving that the lower limit
of the condensate fraction fails to be real-analytic at some point in `[2⁻²⁶, 6 (3 + 2 √2)]`. -/
theorem phase_separation :
    (∀ (L : ℕ) (t U : ℝ), 0 < t → 0 < U/t → U/t ≤ 1/2^26 →
      let n := sites (L+1)
      4/5 ≤ q (L+1) n (U/t) 0 ∧ (∀ x y : Site (L+1), 3/5 ≤ gamma n (U/t) 0 x y) ∧
      ∀ j, 8/5 ≤ stiffness (L+1) n t U 0 j / t ∧
        stiffness (L+1) n t U 0 j / t = drude (L+1) n (U/t) 0 j ∧
        drude (L+1) n (U/t) 0 j ≤ 2) ∧
    ∃ c ∈ Set.Icc (1/2^26) (6*(3+2*Real.sqrt 2)),
      ¬ AnalyticAt ℝ (fun g => liminf (fun L : ℕ => q (L+1) (sites (L+1)) g 0) atTop) c := by sorry

/-- Zero-temperature insulating optical response for `U / t > 6 (3 + 2 √2)`: vanishing physical
stiffness and Drude weight, existence of a vaguely convergent subsequence of optical measures,
and absence of optical mass inside `(-δ, δ)` for every vague subsequential limit. -/
theorem insulating_response {t U : ℝ} (ht : 0 < t) (hg : 6*(3+2*Real.sqrt 2) < U/t)
    (j : ℕ → Axis) :
    let g := U/t
    let δ := Real.sqrt (g^2-36*g+36)
    let μ := fun L => optical L (sites L) g 0 (j L)
    (∀ L, 0 ≤ drude L (sites L) g 0 (j L) ∧
      drude L (sites L) g 0 (j L) = stiffness L (sites L) t U 0 (j L) / t ∧
      μ L {0} = ENNReal.ofReal (drude L (sites L) g 0 (j L)) ∧ μ L Set.univ ≤ 2) ∧
    Tendsto (fun L => stiffness L (sites L) t U 0 (j L)) atTop (𝓝 0) ∧
    Tendsto (fun L => drude L (sites L) g 0 (j L)) atTop (𝓝 0) ∧
    (∃ ν : MeasureTheory.FiniteMeasure ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Spectra.Converges (μ ∘ φ) ν) ∧
    ∀ (ν : MeasureTheory.FiniteMeasure ℝ) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      Spectra.Converges (μ ∘ φ) ν → (ν : MeasureTheory.Measure ℝ) (Set.Ioo (-δ) δ) = 0 := by sorry

/-- Zero-temperature conducting optical response on the weak-coupling side `0 < g ≤ 2⁻²⁶`:
existence of a vaguely convergent subsequence of optical measures and persistence of a
zero-frequency Drude atom of weight at least `8 / 5` in every vague limit. -/
theorem conducting_response {g : ℝ} (hg : 0 < g) (hs : g ≤ 1/2^26) (j : ℕ → Axis) :
    let μ := fun L => optical (L+1) (sites (L+1)) g 0 (j L)
    (∃ ν : MeasureTheory.FiniteMeasure ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Spectra.Converges (μ ∘ φ) ν) ∧
    ∀ (ν : MeasureTheory.FiniteMeasure ℝ) (φ : ℕ → ℕ), Spectra.Converges (μ ∘ φ) ν →
      ENNReal.ofReal (8/5) ≤ (ν : MeasureTheory.Measure ℝ) {0} := by sorry

/-- Properties of the zero-temperature one-body density matrix for every `N > 0`: positive
semidefiniteness, trace `N`, strict entrywise positivity, and maximality of the constant mode
over all complex single-particle wavefunctions. -/
theorem condensate_mode (L N : ℕ) (hn : 0 < N) (g : ℝ) :
    let Γ := Matrix.of (gamma (L := L) N g 0)
    let u := fun _ : Site L => (Real.sqrt (volume L))⁻¹
    Γ.PosSemidef ∧ Γ.trace = N ∧ (∀ x y, 0 < Γ x y) ∧ q L N g 0 ∈ Set.Icc 0 1 ∧
    u ⬝ᵥ u = 1 ∧ Γ *ᵥ u = (q L N g 0 * N) • u ∧
    ∀ w : Site L → ℂ, (star w ⬝ᵥ Γ.map Complex.ofReal *ᵥ w).re ≤
      q L N g 0 * N * (star w ⬝ᵥ w).re := by sorry

/-- Exact finite-volume linear-response identities at zero temperature for every `N > 0`:
strict positivity of the Peierls twist curvature and Drude atom, equality `D = Υ / t`,
the Cauchy representation of the complex conductivity, and the imaginary-axis pole limit. -/
theorem finite_optics (L N : ℕ) (hn : 0 < N) (t U : ℝ) (ht : 0 < t) (j : Axis) :
    let g := U/t
    let F := freePhysical L N t U 0 j
    let D := drude L N g 0 j
    let μ := optical L N g 0 j
    HasDerivAt F 0 0 ∧ HasDerivAt (deriv F) (t * D * volume L / (L+2:ℝ)^2) 0 ∧
    0 < stiffness L N t U 0 j ∧ 0 < D ∧ D = stiffness L N t U 0 j / t ∧
    μ {0} = ENNReal.ofReal D ∧
    (∀ z : ℂ, 0 < z.im → conductivity L N g 0 j z = ∫ w, Complex.I / (z - w) ∂μ) ∧
    Tendsto (fun r : ℝ => (r:ℂ) * conductivity L N g 0 j (r * Complex.I))
      (𝓝[>] 0) (𝓝 (D:ℂ)) := by sorry

/-- Full Fock-space grand-canonical gap theorem over all unbounded site occupations and all
normalized complex superpositions of finite grand energy: the unit-filling ground state minimizes
the grand energy if and only if the chemical potential lies in the finite-box plateau, and on
that plateau achieves optimal spectral margin equal to the distance to the nearer endpoint. -/
theorem grand_gap (L : ℕ) {g : ℝ} (hg : 0 < g) (m : ℝ) :
    let n := sites L
    let e := E L n g - m*n
    let d := min (m - addCost L (n-1) g) (addCost L n g - m)
    let W := fun (z : (k : ℕ) → Fock L k → ℂ) k => (star (z k) ⬝ᵥ z k).re
    let F := fun (z : (k : ℕ) → Fock L k → ℂ) k => (star (z k) ⬝ᵥ (H L k g).map Complex.ofReal *ᵥ z k).re - m*k*W z k
    let P := fun (z : (k : ℕ) → Fock L k → ℂ) =>
      (star (z n) ⬝ᵥ (state L n g 0).map Complex.ofReal *ᵥ z n).re
    Function.Bijective (fun s : (Σ k, Fock L k) => occ s.2) ∧
    (∀ (v : (Site L → ℕ) → ℂ) r, HasSum (fun a => ‖v a‖^2) r ↔
      HasSum (fun k => ∑ i : Fock L k, ‖v (occ i)‖^2) r) ∧
    (∃ z, HasSum (W z) 1 ∧ HasSum (F z) e) ∧
    (∃ k, (k+1 = n ∨ k = n+1) ∧ E L k g - m*k = e+d) ∧
    (0 ≤ d ↔ ∀ z b, HasSum (W z) 1 → HasSum (F z) b → e ≤ b) ∧
    (0 ≤ d → ∀ z b, HasSum (W z) 1 → HasSum (F z) b →
      P z ∈ Set.Icc 0 1 ∧ e+d*(1-P z) ≤ b) := by sorry

/-! ## Sharp strong-coupling threshold `g ≥ 1547 / 50` -/

/-- Volume-uniform Mott plateau for all `U / t ≥ 1547 / 50`: a single closed chemical-potential
interval `[a, b] ⊂ (0, g)` of width strictly exceeding `123181 / 10⁶` lies strictly inside the
charge and neutral gaps at every periodic box of side length `L + 2 ≥ 2` and minimizes the grand
energy against every nonnegative total particle number. -/
theorem mott_plateau (t U : ℝ) (ht : 0 < t) (hg : 1547/50 ≤ U/t) :
    let g := U/t
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < g ∧ 123181/10^6 < b-a ∧ ∀ L : ℕ,
      b-a < charge L g ∧ charge L g < neutral L g ∧
      t*(123181/10^6) < t*charge L g ∧ t*charge L g < t*neutral L g ∧
      (∀ k : ℕ, (a+b)/2*((k:ℝ)-sites L) + (b-a)/2*|(k:ℝ)-sites L| ≤
        E L k g - E L (sites L) g) ∧
      ∀ m ∈ Set.Icc a b, ∀ k : ℕ, k ≠ sites L →
        E L (sites L) g - m * sites L < E L k g - m * k := by sorry

/-- Coupling- and volume-uniform exponential spatial decay of the zero-temperature one-body
density matrix across the entire half-line `g ≥ 1547 / 50`, together with vanishing condensate
fraction and Drude weight even along arbitrary box-dependent sequences `g L ≥ 1547 / 50` and
axes `j L`. -/
theorem mott_clustering :
    (∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ g : ℝ, 1547/50 ≤ g → ∀ L,
      (∀ x y : Site L, 0 ≤ gamma (sites L) g 0 x y ∧
        gamma (sites L) g 0 x y ≤ C * r^(∑ j, min (x j-y j).val (y j-x j).val)) ∧
      q L (sites L) g 0 ≤ C * (2/(1-r))^3 / volume L) ∧
    ∀ (g : ℕ → ℝ), (∀ L, 1547/50 ≤ g L) → ∀ j : ℕ → Axis,
      Tendsto (fun L => q L (sites L) (g L) 0) atTop (𝓝 0) ∧
      Tendsto (fun L => drude L (sites L) (g L) 0 (j L)) atTop (𝓝 0) := by sorry

/-- Zero-temperature insulating response for all `U / t ≥ 1547 / 50`: vanishing condensate
fraction, physical stiffness, and Drude weight, existence of a vaguely convergent subsequence of
optical measures, and an open optical gap `(-123181 / 10⁶, 123181 / 10⁶)` in every vague limit. -/
theorem mott_response {t U : ℝ} (ht : 0 < t) (hg : 1547/50 ≤ U/t) (j : ℕ → Axis) :
    let g := U/t
    let δ : ℝ := 123181/10^6
    let μ := fun L => optical L (sites L) g 0 (j L)
    (∀ L, 0 ≤ drude L (sites L) g 0 (j L) ∧
      drude L (sites L) g 0 (j L) = stiffness L (sites L) t U 0 (j L) / t ∧
      μ L {0} = ENNReal.ofReal (drude L (sites L) g 0 (j L)) ∧ μ L Set.univ ≤ 2) ∧
    Tendsto (fun L => q L (sites L) g 0) atTop (𝓝 0) ∧
    Tendsto (fun L => stiffness L (sites L) t U 0 (j L)) atTop (𝓝 0) ∧
    Tendsto (fun L => drude L (sites L) g 0 (j L)) atTop (𝓝 0) ∧
    (∃ ν : MeasureTheory.FiniteMeasure ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Spectra.Converges (μ ∘ φ) ν) ∧
    ∀ (ν : MeasureTheory.FiniteMeasure ℝ) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      Spectra.Converges (μ ∘ φ) ν → (ν : MeasureTheory.Measure ℝ) (Set.Ioo (-δ) δ) = 0 := by sorry

/-- Zero-temperature unit-filling phase transition across the common boxes of side length
`L + 3`: weak coupling `0 < U / t ≤ 2⁻²⁶` exhibits uniform condensation and stiffness, strong
coupling `U / t ≥ 1547 / 50` is insulating, and the lower limit of the condensate fraction fails
to be real-analytic at some point in `[2⁻²⁶, 1547 / 50]`. Neither uniqueness of the critical
point nor nonanalyticity of the fixed-density energy is asserted. -/
theorem unit_filling_transition :
    (∀ (L : ℕ) (t U : ℝ), 0 < t → 0 < U/t → U/t ≤ 1/2^26 →
      let n := sites (L+1)
      4/5 ≤ q (L+1) n (U/t) 0 ∧ (∀ x y : Site (L+1), 3/5 ≤ gamma n (U/t) 0 x y) ∧
      ∀ j, 8/5 ≤ stiffness (L+1) n t U 0 j / t ∧
        stiffness (L+1) n t U 0 j / t = drude (L+1) n (U/t) 0 j ∧
        drude (L+1) n (U/t) 0 j ≤ 2) ∧
    (∀ (t U : ℝ), 0 < t → 1547/50 ≤ U/t → ∀ j : ℕ → Axis,
      Tendsto (fun L => q (L+1) (sites (L+1)) (U/t) 0) atTop (𝓝 0) ∧
      Tendsto (fun L => stiffness (L+1) (sites (L+1)) t U 0 (j L)) atTop (𝓝 0) ∧
      Tendsto (fun L => drude (L+1) (sites (L+1)) (U/t) 0 (j L)) atTop (𝓝 0)) ∧
    ∃ c ∈ Set.Icc (1/2^26) (1547/50),
      ¬ AnalyticAt ℝ (fun g => liminf (fun L : ℕ => q (L+1) (sites (L+1)) g 0) atTop) c := by sorry

end Mott
