module

/- Adapted for periodic cubic side lengths starting at two from cubic-bose-hubbard-bec-lean. See NOTICE. -/

public import Mathlib

/-!
# Canonical Bose–Hubbard model on a periodic cubic lattice

The lattice side length is `L + 2` throughout, and columns of `B` are the normalized
orbit sums over all particle labelings of a multiset of `N` sites. Here `g = U / t`
and `T = k_B T_phys / t`. Dimensionless energies, frequencies, and `D` are in units of `t`,
while the physical Hamiltonian, free energy, and stiffness retain the factor `t`.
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

/-- Sum of the N one-particle matrix units |x⟩⟨y|, restricted to symmetric tensors. -/
def hop (N : ℕ) (x y : Site L) : Op L N :=
  (B L N)ᵀ * (∑ i : Fin N, Matrix.of fun X Y : Labels L N =>
    if X i = x ∧ Function.update X i y = Y then (1 : ℝ) else 0) * B L N

def forward (L N : ℕ) (j : Axis) : Op L N :=
  ∑ x : Site L, hop N x (x + step L j)
def dia (L N : ℕ) (j : Axis) : Op L N := forward L N j + (forward L N j)ᵀ

/-- Multiply by i to obtain the Hermitian current. -/
def skew (L N : ℕ) (j : Axis) : Op L N := (forward L N j)ᵀ - forward L N j

def pairs (m : Fock L N) : ℝ :=
  (∑ x, (occ m x : ℝ) * (occ m x - (1 : ℝ))) / 2

def H (L N : ℕ) (g : ℝ) : Op L N :=
  diagonal (fun m => g * pairs m) - ∑ j, dia L N j
def physical (L N : ℕ) (t U : ℝ) : Op L N := t • H L N (U / t)

/-- Peierls phase a per bond along j, so the total twist is (L+2)a. -/
def twisted (L N : ℕ) (g : ℝ) (j : Axis) (a : ℝ) : COp L N :=
  (H L N g).map Complex.ofReal +
    ((1 - Real.cos a : ℝ) : ℂ) • (dia L N j).map Complex.ofReal +
    ((Real.sin a : ℂ) * Complex.I) • (skew L N j).map Complex.ofReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Lowest Rayleigh quotient of a Hermitian matrix. -/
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

/-- Real orthonormal eigenvectors as columns, suitable at zero twist. -/
def modes (L N : ℕ) (g : ℝ) : Op L N :=
  (H_hermitian L N g).eigenvectorUnitary
def energies (L N : ℕ) (g : ℝ) : Fock L N → ℝ := (H_hermitian L N g).eigenvalues

def factor (E : ι → ℝ) (T : ℝ) (i : ι) : ℝ :=
  if T = 0 then (if ∀ k, E i ≤ E k then 1 else 0) else Real.exp (-E i / T)
def prob (E : ι → ℝ) (T : ℝ) (i : ι) : ℝ := factor E T i / ∑ k, factor E T k

/-- Gibbs state, with the normalized lowest spectral projector at T=0. -/
def state (L N : ℕ) (g T : ℝ) : Op L N :=
  modes L N g * diagonal (prob (energies L N g) T) * (modes L N g)ᵀ

def avg (g T : ℝ) (A : Op L N) : ℝ := (state L N g T * A).trace
def gamma (N : ℕ) (g T : ℝ) (x y : Site L) : ℝ := avg g T (hop N x y)

/-- The constant mode has amplitude 1/√V at every site. -/
def q (L N : ℕ) (g T : ℝ) : ℝ :=
  (∑ x : Site L, ∑ y, gamma N g T x y) / (volume L * N)
def line (E : ι → ℝ) (T : ℝ) (J : Matrix ι ι ℝ) (i k : ι) : ℝ :=
  if E i = E k then 0 else (prob E T i - prob E T k) / (E k - E i) * (J i k)^2

/-- Optical atom in the two-sided convention Re σ = π dM.
The sum runs over ordered pairs and omits all equal-energy transitions. -/
def drude (L N : ℕ) (g T : ℝ) (j : Axis) : ℝ :=
  let J := (modes L N g)ᵀ * skew L N j * modes L N g
  (avg g T (dia L N j) - ∑ i, ∑ k, line (energies L N g) T J i k) / volume L

/-- Rectangular annihilation matrix from N+1 to N particles. -/
def ann (N : ℕ) (x : Site L) : Matrix (Fock L N) (Fock L (N+1)) ℝ :=
  Matrix.of fun m n => if x ::ₛ m = n then Real.sqrt (occ m x + (1:ℝ)) else 0

open MeasureTheory

def transition (g : ℝ) (i k : Fock L N) := energies L N g k - energies L N g i
def strength (g T : ℝ) (j : Axis) (i k : Fock L N) :=
  line (energies L N g) T ((modes L N g)ᵀ * skew L N j * modes L N g) i k / volume L

/-- Two-sided optical measure in units of t, with Re σ = π dM. -/
def optical (L N : ℕ) (g T : ℝ) (j : Axis) : Measure ℝ :=
  ENNReal.ofReal (drude L N g T j) • Measure.dirac 0 +
    ∑ i : Fock L N, ∑ k, ENNReal.ofReal (strength g T j i k) • Measure.dirac (transition g i k)

/-- Spatially uniform current response for Im z > 0. -/
def conductivity (L N : ℕ) (g T : ℝ) (j : Axis) (z : ℂ) :=
  let J := (modes L N g)ᵀ * skew L N j * modes L N g
  let p := prob (energies L N g) T
  Complex.I / z * (↑(avg g T (dia L N j) / volume L) + ∑ i, ∑ k,
    ↑((p i - p k) * (J i k)^2 / volume L) / (z - transition g i k))

def Spectra.Converges (a : ℕ → Measure ℝ) (ν : Measure ℝ) :=
  ∀ f : CompactlySupportedContinuousMap ℝ ℝ,
    Tendsto (fun n => ∫ x, f x ∂a n) atTop (𝓝 (∫ x, f x ∂ν))

/-- Side length is L+2. Energies are in units of the positive hopping. -/
def sites (L : ℕ) := (L+2)^3

def E (L N : ℕ) (g : ℝ) := sInf (Set.range (energies L N g))

def addCost (L N : ℕ) (g : ℝ) := E L (N+1) g - E L N g

def charge (L : ℕ) (g : ℝ) := E L (sites L+1) g + E L (sites L-1) g - 2 * E L (sites L) g

def neutral (L : ℕ) (g : ℝ) :=
  sInf {e | e ∈ Set.range (energies L (sites L) g) ∧ E L (sites L) g < e} - E L (sites L) g

end Mott
