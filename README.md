# Proof of the Superfluid-to-Mott Transition in the Three-Dimensional Soft-Core Bose–Hubbard Model

Consider the standard single-component, single-orbital soft-core Bose–Hubbard
model on the periodic three-dimensional simple cubic torus
$\Lambda_S = (\mathbb{Z} / S\mathbb{Z})^3$ of arbitrary integer side length
$S \ge 2$ and volume $V = S^3$:

$$
H_{\mathrm{phys}}
  = -t \sum_{x \in \Lambda_S} \sum_{j = 1}^{3}
      \bigl(b_{x + e_j}^\dagger b_x + b_x^\dagger b_{x + e_j}\bigr)
    + \frac{U}{2} \sum_{x \in \Lambda_S} n_x (n_x - 1),
\qquad t > 0.
$$

Each site carries one forward bond label along each of the three coordinate
axes together with its reverse (so at $S = 2$, both directed bond labels
connecting opposite sites are retained rather than collapsed). In every
$N$-particle canonical sector, the Hilbert space retains all nonnegative
integer site occupations summing to $N$ with no local occupation cutoff. Write
$g = U / t$ for the dimensionless interaction strength, $E_k$ for the lowest
$k$-particle energy in hopping units ($H = H_{\mathrm{phys}} / t$),
$A_k = E_{k+1} - E_k$ for the single-particle addition cost, and

$$
\frac{\Delta_{\mathrm{ch}}}{t} = E_{V+1} + E_{V-1} - 2 E_V,
\qquad
\frac{\Delta_{\mathrm{neu}}}{t} = E_{V,1} - E_V
$$

for the zero-temperature charge and neutral excitation gaps at exact
commensurate unit filling ($N = V$), where $E_{V,1}$ is the first excited
eigenvalue of $H$ in the $V$-particle sector. Let
$\gamma_{xy} = \langle b_x^\dagger b_y \rangle$ denote the zero-temperature
one-body density matrix, $q_0 = (V N)^{-1} \sum_{x, y} \gamma_{xy}$ the
zero-momentum condensate fraction, $\Upsilon_j = (S^2 / V) F_{\mathrm{phys}, j}''(0)$
the physical superfluid stiffness under a uniform boundary Peierls twist along
axis $j$, and $D_j = \Upsilon_j / t$ the zero-temperature two-sided optical
Drude weight (normalized by $\mathrm{Re}\thinspace\sigma_j = \pi\thinspace d\mathcal{M}_j$
in hopping units).

This formalization establishes four main groups of zero-temperature results at
unit filling in the exact untruncated model:

**1. Exact finite-volume gap inequalities and full Fock-space grand-canonical
gap ($g > 0$, all $S \ge 2$).** For every positive repulsion $g > 0$ and every
box side $S \ge 2$, the addition costs $A_k$ are strictly increasing in $k$,
the charge gap is strictly positive and strictly smaller than the neutral gap
($0 < \Delta_{\mathrm{ch}} < \Delta_{\mathrm{neu}}$), the first excited level
is attained, and the adjacent-sector chemical-potential interval
$[A_{V-1}, A_V]$ controls all particle numbers simultaneously (with strict
minimality on $(A_{V-1}, A_V)$; [`exact_gaps`](Challenge.lean#L185)). Over the
full unbounded Fock space of square-summable complex superpositions
$z = \bigoplus_{k = 0}^\infty z_k$ of finite grand-canonical energy $e$, the
unit-filling ground state minimizes $H - \mu \hat{N}$ if and only if
$\mu \in [A_{V-1}, A_V]$; whenever $\mu \in [A_{V-1}, A_V]$, the optimal
spectral margin $d(\mu) = \min(\mu - A_{V-1}, A_V - \mu) \ge 0$ satisfies
$e \ge E_V - \mu V + d(\mu)(1 - P_z)$, where $P_z \in [0, 1]$ is the projection
weight onto the unit-filling ground state ([`grand_gap`](Challenge.lean#L278)).

**2. Volume-uniform Mott plateau, clustering, and insulating optical gap
($g \ge 1547 / 50 = 30.94$, all $S \ge 2$).** Combining a canonical background
variational bound, open-line path switching and erasure, and four
kernel-checked finite-window endpoint certificates (widths $9$ and $13$), we
prove that for every $g = U / t \ge 1547 / 50$ there exists a single
volume-independent closed chemical-potential interval
$[a(g), b(g)] \subset (0, g)$ of width
$b(g) - a(g) > 123181 / 10^6$ such that for **every** side length $S \ge 2$
and **every** $k \in \mathbb{N}$,

$$
\frac{\Delta_{\mathrm{neu}}}{t}
  \gt \frac{\Delta_{\mathrm{ch}}}{t}
  \gt b(g) - a(g)
  \gt \frac{123181}{10^6},
\qquad
E_k - \mu k \gt E_V - \mu V
\quad (\mu \in [a(g), b(g)],\; k \ne V)
$$

([`mott_plateau`](Challenge.lean#L301)). In the proof, $[a(g), b(g)]$ is
realized explicitly by $a(g) = a_0 + s_0 (g - 1547 / 50)$ and
$b(g) = a(g) + 0.1231855716281088$ with exact rational constants $a_0, s_0$
(defined in [`Mott/Rates.lean`](Mott/Rates.lean#L77) and verified in
[`scripts/WindowCheck.lean`](scripts/WindowCheck.lean)). Moreover,
there exist constants $C > 0$ and $0 < r < 1$ uniform across **all**
$g \ge 1547 / 50$ and **all** $S \ge 2$ such that

$$
0 \le \gamma_{xy} \le C r^{\mathrm{dist}(x, y)},
\qquad
q_0 \le \frac{C (2 / (1 - r))^3}{V},
$$

so $q_0 \to 0$ and $D_j \to 0$ as $S \to \infty$ even along arbitrary
box-dependent sequences $g_S \ge 1547 / 50$ and axes $j_S$
([`mott_clustering`](Challenge.lean#L315)). At fixed $t > 0$ and
$U / t \ge 1547 / 50$, the physical stiffness $\Upsilon_j$ and Drude weight
$D_j$ vanish in the thermodynamic limit, the optical measures $\mathcal{M}_j$
admit a vaguely convergent subsequence, and **every** vague subsequential limit
$\nu$ satisfies $\nu\bigl((-123181 / 10^6,\thinspace 123181 / 10^6)\bigr) = 0$
([`mott_response`](Challenge.lean#L327)).

**3. Enumeration-free strong-coupling plateau and response
($g > 6(3 + 2\sqrt{2}) \approx 34.9706$, all $S \ge 2$).** Without any
generated finite-window certificates, the same open-line comparison proves the
explicit charge-gap lower bound $\Delta_{\mathrm{ch}} / t \ge \sqrt{g^2 - 36 g + 36}$
around $\mu = (g - 6) / 2$, strict all-sector grand-canonical minimality,
exponential decay with explicit rate $r(g) = 12 / (g - \mu) + 6 / \mu < 1$,
vanishing condensate fraction and stiffness, and an open optical gap
$(-\sqrt{g^2 - 36 g + 36},\thinspace \sqrt{g^2 - 36 g + 36})$ in every vague
optical limit ([`line_exclusion`](Challenge.lean#L167),
[`unbounded_plateau`](Challenge.lean#L173),
[`spatial_decay`](Challenge.lean#L198),
[`insulating_response`](Challenge.lean#L223)).

**4. Zero-temperature phase transition at unit filling ($S \ge 3$).** On the
common periodic cubic boxes of side length $S = L + 3 \ge 3$ at exact unit
filling and $T = 0$, specializing the weak-coupling theorem `BH.uniform_order`
adapted from [`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)
(Zenodo: [10.5281/zenodo.25576090](https://doi.org/10.5281/zenodo.25576090))
establishes uniform condensation ($q_0 \ge 4 / 5$, $\gamma_{xy} \ge 3 / 5$),
positive stiffness and Drude weight ($8 / 5 \le \Upsilon_j / t = D_j \le 2$),
and a surviving zero-frequency optical atom $\nu(\lbrace 0 \rbrace) \ge 8 / 5$
for every $0 < g \le 2^{-26}$ ([`conducting_response`](Challenge.lean#L241)).
Contrasting the weak- and strong-coupling regimes on the same boxes proves that
the lower limit $g \mapsto \liminf_{S \to \infty} q_0(S, g)$ fails to be
real-analytic at some point $c \in [2^{-26}, 1547 / 50]$
([`unit_filling_transition`](Challenge.lean#L347)), and independently at some
point in $[2^{-26}, 6(3 + 2\sqrt{2})]$ without enumeration
([`phase_separation`](Challenge.lean#L210)).

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Verified theorems

All fifteen public theorems are listed in [`comparator.json`](comparator.json)
and independently specified in [`Challenge.lean`](Challenge.lean) inside the
`Mott` namespace. [`Challenge.lean`](Challenge.lean) imports only pinned
`Mathlib` (361 lines, 20,853 bytes) and places a single intentional `by sorry`
placeholder at each of the fifteen theorem slots (while proving the auxiliary
Hermiticity lemma `H_hermitian` needed to define the eigenbasis).
[`Solution.lean`](Solution.lean) proves all fifteen targets from
[`BH/`](BH/) and [`Mott/`](Mott/) (together with the four externally generated
window-certificate modules imported via [`Mott/Threshold.lean`](Mott/Threshold.lean)
for the last four theorems), never imports `Challenge.lean`, contains zero
`sorry` placeholders, and depends solely on Lean's three standard axioms
(`propext`, `Classical.choice`, and `Quot.sound`).

### Enumeration-free theorems (11 targets)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`sector_model`](Challenge.lean#L153) | Characterizes the exact $N$-particle symmetric Fock sector with no local cutoff, retains both bond labels at $S = 2$, identifies `physical` and `annᵀ * ann = hop`, and proves existence, strict positivity, and uniqueness of the ground eigenvector. | [Solution](Solution.lean#L25) |
| [`line_exclusion`](Challenge.lean#L167) | For every $g \ge 6$, side $S \ge 2$, and particle number $N$, proves $g^2 - 36 g + 36 \le (2 A_N - (g - 6))^2$ (excluding a nonempty open interval around $(g - 6) / 2$ whenever $g > 6(3 + 2\sqrt{2}) \approx 34.9706$). | [Solution](Solution.lean#L49) |
| [`unbounded_plateau`](Challenge.lean#L173) | For $g > 6(3 + 2\sqrt{2})$, proves the explicit charge-gap bound $\Delta_{\mathrm{ch}} / t \ge \sqrt{g^2 - 36 g + 36}$ and strict grand-canonical minimality of unit filling against all $k \in \mathbb{N}$ across the open interval centered at $(g - 6) / 2$. | [Solution](Solution.lean#L55) |
| [`exact_gaps`](Challenge.lean#L185) | For every $g > 0$ and $S \ge 2$, proves strict monotonicity of $k \mapsto A_k$, $0 < \Delta_{\mathrm{ch}} < \Delta_{\mathrm{neu}}$, attainment of the first excited eigenvalue, and the exact finite-volume grand-canonical plateau across all $k \in \mathbb{N}$. | [Solution](Solution.lean#L70) |
| [`spatial_decay`](Challenge.lean#L198) | For $g > 6(3 + 2\sqrt{2})$, proves uniform exponential decay $0 \le \gamma_{xy} \le 2 r(g)^{\mathrm{dist}(x, y)}$ with $r(g) = 12 / (g - \mu) + 6 / \mu < 1$, $q_0 \le 2 (2 / (1 - r))^3 / V$, and $q_0 \to 0$. | [Solution](Solution.lean#L85) |
| [`phase_separation`](Challenge.lean#L210) | On common periodic cubic boxes of side $S = L + 3 \ge 3$ at unit filling and $T = 0$, proves uniform order and stiffness for $0 < g \le 2^{-26}$ and nonanalyticity of $\liminf_{L \to \infty} q_0$ at some point in $[2^{-26}, 6(3 + 2\sqrt{2})]$. | [Solution](Solution.lean#L99) |
| [`insulating_response`](Challenge.lean#L223) | For $g > 6(3 + 2\sqrt{2})$, proves $\Upsilon_j \to 0$, $D_j \to 0$, existence of a vaguely convergent subsequence of optical measures, and zero optical mass on $(-\delta, \delta)$ with $\delta = \sqrt{g^2 - 36 g + 36}$ in every vague limit. | [Solution](Solution.lean#L112) |
| [`conducting_response`](Challenge.lean#L241) | For $0 < g \le 2^{-26}$ on sides $S = L + 3 \ge 3$ at unit filling and $T = 0$, proves existence of a vaguely convergent optical subsequence and persistence of a zero-frequency atom $\nu(\lbrace 0 \rbrace) \ge 8 / 5$ in every vague limit. | [Solution](Solution.lean#L138) |
| [`condensate_mode`](Challenge.lean#L251) | For every $N > 0$, proves that $\gamma$ is positive semidefinite with trace $N$ and strictly positive entries, $q_0 \in [0, 1]$, and the constant mode $u_0(x) = V^{-1/2}$ is an eigenvector of $\gamma$ with eigenvalue $q_0 N$ maximizing the one-body Rayleigh quotient over all complex vectors. | [Identities](Mott/Identities.lean#L20) |
| [`finite_optics`](Challenge.lean#L262) | For every $N > 0$ and $t > 0$, proves $F'(0) = 0$, $F''(0) = t D_j V / S^2$, strict positivity $0 < D_j = \Upsilon_j / t$ in finite volume, $\mathcal M_j(\lbrace 0 \rbrace) = D_j$, the Cauchy conductivity representation, and $\lim_{\eta \downarrow 0} \eta \sigma_j(i \eta) = D_j$. | [Identities](Mott/Identities.lean#L33) |
| [`grand_gap`](Challenge.lean#L278) | For every $g > 0$, establishes the bijection between $\Sigma_k \mathrm{Fock}(L, k)$ and all unbounded occupations $\Lambda_S \to \mathbb{N}$, $\ell^2$ norm decomposition, attainment of the adjacent-sector excitation margin $d(\mu)$, equivalence of $d(\mu) \ge 0$ with grand-energy minimality over all finite-energy complex superpositions, and (whenever $d(\mu) \ge 0$) the spectral-gap lower bound $e \ge E_V - \mu V + d(\mu)(1 - P_z)$. | [GrandGap](Mott/GrandGap.lean#L124) |

### Sharp-threshold theorems at $g \ge 1547 / 50$ (4 targets)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`mott_plateau`](Challenge.lean#L301) | For all $g = U / t \ge 1547 / 50$, constructs a volume-uniform closed interval $[a, b] \subset (0, g)$ with $b - a > 123181 / 10^6$ satisfying $\Delta_{\mathrm{neu}} / t > \Delta_{\mathrm{ch}} / t > b - a$ and strict grand-canonical minimality of unit filling against every $k \in \mathbb{N}$ at every side $S \ge 2$. | [Solution](Solution.lean#L161) |
| [`mott_clustering`](Challenge.lean#L315) | Establishes constants $C > 0$ and $0 < r < 1$ uniform over all $g \ge 1547 / 50$ and all $S \ge 2$ for exponential decay of $\gamma_{xy}$ and $q_0 \le C (2 / (1 - r))^3 / V$, and proves $q_0 \to 0$ and $D_j \to 0$ even along arbitrary box-dependent sequences $g_L \ge 1547 / 50$ and axes $j_L$. | [Solution](Solution.lean#L176) |
| [`mott_response`](Challenge.lean#L327) | For fixed $t > 0$ and $U / t \ge 1547 / 50$, proves $q_0 \to 0$, $\Upsilon_j \to 0$, $D_j \to 0$, existence of a vaguely convergent optical subsequence, and an open optical gap $(-123181 / 10^6,\thinspace 123181 / 10^6)$ in every vague subsequential limit. | [Solution](Solution.lean#L189) |
| [`unit_filling_transition`](Challenge.lean#L347) | On the common periodic cubic boxes of side $S = L + 3 \ge 3$ at unit filling and $T = 0$, establishes uniform condensation and stiffness for $0 < U / t \le 2^{-26}$, vanishing $q_0$, $\Upsilon_j$, and $D_j$ for $U / t \ge 1547 / 50$, and nonanalyticity of $\liminf_{L \to \infty} q_0$ at some point in $[2^{-26}, 1547 / 50]$. | [Solution](Solution.lean#L210) |

### Post-build corollaries

Four standalone Lean check files in [`scripts/`](scripts/) derive additional
quantitative corollaries directly from the compiled modules without adding any
extra hypotheses:

- [`scripts/WindowCheck.lean`](scripts/WindowCheck.lean) — checks the exact
  rational affine expressions for `left g` and `right g` (width
  $0.1231855716281088$, excess $178579223 / 39062500000000$ over
  $123181 / 10^6$).
- [`scripts/EndpointChecks.lean`](scripts/EndpointChecks.lean) — trims each
  edge of $[a(g), b(g)]$ inward by $d_0 = 0.0000022858140544$ to obtain a
  closed subinterval of exact width $123181 / 10^6$ on which the
  grand-canonical excitation margin exceeds $d_0$ uniformly in volume, giving
  $E_k - \mu k \ge E_V - \mu V + d_0 \lvert k - V \rvert$ and
  $e \ge E_V - \mu V + d_0 (1 - P_z)$ for all normalized complex superpositions.
- [`scripts/Spacetime.lean`](scripts/Spacetime.lean) — proves simultaneous
  space-and-imaginary-time exponential decay
  $0 \le G^\pm_{xy}(\tau) \le C r^{\mathrm{dist}(x, y)} e^{-\varepsilon \tau}$
  for both particle and hole Green's functions (with $\varepsilon = 0.0615927858140544$
  at the midpoint, $\varepsilon = d_0$ throughout the closed subinterval of
  width $123181 / 10^6$, and independently $\varepsilon = \sqrt{g^2 - 36 g + 36} / 4$
  for $g > 6(3 + 2\sqrt{2}) \approx 34.9706$).
- [`scripts/DensityCheck.lean`](scripts/DensityCheck.lean) — proves that on
  the same closed subinterval, for any sequence of couplings $g_L \ge 1547 / 50$,
  chemical potentials $\mu_L$, and normalized full-Fock complex states $z_L$
  whose excess grand energy per site vanishes as $L \to \infty$, the particle
  density converges to $1$ in mean absolute deviation
  ($\langle \lvert \hat{N} / V - 1 \rvert \rangle \to 0$) without assuming
  finite mean particle number or a uniform particle-number cutoff.

## Reading the specification

Throughout [`Challenge.lean`](Challenge.lean), the natural-number parameter
`L : ℕ` encodes the periodic cubic side length $S = L + 2 \ge 2$ (so
`sites L = (L + 2)^3 = V`), and theorems comparing with the weak-coupling
library pass `L + 1` to encode $S = L + 3 \ge 3$.

| Component | Meaning |
| --- | --- |
| [Lattice and Fock sector](Challenge.lean#L24) | `Axis := Fin 3`, `Site L := Axis → ZMod (L + 2)`, and `Fock L N := Sym (Site L) N` (unrestricted site occupations summing to $N$). `B L N` maps each multiset to its normalized orbit sum over `Labels L N`. |
| [Hamiltonian and ladder operators](Challenge.lean#L45) | `hop N x y` compresses $\sum_i \lvert x \rangle_i \langle y \rvert_i$ to `Fock L N`. `forward` sums hops along `+step L j`, `dia = forward + forwardᵀ`, `skew = forwardᵀ - forward` (so $J = i\thinspace\texttt{skew}$), `H` is $H_{\mathrm{phys}} / t$, `physical` restores $t$, and `ann N x` is the rectangular annihilation matrix from $N + 1$ to $N$ particles. |
| [Peierls twist and stiffness](Challenge.lean#L64) | `twisted L N g j a` attaches Peierls phase $a = \varphi / (L + 2)$ per bond along axis $j$ (total twist $\varphi$). At $T = 0$, `free 0 A` is the lowest complex Rayleigh quotient `bottom A`, `freePhysical` multiplies by $t$, and `stiffness` computes $(L + 2)^2 F_{\mathrm{phys}}''(0) / V$. |
| [Ground state and one-body kernel](Challenge.lean#L89) | `modes` and `energies` are the real orthonormal eigenbasis and eigenvalues of `H`. At $T = 0$, `state L N g 0` is the normalized lowest spectral projector, `gamma` is $\langle b_x^\dagger b_y \rangle$, and `q` is the zero-momentum condensate fraction for $N > 0$ (returning $0$ at $N = 0$ by Lean's division convention; every theorem involving `q` assumes $N > 0$ or $N = V \ge 8$). |
| [Optical measure and gaps](Challenge.lean#L112) | Working in hopping units ($\mathrm{Re}\thinspace\sigma = \pi\thinspace d\mathcal{M}$), `drude` is the zero-frequency optical atom, `optical` is the two-sided spectral measure, `conductivity` is the uniform response for $\mathrm{Im}\thinspace z > 0$, `Spectra.Converges` is vague convergence, and `E`, `addCost`, `charge`, `neutral` define the canonical ground energy, addition cost, charge gap, and neutral gap. |

### Scope and explicit non-claims

To keep the formal statements transparent, we record what is **not** claimed:

1. **No critical-point uniqueness or fixed-density energy singularity.**
   `unit_filling_transition` and `phase_separation` prove that
   $g \mapsto \liminf_{S \to \infty} q_0(S, g)$ fails to be real-analytic at
   some point in $[2^{-26}, 1547 / 50]$ (and in $[2^{-26}, 6(3 + 2\sqrt{2})]$
   without enumeration). They do not claim uniqueness of the critical coupling,
   existence of $\lim_{S \to \infty} q_0(S, g)$ at intermediate couplings, or
   nonanalyticity of the unit-filling ground-state energy density.
2. **Order of limits.** Twist derivatives, ground-state projections, and the
   imaginary-axis conductivity limit $\eta \downarrow 0$ are taken at fixed
   finite volume first, followed by $S \to \infty$.
3. **External certificate generation for $g \ge 1547 / 50$.** The four
   sharp-threshold theorems depend on four finite-window endpoint certificates
   (`FarLow`, `FarHigh` of width $9$; `Low`, `High` of width $13$) comprising
   1,872 generated Lean modules (~5.48 GB of generated source and witness
   bytes). Those generated files are excluded from Git and reconstructed outside
   the repository by [`scripts/full.sh`](scripts/full.sh); the untrusted C++
   and Python proposal tools play no role in logical soundness, because Lean
   verifies every integer inequality inside the kernel via `decide +kernel`.

## How the proof works

The proof combines 22 weak-coupling modules in [`BH/`](BH/) (reproduced from
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean))
with 257 strong-coupling and finite-volume modules in [`Mott/`](Mott/),
organized into six main stages (detailed in [`docs/Proof.md`](docs/Proof.md)):

1. **Exact finite-volume basis, two-copy color rotation, and full Fock-space
   gap.** [`Mott/Model.lean`](Mott/Model.lean),
   [`Mott/Ground.lean`](Mott/Ground.lean), and
   [`Mott/Ladder.lean`](Mott/Ladder.lean) establish the untruncated symmetric
   sector and simple strictly positive ground state at every side $S \ge 2$.
   Rotating two copies of the system in [`Mott/Strict.lean`](Mott/Strict.lean)
   and [`Mott/Excited.lean`](Mott/Excited.lean) proves
   $2 E_{k+1} < E_k + E_{k+2} < E_{k+1} + E_{k+1, j}$ for all $g > 0$, yielding
   strict monotonicity of $A_k$, $\Delta_{\mathrm{neu}} > \Delta_{\mathrm{ch}} > 0$,
   and the full Fock-space grand-canonical gap theorem in
   [`Mott/GrandGap.lean`](Mott/GrandGap.lean).
2. **Regulated resolvent expansion and unified open-line comparison.**
   [`Mott/Chronicle.lean`](Mott/Chronicle.lean) and
   [`Mott/Residue.lean`](Mott/Residue.lean) expand regulated resolvents as
   nonnegative chronological hop series. Wiring switches and erasure
   ([`Mott/Funds.lean`](Mott/Funds.lean), [`Mott/Switch.lean`](Mott/Switch.lean),
   [`Mott/Erasure.lean`](Mott/Erasure.lean)) separate a single open particle or
   hole line from the closed background without imposing any local occupation
   cap, while [`Mott/Background.lean`](Mott/Background.lean) bounds the
   constrained canonical background via local variational site release.
   Continuation from the atomic limit ([`Mott/Contact.lean`](Mott/Contact.lean),
   [`Mott/Resolvent.lean`](Mott/Resolvent.lean)) rules out first contact with
   either charge pole.
3. **Enumeration-free bound ($g > 6(3 + 2\sqrt{2}) \approx 34.9706$).** Dropping background
   constraints in [`Mott/Dial.lean`](Mott/Dial.lean),
   [`Mott/Bare.lean`](Mott/Bare.lean), and
   [`Mott/Ordinary.lean`](Mott/Ordinary.lean) yields a one-step walk cost
   $12 / (g - \mu) + 6 / \mu < 1$ across the open interval of width
   $\sqrt{g^2 - 36 g + 36}$ around $(g - 6) / 2$, closing all eleven
   enumeration-free targets directly.
4. **Finite-window dynamic programming and sharp threshold ($g \ge 1547 / 50$).**
   [`Mott/Cuts.lean`](Mott/Cuts.lean)–[`Mott/Universal.lean`](Mott/Universal.lean)
   reformulate the time-ordered return integral as a submultiplicative
   event-subset recurrence on labeled walks, and
   [`Mott/Window.lean`](Mott/Window.lean) lifts a finite-window inequality to
   direction averages of **arbitrary** length. Four endpoint certificates
   (`FarLow`, `FarHigh`, `Low`, `High`), checked in the Lean kernel using
   packed 120-bit lanes and signed axis-permutation symmetry
   ([`Mott/Stencil.lean`](Mott/Stencil.lean),
   [`Mott/BridgeDP.lean`](Mott/BridgeDP.lean),
   [`Mott/Bundle.lean`](Mott/Bundle.lean),
   [`Mott/Iterate.lean`](Mott/Iterate.lean)), interpolate across the entire
   closed strip $[a(g), b(g)]$ for all $g \ge 1547 / 50$
   ([`Mott/Range.lean`](Mott/Range.lean), [`Mott/Rates.lean`](Mott/Rates.lean),
   [`Mott/Strong.lean`](Mott/Strong.lean),
   [`Mott/Threshold.lean`](Mott/Threshold.lean)).
5. **Equal-time clustering, stiffness, and optical gap.** A first-moment sum
   rule ([`Mott/SumRule.lean`](Mott/SumRule.lean)) transfers integrated
   resolvents to equal-time one-body correlations; branching at $g = 36$
   removes all $g$-dependence from $(C, r)$
   ([`Mott/Uniform.lean`](Mott/Uniform.lean)). Combining the two-copy connected
   four-point inequality ([`Mott/Replica.lean`](Mott/Replica.lean)) with a
   two-cut current representation ([`Mott/Sections.lean`](Mott/Sections.lean),
   [`Mott/Separated.lean`](Mott/Separated.lean)) proves exponential decay of
   $D_j = \Upsilon_j / t$ in the side length $S$ and opens the optical gap in
   every vague limit ([`Mott/Consequences.lean`](Mott/Consequences.lean)).
6. **Weak-coupling specialization and unit-filling phase transition.**
   [`Mott/Change.lean`](Mott/Change.lean) verifies definitional agreement on
   common boxes $S = L + 3 \ge 3$ with `BH/Weak.lean` (`BH.uniform_order` at
   $T = 0$, $\rho = 1$), and applies the real-analytic identity theorem to
   $\liminf_{L \to \infty} q_0$.

## Repository layout

- [`Challenge.lean`](Challenge.lean) — self-contained Mathlib-only specification of the model and all fifteen comparison targets (361 lines, 20,853 bytes).
- [`Solution.lean`](Solution.lean) — public proof entry point exposing all fifteen theorems in `Mott`.
- [`BH/`](BH/) — 22 weak-coupling canonical Bose–Hubbard modules adapted from [`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean) (including `BH/Weak.lean`).
- [`Mott/`](Mott/) — 257 modules proving the exact finite-volume gap inequalities, full Fock-space grand-canonical gap, two-copy four-point bound, open-line and background variational estimates, finite-window verifier, and strong-coupling theorems (with [`Mott/Threshold.lean`](Mott/Threshold.lean) importing the four externally generated window proofs).
- [`Axioms.lean`](Axioms.lean) — axiom audit printing `#print axioms` for all fifteen comparison targets.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE), [`NOTICE`](NOTICE) — Palomar Registry configuration, v0.4 metadata (written in the JSON subset of YAML for strict parser compatibility), citation metadata, verbatim Apache-2.0 license, and attribution notice.
- [`scripts/`](scripts/) — local verification harness (`verify.sh`, `check.py`, `compare.sh`, `Interface.lean`, `RawAudit.lean`, `TraceProofs.lean`, `Derived.lean`), post-build corollary checks (`WindowCheck.lean`, `EndpointChecks.lean`, `Spacetime.lean`, `DensityCheck.lean`), and the external finite-window certificate pipeline (`full.sh`, `packets.sh`, `solve.cpp`, `weight.hpp`, `generate.sh`, `stencil.cpp`, `stencil.py`, `prices.py`, `create.py`, `build-packets.sh`, `compile-packets.py`, `check-packets.py`, `assemble-packets.py`, `build-hashes.py`, `compare-olean.py`, `check-corollaries.py`).
- [`docs/`](docs/) — mathematical proof guide ([`Proof.md`](docs/Proof.md)), verification and reproduction report ([`Verification.md`](docs/Verification.md)), and verification logs and manifests ([`docs/verification/`](docs/verification/)).

## Verification and reproduction

This repository pins Lean `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) via
[`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), and
[`lake-manifest.json`](lake-manifest.json).

### Standard local verification (all 278 ordinary modules and 11 enumeration-free targets)

Because [`Mott/Threshold.lean`](Mott/Threshold.lean) imports the four externally
generated certificate roots (`Mott.Generated.*`), bare `lake build` or
`lake build Solution` will fail on a fresh checkout until the certificates are
reconstructed outside the repository via [`scripts/full.sh`](scripts/full.sh).
To build and verify all 278 ordinary modules and the 11 enumeration-free targets
without external certificate generation (macOS or Linux, $\ge 16$ GiB RAM),
fetch the pinned Mathlib cache once and run the local verification suite and
dual-kernel Lake Comparator check:

```sh
lake exe cache get
VERIFY_JOBS=2 ./scripts/verify.sh
./scripts/compare.sh
```

`scripts/verify.sh` performs a single clean build of `Challenge` (all 15
targets) and all 278 ordinary `BH/` and `Mott/` modules (with zero warnings),
verifies exact rational interval arithmetic (`scripts/WindowCheck.lean`), checks
all 11 enumeration-free targets and 15 independent `Restated` targets (11
unconditional plus 4 parameterized by `Mott.Refined.Windows`), audits all
stored module records (`scripts/RawAudit.lean`) and dependency routes
(`scripts/TraceProofs.lean`), and checks body-for-body equality of all 47 model
definitions (`scripts/Interface.lean`). `scripts/compare.sh` runs
`lake comparator` with both Lean's default kernel and
`con-ron --jobs=2 --verified` on the 11 enumeration-free targets in an isolated
temporary workspace (keeping [`comparator.json`](comparator.json) unchanged and
free of `external_kernels`).

### Full 15-theorem reproduction (including the four generated finite-window certificates)

Reconstructing the four sharp-threshold theorems at $g \ge 1547 / 50$ generates
1,872 Lean modules (~5.48 GB of inputs, ~31 GiB single-process peak RSS on
width-13 windows) outside the repository. On a Linux x86-64 host with C++17,
Python 3.11+, and sufficient memory and scratch disk (~64–96 GiB RAM, ~35 GiB
free disk):

```sh
lake exe cache get
P=$(mktemp -d)
W=$(mktemp -d)
J=$(mktemp -d)
bash scripts/full.sh base
MOTT_OUT_DIR="$P" bash scripts/full.sh propose
MOTT_OUT_DIR="$W" bash scripts/full.sh generate "$P"
MOTT_OUT_DIR="$W" bash scripts/full.sh prove --jobs 3 --tags FarLow FarHigh
for tag in Low High; do
    MOTT_OUT_DIR="$W" bash scripts/full.sh prove --jobs 3 --phase data --tags "$tag"
    MOTT_OUT_DIR="$W" bash scripts/full.sh prove --jobs 2 --phase rows --resume --tags "$tag"
done
MOTT_OUT_DIR="$J" bash scripts/full.sh finish "$W"
```

Full timings, resource measurements, parallel `Low`/`High` assembly commands,
offline `con-ron` `.olean` comparison (`scripts/compare-olean.py`), and
post-build corollary verification (`scripts/check-corollaries.py`) are
documented in [`docs/Verification.md`](docs/Verification.md).

## License

Licensed under the Apache License, Version 2.0 ([`LICENSE`](LICENSE)). See
[`NOTICE`](NOTICE) for attribution of modules adapted from
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean).
