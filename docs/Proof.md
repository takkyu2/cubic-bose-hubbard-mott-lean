# Proof Guide: Superfluid-to-Mott Transition in the Three-Dimensional Soft-Core Bose–Hubbard Model

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Verification](Verification.md) ·
[Interval check](../scripts/WindowCheck.lean) ·
[Endpoint check](../scripts/EndpointChecks.lean) ·
[Spacetime decay](../scripts/Spacetime.lean) ·
[Density stability](../scripts/DensityCheck.lean)

This document gives a self-contained mathematical exposition of the formal
proof of all fifteen public theorems in [`Challenge.lean`](../Challenge.lean)
and [`Solution.lean`](../Solution.lean), together with the four post-build
corollaries in [`scripts/`](../scripts/). Every named theorem or definition
links directly to its Lean 4.36.0 declaration in `Challenge.lean`,
`Solution.lean`, `Mott/`, `BH/`, or `scripts/`.

Throughout this guide, energies and chemical potentials are expressed in
hopping units ($t = 1$, so $H = H_{\mathrm{phys}} / t$ and $g = U / t$), the
periodic cubic side length is $S = L + 2 \ge 2$ (or $S = L + 3 \ge 3$ when
passing $L + 1$ for comparison with the weak-coupling library), and the volume
is $V = S^3$. We write $E_k$ for the lowest $k$-particle eigenvalue of $H$,
$A_k = E_{k+1} - E_k$ for the single-particle addition cost, and
$\Delta_{\mathrm{ch}} / t = E_{V+1} + E_{V-1} - 2 E_V$ and
$\Delta_{\mathrm{neu}} / t = E_{V,1} - E_V$ for the charge and neutral gaps at
unit filling ($N = V$). To avoid symbol collisions across sections, we denote
the optical Drude weight by $D_j$, the local pair-bond accounting constant
`Refined.D` by $c_{PP} = 35023 / 10000$, the one-body density matrix by
$\gamma_{xy}$, the pair-rate parameter `Refined.γ` by
$\gamma_{\mathrm{pair}} = 4991 / 5000$, the imaginary-time Green's functions by
$G^\pm_{xy}(\tau)$, the auxiliary walk-rate parameters `Refined.G` and
`Refined.G₁` by $G_0 = 321054 / 10000$ and $G_1 = 323 / 10$, the zero-momentum
condensate fraction by $q_0$, and integer block prices by $q_{\mathrm{price}}$.

---

## 1. Exact finite-volume sectors, two-copy comparison, and full Fock-space gap

### 1.1. Symmetric Fock sectors and lattice conventions

[`Mott/Model.lean`](../Mott/Model.lean),
[`Mott/Equilibrium.lean`](../Mott/Equilibrium.lean), and
[`Mott/Ladder.lean`](../Mott/Ladder.lean) construct the canonical $N$-particle
bosonic Hilbert space `Fock L N := Sym (Site L) N` by compressing labeled
configurations via the orthonormal orbit-sum matrix `B L N`. For every $t > 0$,
$U \in \mathbb{R}$, and $N \in \mathbb{N}$, the theorem
[`Mott.sector_model`](../Solution.lean#L25) verifies that:

- an occupation function $f : \Lambda_S \to \mathbb{N}$ arises from `Fock L N`
  if and only if $\sum_x f(x) = N$ ([`exact_sector`](../Mott/Ground.lean#L79)),
  so $n_x \le N$ is merely a consequence of the total sum and configurations
  placing all $N$ bosons on a single site are included without any local cap;
- each site carries three forward nearest-neighbor bond labels and their
  transposes, so at $S = 2$ (`L = 0`) opposite sites remain linked by two
  distinct bond labels ([`double_edge`](../Mott/Ground.lean#L100));
- the rectangular ladder operators satisfy
  $(\texttt{ann}\; N\; x)^{\mathsf T} (\texttt{ann}\; N\; y) = \texttt{hop}\; (N + 1)\; x\; y$,
  matching $b_x^\dagger b_y$ with exact bosonic square-root factors; and
- for every $(L, N, g)$, the untwisted Hamiltonian $H$ has a unique (up to
  phase) normalized ground eigenvector $\psi$ with strictly positive entries
  on every Fock configuration ([`ψ_properties`](../Mott/Ground.lean#L43)), so
  `state L N g 0` equals the rank-one projector $\psi \psi^{\mathsf T}$.

### 1.2. Two-copy color rotation and strict gap inequalities ($g > 0$)

For every positive repulsion $g > 0$ and every finite box $S \ge 2$,
[`Mott/Strict.lean`](../Mott/Strict.lean) and
[`Mott/Excited.lean`](../Mott/Excited.lean) double the system into two
indistinguishable particle colors, add a color-exchange term on same-site
pairs that vanishes on physical product states, and rotate the color basis so
that all off-diagonal hopping and pair-flip terms become nonpositive. Applying
Perron–Frobenius positivity and strict projection tests yields, for every
$k \ge 0$ and every excited eigenstate $j$ in the $(k + 1)$-particle sector
with $E_{k+1, j} > E_{k+1}$
([`strict_convex`](../Mott/Strict.lean#L77),
[`excited_bound`](../Mott/Excited.lean#L47)):

$$
2 E_{k+1} < E_k + E_{k+2} < E_{k+1} + E_{k+1, j}.
$$

In [`Mott/Neutral.lean`](../Mott/Neutral.lean),
[`neutral_attained`](../Mott/Neutral.lean#L36) proves existence and attainment
of the minimum excited level $E_{V,1} > E_V$,
[`addCost_mono`](../Mott/Neutral.lean#L68) deduces strict monotonicity of
$k \mapsto A_k = E_{k+1} - E_k$, and setting $k = V - 1$ gives
$0 < \Delta_{\mathrm{ch}} / t < \Delta_{\mathrm{neu}} / t$
([`charge_pos`](../Mott/Neutral.lean#L52),
[`neutral_strict`](../Mott/Neutral.lean#L58)). Summing the monotone addition
costs yields the exact finite-volume all-sector plateau inequality
([`full_plateau`](../Mott/Neutral.lean#L78)): with
$\mu_{\mathrm{mid}} = (A_{V-1} + A_V) / 2$,

$$
E_k - E_V
  \ge \mu_{\mathrm{mid}} (k - V)
    + \frac{\Delta_{\mathrm{ch}}}{2 t} \lvert k - V \rvert
\qquad (\forall k \in \mathbb{N}),
$$

assembled in [`Mott.exact_gaps`](../Solution.lean#L70).

### 1.3. Full Fock-space grand-canonical gap

[`Mott/FockSum.lean`](../Mott/FockSum.lean) establishes the bijection between
the disjoint union $\Sigma_{k \in \mathbb{N}} \mathrm{Fock}(L, k)$ and the
full set of unbounded occupation functions $\Lambda_S \to \mathbb{N}$
([`labels`](../Mott/FockSum.lean#L19)), decomposing the $\ell^2$ norm across
particle-number sectors ([`norm_decomposition`](../Mott/FockSum.lean#L35)).
In [`Mott/GrandGap.lean`](../Mott/GrandGap.lean), let
$d(\mu) = \min(\mu - A_{V-1},\thinspace A_V - \mu)$
([`margin`](../Mott/GrandGap.lean#L18)). Because
$d(\mu) \le \Delta_{\mathrm{ch}} / (2 t) < \Delta_{\mathrm{neu}} / t$, the
first excitation above the unit-filling ground state always occurs in an
adjacent sector $k = V \pm 1$ ([`margin_exact`](../Mott/GrandGap.lean#L39)).
For any normalized complex superposition $z = \bigoplus_{k = 0}^\infty z_k$
with $\sum_k \lVert z_k \rVert^2 = 1$ and finite grand-canonical quadratic form
$b = \sum_k \bigl(\langle z_k, H_k z_k \rangle - \mu k \lVert z_k \rVert^2\bigr)$,
let $P_z = \langle z_V, (\psi \psi^{\mathsf T}) z_V \rangle \in [0, 1]$ be the
projection weight onto the unit-filling ground state. Then
$d(\mu) \ge 0$ holds if and only if $E_V - \mu V \le b$ for every such state
([`plateau_iff`](../Mott/GrandGap.lean#L105)), and whenever $d(\mu) \ge 0$,

$$
b \ge E_V - \mu V + d(\mu) (1 - P_z)
$$

([`lower`](../Mott/GrandGap.lean#L56),
[`Mott.grand_gap`](../Mott/GrandGap.lean#L124)).

---

## 2. Open-line resolvent comparison and the enumeration-free bound

### 2.1. Chronological hop series, path switching, and background erasure

For any positive regulator $\varepsilon > 0$ and shift $b \le E_N$,
[`Mott/Chronicle.lean`](../Mott/Chronicle.lean) expands the matrix resolvent
$(H_N - b I + \varepsilon I)^{-1}$ as a nonnegative series over ordered
sequences of directed hops ([`history_series`](../Mott/Chronicle.lean#L117)),
tracking exact site occupations and bosonic square-root factors
([`coeff_occ`](../Mott/Chronicle.lean#L123),
[`coeff_value`](../Mott/Chronicle.lean#L127)). Projecting onto the ground state
outside two insertion operators cancels overlaps cleanly
([`residue_comparison`](../Mott/Residue.lean#L71)).

Given any chronological history running from the unit-filling configuration
(one particle per site) back to unit filling with one particle or hole
insertion, the formalization decouples the open excitation line from the closed
background in five modular steps:

| Stage | Mathematical content | Key Lean declaration |
| --- | --- | --- |
| Wiring switch | Swapping crossing particle wires shortens the open line; an explicit injection from the shortened wiring plus the detached wire back to the original wiring proves nonnegativity of the switching expansion. | [`R1`](../Mott/Funds.lean#L95) |
| Marked endpoint factors | Pointwise bosonic-factor bounds handle heights $m = 2, \dots, 6$ explicitly and all $m > 6$ by monotonicity with no occupation cutoff, giving marked discounts $\lbrace 8799, 9332, 9607, 9760, 9898 \rbrace / 10^4$ after fractional scaling (`heldMark`). | [`R2_plain`](../Mott/Switch.lean#L57), [`R2_marked`](../Mott/Switch.lean#L88), [`heldMark`](../Mott/Switch.lean#L27), [`Runs.erase`](../Mott/Erasure.lean#L106) |
| Constrained background | A local variational site-release estimate bounds the constrained canonical background Hamiltonian from below without local occupation cutoffs, recovering the homogeneous canonical quadratic form at first contact. | [`B1_actual`](../Mott/Background.lean#L27) |
| Dual reading orders | Counting landing-site exclusions along both the forward and time-and-line-reversed reading orders refunds the local edge-accounting loss across every segment. | [`Fits.dominates`](../Mott/Blockage.lean#L123) |
| Unified insertions | Bounding the $(V + 1)$- and $(V - 1)$-particle regulated resolvents simultaneously produces a single comparison interface shared by both the enumeration-free and finite-window regimes. | [`insertions`](../Mott/Comparison.lean#L36), [`Background.compare`](../Mott/Comparison.lean#L54) |

### 2.2. First-contact continuation

Let $a(g) < b(g)$ be candidate left and right chemical potentials and set

$$
\mathrm{corridor}(L, g) = \min\bigl(a(g) - A_{V-1},\; A_V - b(g)\bigr)
$$

([`corridor`](../Mott/Contact.lean#L19)). At any point where
$\mathrm{corridor}(L, g) \ge 0$, the all-sector background comparison holds and
the regulated resolvent expansion bounds the particle resolvent at $\mu = b(g)$
and the hole resolvent at $\mu = a(g)$ uniformly as the regulator
$\varepsilon \downarrow 0$ ([`StripBound.pole`](../Mott/Strip.lean#L40)). If
equality held at either endpoint, the strictly positive ground-state overlap
would force a $1 / \varepsilon$ pole, contradicting the uniform bound
([`exclude_pole`](../Mott/Resolvent.lean#L68)). Since
$\mathrm{corridor}(L, g) > 0$ in the atomic limit $g \to \infty$
([`corridor_late`](../Mott/Contact.lean#L26)), continuity in $g$ rules out
first contact throughout the half-line
([`continuation`](../Mott/Contact.lean#L41)), establishing
$\mathrm{corridor}(L, g) > 0$ for every box size $S \ge 2$ and strict
all-sector minimality even at the closed endpoints $a(g)$ and $b(g)$
([`buffered`](../Mott/Uniform.lean#L19),
[`endpoints`](../Mott/Uniform.lean#L36)).

### 2.3. Enumeration-free regime, $g > 6(3 + 2\sqrt{2})$

In [`Mott/Dial.lean`](../Mott/Dial.lean), [`Mott/Bare.lean`](../Mott/Bare.lean),
and [`Mott/Ordinary.lean`](../Mott/Ordinary.lean), dropping all background
site constraints sums the two chronological step orderings directly into a
single-step factor

$$
r_{\mathrm{plain}}(g, \mu) = \frac{12}{g - \mu} + \frac{6}{\mu}.
$$

Solving $r_{\mathrm{plain}}(g, \mu) < 1$ yields the open interval of width
$\delta_{\mathrm{plain}}(g) = \sqrt{g^2 - 36 g + 36}$ centered at
$\mu = (g - 6) / 2$ for every $g > 6(3 + 2\sqrt{2})$
([`subcritical`](../Mott/Ordinary.lean#L99),
[`no_poles`](../Mott/Ordinary.lean#L52),
[`L12`](../Mott/Ordinary.lean#L150)). Together with the quadratic addition-cost
bound [`line_exclusion`](../Solution.lean#L49) (stated for all $g \ge 6$ and
excluding a nonempty open interval around $(g - 6) / 2$ whenever
$g > 6(3 + 2\sqrt{2}) \approx 34.9706$), this closes [`unbounded_plateau`](../Solution.lean#L55),
[`spatial_decay`](../Solution.lean#L85), and
[`insulating_response`](../Solution.lean#L112) without using any generated
window certificates.

---

## 3. Sharp threshold $g \ge 1547 / 50$ via kernel-checked finite windows

Up to [`physical_lines`](../Mott/Background.lean#L35), the open-line reduction
is completely independent of finite-window computations. The only numerical
input needed to lower the threshold from $6(3 + 2\sqrt{2}) \approx 34.9706$ to
$1547 / 50 = 30.94$ is the four-component proposition
[`Refined.Windows`](../Mott/Range.lean#L21).

### 3.1. Submultiplicative event recurrence and arbitrary-length window lifting

1. **Event-subset recurrence.** [`Mott/Cuts.lean`](../Mott/Cuts.lean),
   [`Mott/Table.lean`](../Mott/Table.lean), and
   [`Mott/Events.lean`](../Mott/Events.lean) convert the sum over time
   orderings of a labeled walk into a finite recurrence over subsets of
   processed events. Every proper nonempty cut is crossed by at least one
   active segment, ensuring strictly positive denominators, and
   [`Mott/Blocks.lean`](../Mott/Blocks.lean) with
   [`Mott/Universal.lean`](../Mott/Universal.lean) establish submultiplicativity
   across block decompositions.
2. **From finite windows to all word lengths.**
   [`Window.all_lengths`](../Mott/Window.lean#L128) proves that any bounded
   positive window function satisfying a local block-averaging inequality
   controls direction averages of **every** walk length $n \in \mathbb{N}$
   (including words shorter than the window width) with no path-length,
   visit-count, or occupation cap.
3. **Strip interpolation and exact parameters.**
   [`Mott/Rates.lean`](../Mott/Rates.lean) fixes the local background
   accounting constants $c_A = 3901 / 1000$, $c_P = 28784 / 10000$,
   $c_{PP} = 35023 / 10000$ (`Refined.D`), and $\tau_{\mathrm{tax}} = 68 / 10000$,
   together with the convex split $\theta = 13 / 250$, $\ell = 237 / 250$,
   auxiliary rates $X = 1000 / 49$, $Y = 1500 / 103$ ($6(2 / X + 1 / Y) = 1$),
   $\gamma_{\mathrm{pair}} = 4991 / 5000$, $\beta_{\mathrm{mark}} = 2461 / 2500$,
   and endpoint mixing weight $\texttt{blend} = 173 / 125000$. Interpolating
   the two pairs of certified endpoints in
   [`Windows.base`](../Mott/Range.lean#L41),
   [`Windows.interval`](../Mott/Range.lean#L56), and
   [`Windows.chemical`](../Mott/Range.lean#L72) via
   [`R8_rates`](../Mott/Rates.lean#L114) leaves a slack of at least
   $4 \times 10^{-8}$ in both particle and hole rates throughout $[a(g), b(g)]$
   for every $g \ge 1547 / 50$, feeding into
   [`sum_bound`](../Mott/LineSum.lean#L103) and hence into the regulated
   open-line comparison.

### 3.2. Four finite-window endpoint certificates

[`Mott/Threshold.lean`](../Mott/Threshold.lean#L16) discharges
`Refined.Windows` from four independently certified endpoints:

| Tag | Rate parameter $p$ | Walk scale | Window width | Fixed + free directions | Generated modules |
| --- | ---: | ---: | ---: | ---: | ---: |
| `FarLow` | $0.5770$ | $G_1 = 32.3$ | $9$ | $4 + 4$ | $19$ |
| `FarHigh` | $0.6150$ | $G_1 = 32.3$ | $9$ | $4 + 4$ | $19$ |
| `Low` | $0.5935$ | $G_0 = 32.1054$ | $13$ | $6 + 6$ | $915$ |
| `High` | $0.5975$ | $G_0 = 32.1054$ | $13$ | $6 + 6$ | $919$ |

The kernel verification of each endpoint proceeds in four stages:

- **Integer Bellman iteration.** In [`Fits`](../Mott/Bellman.lean#L18), for a
  window of width $n + 2$ ($n = 7$ at width $9$ and $n = 11$ at width $13$),
  every word of length at most $n$ is bounded by the average of its six
  single-step extensions, while every word of length $n + 1$ ($4 + 4 = 8$ steps
  at width $9$ and $6 + 6 = 12$ steps at width $13$) is bounded by a block
  price times the shifted tail value for some $1 \le k \le n + 2$.
- **Packed 120-bit lane verification.** [`tag_rel`](../Mott/Price.lean#L63),
  [`integral_quotient`](../Mott/Torus.lean#L36), and
  [`turn_integral`](../Mott/ReflectPrice.lean#L130) justify reusing prices
  under pattern refinements and simultaneous time-and-line reversal.
  [`BridgeDP.stencil`](../Mott/BridgeDP.lean#L78) and
  [`price_of_check`](../Mott/Price.lean#L112) verify the event-subset
  recurrence in 120-bit packed lanes and certify each integer block price
  $q_{\mathrm{price}}$ via the exact integer inequality
  $360000^k \cdot \mathrm{total}(k, v) \cdot s \le q_{\mathrm{price}} \cdot (10^4 G_{\mathrm{tag}})^k \cdot 2^{46}$
  with $s = 2^{29}$, where $v$ is the untrusted proposal table encoded as a
  natural-number literal during elaboration and checked solely by
  `decide +kernel`.
- **Signed axis-permutation covering and radix-6 averaging.**
  [`Quotes.shop`](../Mott/Quotes.lean#L45) and
  [`Mott/Defer.lean`](../Mott/Defer.lean) verify that the offered block prices
  cover all $6^6$ suffixes for each of the $1,248$ canonical 6-step prefixes at
  width $13$ (and all $6^4$ suffixes for each of the $48$ canonical 4-step
  prefixes at width $9$). [`Radix.mean`](../Mott/Radix.lean#L81) and
  [`Bundle.together`](../Mott/Bundle.lean#L31) aggregate averages upward to the
  empty word.
- **Monotone stabilization to arbitrary length.**
  [`Bundle.close`](../Mott/Bundle.lean#L50) proves by induction on iteration
  count that the empty-word value stays uniformly bounded;
  [`Iterate.propagate`](../Mott/Iterate.lean#L16) spreads the bound to all
  short words, and monotonicity of the bounded integer-valued iteration forces
  exact stabilization ([`Iterate.steady`](../Mott/Iterate.lean#L37),
  [`Iterate.certified`](../Mott/Iterate.lean#L83)) without any numerical
  tolerance or iteration cap.

The affine interval endpoints in [`Mott/Rates.lean`](../Mott/Rates.lean#L77)
are

$$
a(g) = a_0 + s_0 \left(g - \frac{1547}{50}\right),
\qquad
b(g) = a(g) + 0.1231855716281088,
$$

with exact rational constants

$$
a_0 = \frac{854010465267924982011}{69711687500000000000},
\qquad
s_0 = \frac{34332295169665617}{86275184450000000},
$$

verified independently in [`scripts/WindowCheck.lean`](../scripts/WindowCheck.lean#L13).

---

## 4. Clustering, stiffness, optical gap, and the weak-coupling comparison

### 4.1. Equal-time correlations and coupling-uniform decay

[`Mott/SumRule.lean`](../Mott/SumRule.lean#L71) evaluates the sum of particle
and hole first spectral moments at unit filling to $2 g - \mu$, allowing the
integrated resolvent bound to be converted into an equal-time bound on
$\gamma_{xy}$. In [`Uniform.uniform`](../Mott/Uniform.lean#L58), splitting at
$g = 36$ uses the finite-window bound for $1547 / 50 \le g \le 36$ (prefactor
$K + 2 g \le K + 72$, decay base $\sqrt{r_{\mathrm{adv}}}$) and the
enumeration-free bound for $g \ge 36$ (where $\mu = (g - 6) / 2 \ge 15$ and
$g - \mu \ge 21$ give $r_{\mathrm{plain}}(g, \mu) \le 12 / 21 + 6 / 15 = 34 / 35$),
yielding a single pair $(C, r) = (K + 72,\thinspace \max(\sqrt{r_{\mathrm{adv}}}, 34 / 35))$
valid across the entire half-line $g \ge 1547 / 50$ and all box sizes $S \ge 2$.
Positive entrywise correlations and translation invariance show that the
constant mode maximizes the one-body Rayleigh quotient
([`Mott/DominantMode.lean`](../Mott/DominantMode.lean#L67)), and summing over
periodic graph distance gives $q_0 \le C (2 / (1 - r))^3 / V \to 0$.

### 4.2. Finite-volume positivity versus thermodynamic vanishing of $D_j$

At finite volume and $N > 0$, [`Mott/TwistCost.lean`](../Mott/TwistCost.lean#L105)
and [`Mott/Frequency.lean`](../Mott/Frequency.lean) prove that the twist
curvature and optical Drude atom are strictly positive and equal
($0 < D_j = \Upsilon_j / t$), and identify the Cauchy conductivity representation
and pole residue ([`finite_optics`](../Mott/Identities.lean#L33)). At side
length $S = 2$ (`L = 0`), [`skew_two`](../Mott/Optical.lean#L19) shows that
the forward and backward hopping operators coincide, so the current matrix
`skew` vanishes identically while the diamagnetic operator `dia` retains both
bond labels; consequently the optical measure is concentrated entirely at the
origin with strictly positive mass $\langle \texttt{dia}_j \rangle / V$
([`two_weight`](../Mott/Frequency.lean#L18),
[`two_mass`](../Mott/Frequency.lean#L26)).

To prove thermodynamic vanishing of $D_j$ in the Mott regime,
[`Mott/Replica.lean`](../Mott/Replica.lean#L64) proves the two-copy connected
four-point inequality `P5` for all $g > 0$,
[`Mott/Sections.lean`](../Mott/Sections.lean#L80) expresses $D_j$ as a
time-integrated two-cut current correlation across separated lattice planes
(`two_cuts`), and [`Mott/Separated.lean`](../Mott/Separated.lean) bounds the
separated cuts by the spatial decay of the resolvent, yielding

$$
0 \le D_j \le 8 K V r_{\mathrm{adv}}^{\lfloor (S - 2) / 2 \rfloor}
\qquad (0 < r_{\mathrm{adv}} < 1)
$$

([`finite_response`](../Mott/Uniform.lean#L103)). Sending $S \to \infty$ gives
$D_j \to 0$ and $\Upsilon_j \to 0$, even along arbitrary coupling sequences
$g_L \ge 1547 / 50$ ([`uniform_limits`](../Mott/Uniform.lean#L111)). Since
every nonzero transition frequency exceeds $\Delta_{\mathrm{neu}} / t > \Delta_{\mathrm{ch}} / t > \delta$,
no regular optical mass can accumulate inside $(-\delta, \delta)$ in any vague
limit ([`optical_gap`](../Mott/Consequences.lean#L69)).

### 4.3. Weak-coupling specialization and nonanalyticity at unit filling

On periodic cubic boxes of side length $S = L + 3 \ge 3$ (`L + 1` in `Mott`),
[`same_box`](../Mott/Change.lean#L18) verifies by definitional equality (`rfl`)
that `H`, `state`, `q`, `gamma`, `drude`, and `optical` in `Mott` coincide with
those of `BH` in [`BH/Weak.lean`](../BH/Weak.lean) (adapted from
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)).
Specializing [`BH.uniform_order`](../BH/Weak.lean#L148) to $T = 0$ and
$N = V$ ($\rho = 1$) gives $q_0 \ge 4 / 5$, $\gamma_{xy} \ge 3 / 5$, and
$8 / 5 \le \Upsilon_j / t = D_j \le 2$ for every $0 < g \le 2^{-26}$
([`weak_zero`](../Mott/Change.lean#L26)), ensuring that the zero-frequency
optical atom $\nu(\lbrace 0 \rbrace) \ge 8 / 5$ survives every vague limit
([`conducting_response`](../Solution.lean#L138)). Because
$f(g) = \liminf_{L \to \infty} q_0(L + 1, (L + 3)^3, g, 0)$ satisfies
$f(2^{-26}) \ge 4 / 5 > 0$ and $f(g) = 0$ identically for $g > 1547 / 50$ (and
likewise for $g > 6(3 + 2\sqrt{2})$ without enumeration), the identity theorem for real-analytic functions
forces a point of nonanalyticity on $[2^{-26}, 1547 / 50]$
([`change_indicator`](../Mott/Change.lean#L53),
[`unit_filling_transition`](../Solution.lean#L210)) and on
$[2^{-26}, 6(3 + 2\sqrt{2})]$ without enumeration
([`fraction_change`](../Mott/Change.lean#L68),
[`phase_separation`](../Solution.lean#L99)).

---

## 5. Post-build corollaries: spacetime Green's functions and density stability

Three standalone files in [`scripts/`](../scripts/) import the full `Solution`
to derive two additional physical consequences on the closed subinterval

$$
[a_{\ast}(g),\thinspace b_{\ast}(g)] = [a(g) + d_0,\thinspace b(g) - d_0],
\qquad d_0 = 0.0000022858140544,
$$

whose exact width is $b_{\ast}(g) - a_{\ast}(g) = 123181 / 10^6$ for every
$g \ge 1547 / 50$ ([`endpoint_check`](../scripts/EndpointChecks.lean#L19)):

### 5.1. Simultaneous space-and-imaginary-time exponential decay

For $\tau \ge 0$ (in units of $1 / t$), define the particle and hole
imaginary-time Green's functions ([`Greens.plus`](../Mott/Greens.lean#L17),
[`Greens.minus`](../Mott/Greens.lean#L24)):

$$
G^\pm_{xy}(\tau) = \bigl\langle v^\pm_x,\; e^{-D_\pm \tau} v^\pm_y \bigr\rangle,
\qquad
v^+_x = b_x^\dagger \psi, \quad v^-_x = b_x \psi, \quad
D_\pm = H_{V \pm 1} - (E_V \pm \mu) I.
$$

Evaluating particles at $\mu = b(g)$ and holes at $\mu = a(g)$, both $D_\pm$
are strictly positive definite in every finite box, and
[`TimeIntegral.integrate_flow`](../Mott/TimeIntegral.lean#L53) equates
$\int_0^\infty G^\pm_{xy}(\tau)\thinspace d\tau$ with the unregularized
resolvent, which is bounded by $K r_{\mathrm{adv}}^{\mathrm{dist}(x, y)}$.
Each first spectral moment is bounded by $2 g$, so the spectral representation
with $0 \le e^{-\lambda s} - e^{-\lambda t'} \le \lambda w$
($0 \le s \le t' \le s + w$) gives
$G^\pm_{xy}(s) - G^\pm_{xy}(t') \le 2 g w$; integrating over $(s, s + w]$ with
$w = (\sqrt{r_{\mathrm{adv}}})^{\mathrm{dist}(x, y)}$ bounds
$G^\pm_{xy}(s) \le (K + 2 g) w$. For $g \ge 36$, the endpoint inequalities
$a(g) \ge 14$ and $g - b(g) \ge 43 / 2$ give
$r_{\mathrm{plain}}(g, \mu) \le 12 / (43 / 2) + 6 / 14 = 297 / 301$ throughout
$[a(g), b(g)]$, removing the $g$-dependence with common constants
$C = K + 72$ and $r = \max(\sqrt{r_{\mathrm{adv}}}, 297 / 301) < 1$. Shifting
$\mu$ inward into $[a_{\ast}(g), b_{\ast}(g)]$ extracts the exponential time factor
$\exp(-(b(g) - \mu)\tau)$ for particles and $\exp(-(\mu - a(g))\tau)$ for
holes, proving

$$
0 \le G^\pm_{xy}(\tau) \le C r^{\mathrm{dist}(x, y)} e^{-\varepsilon \tau}
\qquad (\forall g \ge 1547 / 50,\; \forall S \ge 2,\; \forall \tau \ge 0)
$$

with $\varepsilon = 0.0615927858140544$ at the midpoint
$\mu = (a_{\ast}(g) + b_{\ast}(g)) / 2$ and $\varepsilon = d_0$ throughout
$[a_{\ast}(g), b_{\ast}(g)]$ ([`Spacetime.refined`](../scripts/Spacetime.lean#L217)).
Independently, in the enumeration-free regime $g > 6(3 + 2\sqrt{2})$ at
$\mu = (g - 6) / 2$, taking the geometric mean of the spatial and temporal
bounds yields $C = 2$, $r = \sqrt{r_{\mathrm{plain}}(g, \mu)}$, and
$\varepsilon = \sqrt{g^2 - 36 g + 36} / 4$
([`Spacetime.ordinary`](../scripts/Spacetime.lean#L259)).

### 5.2. Unit-density stability in the full Fock space

For any $\mu \in [a_{\ast}(g), b_{\ast}(g)]$, every particle-number sector satisfies
$E_k - \mu k \ge B + d_0 \lvert k - V \rvert$ where $B = E_V - \mu V$. For any
normalized complex superposition $z = \bigoplus_{k = 0}^\infty z_k$ with sector
weights $p_k = \lVert z_k \rVert^2$ and finite grand-canonical energy $e$,
nonnegative comparison proves summability of both $\sum_k p_k (k / V)$ and
$\sum_k p_k \lvert k / V - 1 \rvert$ without assuming finite mean particle
number a priori, and establishes

$$
\left\lvert \sum_{k = 0}^\infty p_k \frac{k}{V} - 1 \right\rvert
  \le \sum_{k = 0}^\infty p_k \left\lvert \frac{k}{V} - 1 \right\rvert
  \le \frac{e - B}{d_0 V}.
$$

Consequently, for any box-dependent sequence of couplings $g_L \ge 1547 / 50$,
chemical potentials $\mu_L \in [a_{\ast}(g_L), b_{\ast}(g_L)]$, and normalized full-Fock
states $z_L$ with vanishing excess grand energy per site
$(e_L - B_L) / V \to 0$, the particle density converges to $1$ in mean absolute
deviation ([`Density.stable`](../scripts/DensityCheck.lean#L66)).
