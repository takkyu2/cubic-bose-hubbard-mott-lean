# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256) ·
[Window digests](verification/windows.sha256)

This document records the verification evidence, toolchain pins, resource
requirements, and reproduction commands for both the complete fifteen-theorem
formalization (including the four externally generated finite-window
certificates at $g \ge 1547 / 50$) and the eleven-theorem enumeration-free
core ($g > 6(3 + 2\sqrt{2}) \approx 34.9706$).

## 1. Standalone repository packaging and static audit

This standalone repository was packaged from the independently verified
fifteen-theorem formalization on 2026-12-24 UTC with the following editorial
and formatting updates:

- **Zero changes to any Lean code, definition body, theorem type, or proof
  term.** A comment-stripping equivalence audit confirmed 0 non-comment token
  differences across all 282 core Lean source files (`Challenge.lean`,
  `Solution.lean`, `Axioms.lean`, 22 `BH/` modules, and 257 `Mott/` modules);
  only docstrings and comments in 89 core files (and the 8 standalone files in
  `scripts/*.lean`) were polished for standalone clarity, American English
  consistency, and attribution to [`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean).
  On macOS arm64 (`Lean 4.36.0`), `Challenge.lean` (361 lines, 20,853 bytes)
  elaborated cleanly with only the 15 intentional `sorry` warnings at the 15
  comparison slots and zero unexpected warnings, and the width-9 proposal and
  certificate-generation pipeline (`FarLow` and `FarHigh`) reproduced all four
  pinned SHA-256 digests in [`docs/verification/windows.sha256`](verification/windows.sha256)
  bit-for-bit identically. Because the Lean code tokens are unchanged (0 diff),
  the full 278-module local macOS rebuild was not repeated after packaging;
  complete kernel and `con-ron` proof verification on identical code is
  recorded in §2 below.
- **Canonical license, metadata, and portable scripts.** Replaced `LICENSE`
  with the verbatim official Apache-2.0 text (`cfc7749b...`), added
  [`CITATION.cff`](../CITATION.cff), updated
  [`formalization.yaml`](../formalization.yaml) to full Palomar `v0.4`
  conventions, standardized [`README.md`](../README.md),
  [`docs/Proof.md`](Proof.md), and this report in English with GitHub-verified
  GFM math, and removed host-specific paths and disposable development scripts
  while preserving the exact C++ and Python certificate-generation arithmetic
  in [`scripts/`](../scripts/).
- **Static & manifest audit.**
  `python3 -B scripts/check.py --manifest` and offline Palomar Registry
  `v0.4` static checks (recorded in
  [`docs/verification/registry.log`](verification/registry.log)) confirm
  pinned Lean `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
  Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), all 9
  pinned Git dependencies, `module` headers and $\le 10,000$ lines on all 290
  committed `.lean` files (longest: `BH/PairedPaths.lean` at 4,143 lines),
  zero prohibited tokens outside the 15 intentional slots in `Challenge.lean`,
  complete reachability of all 280 committed solution modules, and exact
  fingerprints in [`docs/verification/sources.sha256`](verification/sources.sha256).

## 2. Complete 15-theorem Linux x86-64 verification summary

The full fifteen-theorem proof (identical in all Lean code, theorem types,
proof terms, and certificate arithmetic to this repository) was independently
rebuilt from clean sources on a Linux x86-64 host on 2026-12-24 UTC using
Lean `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and `con-ron v4.37.0-rc2`
(`97c12b4b3a30da846df0acb6ea9bedffa21428ea`, Linux binary SHA-256
`ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de`) isolated
inside `bubblewrap` with read-only inputs.

### 2.1. Scope and independent rebuild agreement

- **Modules and declarations.** The full build covers **2,153 modules**
  (`Challenge`, `Solution`, 22 `BH/` modules, 257 `Mott/` modules, and 1,872
  externally generated modules across `FarLow` [19], `FarHigh` [19], `Low`
  [915], and `High` [919]). Across the 2,152 solution modules,
  `scripts/Interface.lean` audited all **296,387 stored local declarations**
  (including 232,213 theorems and 63,826 definitions), confirmed body-for-body
  equality of all **47 named model declarations**, and confirmed exact type
  agreement across all **15 target theorems**.
- **Duplicate-record and axiom audit.** `scripts/RawAudit.lean` traversed every
  stored occurrence across all modules (361,234 distinct reachable names,
  361,325 stored records including 13 local compiler-generated equality lemmas
  with identical types and proof terms), confirming that the only axioms
  reached are `propext`, `Classical.choice`, and `Quot.sound`.
- **Dependency-route audit.** `scripts/TraceProofs.lean` confirmed that each of
  the four sharp-threshold theorems (`mott_plateau`, `mott_clustering`,
  `mott_response`, `unit_filling_transition`) invokes all four endpoint
  certificates (`FarLow`, `FarHigh`, `Low`, `High`) and all 1,864 proof-bearing
  generated modules (the remaining 8 are `Prices` and `AllLeaves` import
  aggregators), whereas the eleven enumeration-free theorems reference zero
  generated modules.
- **Bitwise rebuild reproducibility.** Two independent Linux x86-64 builds on
  separate hosts produced byte-for-byte identical digests across all **6,459**
  project `.olean`, `.olean.private`, and `.olean.server` files (aggregate
  SHA-256 `ae404f01a56fe2b36c8077e0ee1cd93df0d0bf18e784dcf9cf8666bb33cf54df`).
- **Offline `con-ron` comparison (all 15 targets).** Running
  `scripts/compare-olean.py merged --jobs 4` inside `bubblewrap` verified an
  acyclic graph of 13,278 modules and 69,474 import edges and independently
  accepted all 15 theorems:

| Closure | Accepted declarations | `con-ron` check time (s) |
| --- | ---: | ---: |
| `Solution` and dependencies | 1,080,140 | 6,926.188 |
| `Challenge` and dependencies | 784,068 | 112.189 |

  Total `con-ron` wall time (including loading 41,631 `.olean*` files totaling
  21,360,007,024 bytes, verified unchanged before and after) was 7,406.94 s
  (7,445 s end-to-end; cgroup peak 46,716,985,344 bytes; exit status 0).
- **Post-build corollaries.** `scripts/check-corollaries.py` compiled
  [`scripts/EndpointChecks.lean`](../scripts/EndpointChecks.lean),
  [`scripts/Spacetime.lean`](../scripts/Spacetime.lean), and
  [`scripts/DensityCheck.lean`](../scripts/DensityCheck.lean) against the
  assembled `Solution`, verified all four corollary axiom lists (`propext`,
  `Classical.choice`, `Quot.sound` only), and replayed their module records in
  `con-ron --verified --olean --module` (2, 40, and 18 declarations
  respectively; 29.47 s total).
- **11-target `lake comparator` export replay.** An independent extraction of
  the 11 enumeration-free targets (307 files, 3.36 MB) completed a clean build
  and single-export dual-kernel `lake comparator` check under a 16 vCPU /
  32 GiB cgroup cap in 2,216.52 s total (cgroup peak 12,725,452,800 bytes),
  with both Lean's default kernel and `con-ron --jobs=2 --verified` (33.822 s)
  accepting all 71,112 exported declarations.

### 2.2. Measured stage timings and memory (Linux x86-64)

| Stage | Wall time (s) | Cgroup peak (bytes) | Single-process max RSS (KiB) |
| --- | ---: | ---: | ---: |
| Ordinary modules (`base`) and `Challenge` | 1,222.53 | 11,973,275,648 | 3,742,980 |
| Numerical proposals (`propose`, 4 endpoints) | 223.65 | 1,848,152,064 | 1,163,704 |
| Certificate source & binary generation (`generate`) | 158.15 | 5,856,473,088 | 73,384 |
| `FarLow` + `FarHigh` (width 9, 38 modules) | 119.76 | 2,907,869,184 | 4,532,808 |
| `Low` (width 13, 915 modules; 3 then 2 workers) | 6,460.00 | 50,872,995,840 | 30,953,816 |
| `High` (width 13, 919 modules; 4 then 3 workers) | 5,004.00 | 90,014,298,112 | 31,018,584 |
| Parallel packet assembly (`assemble-packets.py`) | 55.54 | 2,568,478,720 | 145,620 |
| Final `Mott.Threshold`, `Solution`, & `Interface` audit | 74.68 | 2,113,941,504 | 13,780,240 |
| `TraceProofs` + `RawAudit` | 111.91 | 2,043,535,360 | 13,945,272 |
| Post-build corollaries (`check-corollaries.py`) | 29.47 | 2,312,269,824 | 4,243,128 |
| Offline `con-ron` comparison (all 15 targets, 4 jobs) | 7,445.00 | 46,716,985,344 | — |
| 11-target clean build + `lake comparator` export check | 2,216.52 | 12,725,452,800 | 7,606,376 |

### 2.3. Why the full 15-theorem proof exceeds Palomar's submission envelope

Although the committed repository itself is only ~3.5 MB and passes Palomar's
source and metadata checks (`mode=preflight`), the externally generated inputs
for the four window certificates total **5,484,492,582 bytes (~5.11 GiB)**
(93,881,414 bytes of Lean source, 5,384,819,200 bytes of binary witness data,
and 5,791,968 bytes of manifests), exceeding Palomar's 500 MiB checkout cap,
and checking the width-13 windows plus full 15-target `con-ron` exceeds
Palomar's default `16x32` runner memory (31.4 GiB) and 60-minute `con-ron`
budget. Accordingly, this repository is formatted to Palomar `v0.4` standards
for clarity and interoperability, while full 15-theorem verification is
performed via the reproducible standalone build pipeline below rather than
submitted to Palomar Registry.

## 3. Reproduction instructions

### 3.1. Local verification of all 278 ordinary modules and 11 enumeration-free targets

Because [`Mott/Threshold.lean`](../Mott/Threshold.lean) imports the four
externally generated certificate roots (`Mott.Generated.*`), bare `lake build`
or `lake build Solution` requires the external reconstruction in §3.2. To build
and verify all 278 ordinary modules and the 11 enumeration-free targets on a
standard workstation (Lean `v4.36.0`, Python 3.11+, $\ge 16$ GiB RAM, Linux or
macOS):

```sh
lake exe cache get
VERIFY_JOBS=2 ./scripts/verify.sh
./scripts/compare.sh
```

`scripts/verify.sh` checks all metadata and source invariants, builds
`Challenge` (15 targets) and all 278 ordinary `BH/` and `Mott/` modules once
from a clean build directory with zero unexpected warnings, checks
`scripts/WindowCheck.lean`, runs `CoreAxioms`, 15 independent `Restated` checks
(11 unconditional plus 4 parameterized by `Mott.Refined.Windows`),
`scripts/RawAudit.lean`, `scripts/TraceProofs.lean`, and
`scripts/Interface.lean` (all 47 model declarations and 11 targets).
`scripts/compare.sh` runs `lake comparator` with both Lean's default kernel and
`con-ron --jobs=2 --verified` on the 11 enumeration-free targets inside a clean
temporary workspace.

### 3.2. Full 15-theorem reconstruction (Linux x86-64)

Requires C++17, Python 3.11+, ~64–96 GiB RAM (3 workers for `data`, 2 workers
for `rows`), and ~35 GiB free scratch disk outside the repository:

```sh
set -eu
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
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

After `finish`, verify the post-build corollaries and offline `con-ron`
comparison against the immutable build directory `$J`:

```sh
export CON_RON="${CON_RON:?set the absolute path to con-ron v4.37.0-rc2}"
K=$(mktemp -d)
Z=$(mktemp -d)
MOTT_OUT_DIR="$K" python3 -I -B scripts/compare-olean.py merged --jobs 4 --join "$J"
MOTT_OUT_DIR="$Z" python3 -I -B scripts/check-corollaries.py --join "$J"
```

### 3.3. Parallelizing `Low` and `High` across two shells

To compile `Low` and `High` simultaneously after `base`, `propose`, `generate`,
and `FarLow FarHigh` finish in `$W`, create a fresh directory `$R` on the same
filesystem with subdirectories `$R/packet-high`, `$R/union`, and `$R/join`,
copy `$W/Mott/Generated/High` to `$R/packet-high/Mott/Generated/High`, compile
`Low` in `$W` and `High` in `$R/packet-high`, and assemble the read-only union
before calling `full.sh finish`:

```sh
MOTT_OUT_DIR="$R/union" python3 -I -B scripts/assemble-packets.py "$W" "$R/packet-high"
MOTT_OUT_DIR="$R/join" bash scripts/full.sh finish "$R/union"
```

### 3.4. Testing width-9 certificate generation on a standard workstation

To verify the proposal, generation, and Lean kernel compilation pipeline end to
end without the width-13 memory footprint, run only `FarLow` and `FarHigh`
(endpoints `5770` and `6150`; ~4 MB total, ~2 minutes):

```sh
P=$(mktemp -d)
W=$(mktemp -d)
bash scripts/full.sh base
MOTT_OUT_DIR="$P" bash scripts/full.sh propose 5770 6150
MOTT_OUT_DIR="$W" bash scripts/full.sh generate "$P" FarLow FarHigh
MOTT_OUT_DIR="$W" bash scripts/full.sh prove --jobs 2 --tags FarLow FarHigh
```
