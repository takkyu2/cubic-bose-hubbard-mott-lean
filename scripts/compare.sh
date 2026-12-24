#!/usr/bin/env bash
# Run Lake Comparator with Lean's default kernel and the verified con-ron checker
# on the 11 enumeration-free targets (leaving the committed 15-target comparator.json
# and all tracked files untouched). For full 15-theorem .olean comparison on Linux
# after running scripts/full.sh, see scripts/compare-olean.py.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 ]] || { echo 'usage: scripts/compare.sh' >&2; exit 2; }
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
unset LEAN_PATH LEAN_SRC_PATH
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
root=$(pwd -P)
prefix=$(lean --print-prefix)
[[ -x "$prefix/bin/con-ron" ]] || { echo 'Missing con-ron in Lean toolchain' >&2; exit 2; }
[[ -d "$root/.lake/packages" ]] || { echo 'Missing .lake/packages; run lake exe cache get first' >&2; exit 2; }
mkdir -p .lake/audit
temp=$(mktemp -d "$root/.lake/audit/comparator.XXXXXXXX")
trap 'rm -rf -- "$temp"' EXIT

work="$temp/work"
config="$temp/config.json"
mkdir -p "$work/.lake"

# Prepare an isolated 11-target copy derived strictly from the committed sources.
python3 -B - "$root" "$work" "$config" "$prefix/bin/con-ron" <<'PY'
import json
from pathlib import Path
import shutil
import sys

root, work, cfg_path, con_ron = map(Path, sys.argv[1:5])
cfg = json.loads((root / "comparator.json").read_text(encoding="utf-8"))
all_targets = [
    "Mott.sector_model",
    "Mott.line_exclusion",
    "Mott.unbounded_plateau",
    "Mott.exact_gaps",
    "Mott.spatial_decay",
    "Mott.phase_separation",
    "Mott.insulating_response",
    "Mott.conducting_response",
    "Mott.condensate_mode",
    "Mott.finite_optics",
    "Mott.grand_gap",
    "Mott.mott_plateau",
    "Mott.mott_clustering",
    "Mott.mott_response",
    "Mott.unit_filling_transition",
]
expected = dict(
    challenge_module="Challenge",
    solution_module="Solution",
    theorem_names=all_targets,
    permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
)
if cfg != expected:
    raise SystemExit("Unexpected submitted comparator.json")

core_targets = all_targets[:11]
split_marker = "/-! ## Sharp strong-coupling threshold `g ≥ 1547 / 50` -/"
for name in ("Challenge.lean", "Solution.lean"):
    text = (root / name).read_text(encoding="utf-8")
    head, tail = text.split(split_marker, 1)
    for t in all_targets[11:]:
        short = t.split(".")[-1]
        if f"theorem {short}" not in tail:
            raise SystemExit(f"Missing {t} after split marker in {name}")
    if name == "Solution.lean":
        head = head.replace("public import Mott.Threshold\n", "")
    (work / name).write_text(head + "end Mott\n", encoding="utf-8")

for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
    shutil.copyfile(root / name, work / name)
(work / "BH").symlink_to(root / "BH")
(work / "Mott").symlink_to(root / "Mott")
(work / ".lake" / "packages").symlink_to(root / ".lake" / "packages")

core_cfg = dict(
    challenge_module="Challenge",
    solution_module="Solution",
    theorem_names=core_targets,
    permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
    external_kernels={"con-ron": [str(con_ron), "--jobs=2", "--verified"]},
)
cfg_path.write_text(json.dumps(core_cfg, indent=2) + "\n", encoding="utf-8")
print("Local external checker: con-ron --jobs=2 --verified (11 enumeration-free targets)", flush=True)
PY

# Reuse already-compiled BH/ and Mott/ .olean artifacts inside the temporary workspace
# via copy-on-write clone (macOS APFS) or hardlink copy (Linux) without mutating $root/.lake/build.
if [[ -d "$root/.lake/build" ]]; then
    if [[ $(uname -s) == Darwin ]]; then
        cp -c -R "$root/.lake/build" "$work/.lake/build"
    else
        cp -al "$root/.lake/build" "$work/.lake/build"
    fi
    rm -f "$work/.lake/build/lib/lean"/Challenge.* "$work/.lake/build/lib/lean"/Solution.*
fi

cd "$work"
lake build Challenge Solution

# Lake 4.36.0 uses Linux namespaces. On Darwin, restrict the entire process tree
# with Seatbelt using a fresh temporary home directory and no network access.
if [[ $(uname -s) == Darwin ]]; then
  profile='(version 1)
(allow default)
(deny network*)
(deny file-write*)
(allow file-write* (subpath (param "TMP")) (literal "/dev/null"))
(deny file-read-data (subpath (param "PRIVATE")))
(allow file-read-data (subpath (param "PROJECT")) (subpath (param "TOOLCHAIN")))'
  /usr/bin/sandbox-exec -D "TMP=$temp" -D "PRIVATE=$HOME" \
    -D "TOOLCHAIN=$prefix" -D "PROJECT=$root" -p "$profile" \
    /usr/bin/env -i "PATH=$prefix/bin:/usr/bin:/bin:/usr/sbin:/sbin" "HOME=$temp" "TMPDIR=$temp/" \
    LEAN_IMPORT_WORKERS=1 LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
    VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 \
    PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C \
    lake comparator --config "$config" --inadvisably-no-sandbox
else
  lake comparator --config "$config"
fi
