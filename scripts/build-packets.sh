#!/usr/bin/env bash
# Run from the repository root after building Mott.Bundle.
# The generated source root ($MOTT_OUT_DIR) must be an existing directory outside the repository.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1
root=$(pwd -P)
test -f "$root"/.lake/build/lib/lean/Mott/Bundle.olean
test -f "$root"/scripts/compile-packets.py
cd "${MOTT_OUT_DIR:?set MOTT_OUT_DIR to an existing external output directory}"
test "$(pwd -P)" != "$root"
test -d Mott/Generated
# A single namespace requires a single search root. Symlink only already-built
# base modules, never write through these links, and never copy artifacts back.
mkdir -p Mott
for f in "$root"/.lake/build/lib/lean/Mott/*.olean* "$root"/.lake/build/lib/lean/Mott/*.ir; do
    test -f "$f" || continue
    name=Mott/${f##*/}
    if test -L "$name"; then
        test "$(readlink "$name")" = "$f"
    else
        test ! -e "$name"
        ln -s "$f" "$name"
    fi
done
export LEAN_PATH="$PWD:$root/.lake/build/lib/lean:$(printf "%s:" "$root"/.lake/packages/*/.lake/build/lib/lean)"
python3 -B "$root"/scripts/compile-packets.py "$@"
