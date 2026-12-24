#!/usr/bin/env bash
# Full 15-theorem build and certificate pipeline.
# Run from the repository root with MOTT_OUT_DIR pointing to an existing empty directory outside the repo.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$(pwd -P)
export PATH="$HOME/.elan/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export LC_ALL=C
sha_cmd() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$@"
    else
        shasum -a 256 "$@"
    fi
}
lake_dynlib() {
    local lib
    lib=$(lean --print-libdir)
    if [[ -f "$lib/libLake_shared.dylib" ]]; then
        echo "$lib/libLake_shared.dylib"
    else
        echo "$lib/libLake_shared.so"
    fi
}
mode=${1:?Use base | propose | generate PROPOSALS | prove [--jobs N] | finish COMPILED_TREE}
shift
if [[ "$mode" == base ]]; then
    imports=()
    while IFS= read -r mod; do
        imports+=("$mod")
    done < <(awk '$1=="public" && $2=="import" && $3!="Mott.Threshold" {print $3}' Solution.lean)
    test "${#imports[@]}" -gt 0
    lake build Challenge "${imports[@]}"
    exit
fi
out=$(cd "${MOTT_OUT_DIR:?set MOTT_OUT_DIR to an existing external output directory}" && pwd -P)
test -d "$out" && test "$out" != "$root" || exit 2
if [[ "$mode" != prove ]]; then
    if [[ -n "$(ls -A "$out")" ]]; then
        echo "Expected an empty directory for $mode: $out" >&2
        exit 2
    fi
fi
case "$mode" in
propose)
    cp scripts/{solve.cpp,weight.hpp,packets.sh} "$out/"
    (cd "$out"; sha_cmd packets.sh solve.cpp weight.hpp; bash packets.sh "$@")
    if [[ $# -eq 0 ]]; then
        python3 -B scripts/check-packets.py proposals "$out"
    else
        tags=()
        for p in "$@"; do
            case "$p" in
                5770) tags+=(FarLow) ;;
                6150) tags+=(FarHigh) ;;
                5935) tags+=(Low) ;;
                5975) tags+=(High) ;;
            esac
        done
        python3 -B scripts/check-packets.py proposals "$out" --tags "${tags[@]}"
    fi
    ;;
generate)
    proposal=$(cd "$1" && pwd -P)
    shift
    if [[ $# -eq 0 ]]; then
        python3 -B scripts/check-packets.py proposals "$proposal"
    else
        python3 -B scripts/check-packets.py proposals "$proposal" --tags "$@"
    fi
    sha_cmd scripts/{generate.sh,prices.py,stencil.py,stencil.cpp,create.py}
    (cd "$out"; bash "$root/scripts/generate.sh" "$root/scripts" "$proposal" "$@")
    if [[ $# -eq 0 ]]; then
        python3 -B scripts/check-packets.py source "$out"
    else
        python3 -B scripts/check-packets.py source "$out" --tags "$@"
    fi
    ;;
prove)
    tag_args=()
    prev=""
    in_tags=0
    for arg in "$@"; do
        if [[ "$arg" == --tags ]]; then
            in_tags=1
            tag_args=(--tags)
        elif [[ "$in_tags" -eq 1 && "$arg" == --* ]]; then
            in_tags=0
        elif [[ "$in_tags" -eq 1 ]]; then
            tag_args+=("$arg")
        fi
        prev="$arg"
    done
    if [[ ${#tag_args[@]} -gt 0 ]]; then
        python3 -B scripts/check-packets.py source "$out" "${tag_args[@]}"
    else
        python3 -B scripts/check-packets.py source "$out"
    fi
    MOTT_OUT_DIR="$out" bash scripts/build-packets.sh "$@"
    ;;
finish)
    # The compiled packet tree is immutable. Bind its base modules to the
    # independently compiled ordinary modules in the current checkout.
    packet=$(cd "$1" && pwd -P)
    python3 -B scripts/check-packets.py compiled "$packet"
    lib="$root/.lake/build/lib/lean"
    test -f "$lib/Challenge.olean"
    test -f "$lib/Mott/Bundle.olean"
    test -f "$root/Mott/Threshold.lean"
    test ! -e "$lib/Mott/Threshold.olean"
    test ! -e "$lib/Mott/Generated"
    test ! -e "$lib/Solution.olean"
    for f in "$packet"/Mott/*.olean; do
        cmp -s "$f" "$lib/Mott/${f##*/}" || { echo "Different base module $f" >&2; exit 1; }
    done
    mkdir "$out/Mott"
    for f in "$lib"/Mott/*.olean* "$lib"/Mott/*.ir; do
        test -f "$f" || continue
        ln -s "$f" "$out/Mott/"
    done
    ln -s "$packet/Mott/Generated" "$out/Mott/Generated"
    export LEAN_PATH="$out:$lib:$(printf "%s:" "$root"/.lake/packages/*/.lake/build/lib/lean)"
    for f in Mott/Threshold Solution; do
        test ! -e "$out/$f.olean"
        lean -j1 -s65536 -DautoImplicit=false --root=. -o "$out/$f.olean" "$f.lean"
    done
    lean -j1 -s65536 Axioms.lean
    lean -j1 -s65536 scripts/Derived.lean
    {
        echo Solution
        find BH Mott -type f -name '*.lean' | sed -e 's/\.lean$//' -e 's|/|.|g'
        (cd "$packet"; find Mott/Generated -type f -name '*.lean' | sed -e 's/\.lean$//' -e 's|/|.|g')
    } | LC_ALL=C sort > "$out/modules.txt"
    lean -j1 -s65536 --load-dynlib="$(lake_dynlib)" --run scripts/Interface.lean \
        comparator.json "$out/modules.txt"
    sha_cmd Challenge.lean Solution.lean Mott/Threshold.lean comparator.json "$out/modules.txt"
    ;;
*)
    echo 'Use base | propose | generate PROPOSALS | prove [--jobs N] | finish COMPILED_TREE' >&2
    exit 2
    ;;
esac
