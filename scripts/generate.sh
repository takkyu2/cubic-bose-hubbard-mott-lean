#!/usr/bin/env bash
# Run in an empty, dedicated external output tree (Mott/Generated must be absent).
# Arguments: generator script directory, proposal root, [optional tags: FarLow FarHigh Low High].
set -euo pipefail
scripts=$(cd "$1" && pwd -P)
source_dir=$(cd "$2" && pwd -P)
shift 2
test ! -e Mott/Generated
CXX=${CXX:-c++}
if [[ $(uname -s) == Darwin ]]; then
    engine_lib=engine.dylib
    test ! -e "$engine_lib"
    "$CXX" -std=c++17 -O3 -Wall -Wextra -dynamiclib "$scripts/stencil.cpp" -o "$engine_lib"
else
    engine_lib=engine.so
    test ! -e "$engine_lib"
    "$CXX" -std=c++17 -O3 -Wall -Wextra -fPIC -shared "$scripts/stencil.cpp" -o "$engine_lib"
fi
export LC_ALL=C
sha_cmd() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$@"
    else
        shasum -a 256 "$@"
    fi
}
sha_check() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum --check --quiet "$@"
    else
        shasum -a 256 -c --quiet "$@"
    fi
}
generate_endpoint() {
    local t=$1 p=$2 g=$3 m=$4
    (cd "$source_dir/$p"
     sha_cmd manifest.sha256
     sha_check manifest.sha256)
    python3 -B "$scripts/create.py" \
        "$source_dir/$p" . "$p" "$g" "$m" "$m" "$t" --engine "$PWD/$engine_lib"
    local path=Mott/Generated/$t
    (cd "$path"
     find . -type f \( -name '*.lean' -o -name '*.bin' -o -name modules.txt \) -print0 |
        LC_ALL=C sort -z | xargs -0 $(command -v sha256sum >/dev/null 2>&1 && echo "sha256sum" || echo "shasum -a 256") > certificate.sha256
     sha_cmd certificate.sha256
     wc -l modules.txt certificate.sha256)
}
if [[ $# -gt 0 ]]; then
    tags=("$@")
else
    tags=(FarLow FarHigh Low High)
fi
for tag in "${tags[@]}"; do
    case "$tag" in
        FarLow)  generate_endpoint FarLow  5770 323000 4 ;;
        FarHigh) generate_endpoint FarHigh 6150 323000 4 ;;
        Low)     generate_endpoint Low     5935 321054 6 ;;
        High)    generate_endpoint High    5975 321054 6 ;;
        *) echo "Unknown tag: $tag" >&2; exit 2 ;;
    esac
done
