#!/usr/bin/env bash
# Run in an empty external output directory containing solve.cpp, weight.hpp, and this script.
# Optional arguments select a subset of endpoints: 5770 6150 5935 5975 (default: all four).
set -euo pipefail
CXX=${CXX:-c++}
"$CXX" -std=c++17 -O3 -Wall -Wextra solve.cpp -o solve
sha_cmd() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$@"
    else
        shasum -a 256 "$@"
    fi
}
if [[ $# -gt 0 ]]; then
    endpoints=("$@")
else
    endpoints=(5770 6150 5935 5975)
fi
for p in "${endpoints[@]}"; do
    mkdir "$p"
    (cd "$p"
     if [[ "$p" == 5770 || "$p" == 6150 ]]; then
         ../solve 3 9 "$p" 3230000 41 9982 9844 4
     elif [[ "$p" == 5935 || "$p" == 5975 ]]; then
         ../solve 3 13 "$p" 3210540 41 9982 9844 6
     else
         echo "Unknown endpoint parameter: $p" >&2
         exit 2
     fi
     LC_ALL=C sha_cmd offers.txt v*.bin > manifest.sha256
     sha_cmd manifest.sha256
     wc -lc offers.txt)
done
