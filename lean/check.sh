#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
packages="${MATHLIB_PACKAGES:-$PWD/.lake/packages}"
test -d "$packages/mathlib/.lake/build/lib/lean/Mathlib" || { echo 'Run lake update and lake exe cache get first.' >&2; exit 1; }
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
for dir in "$packages"/*/.lake/build/lib/lean; do
    if test -d "$dir"; then LEAN_PATH="$LEAN_PATH:$dir"; fi
done
compiler="${LEAN_BIN:-lean}"
"$compiler" --version | tee "$out/version"
grep -q 'version 4.33.1,' "$out/version"
while read -r name; do
    printf 'Checking %s\n' "$name"
    "$compiler" -DwarningAsError=true -o "$out/${name%.lean}.olean" "$name" | tee "$out/$name.log"
done < modules.txt
python3 inspect_reports.py "$out"

