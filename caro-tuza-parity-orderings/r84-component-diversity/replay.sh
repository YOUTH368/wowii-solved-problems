#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$PWD"
LEAN_BIN="${LEAN_BIN:-lean}"
"$LEAN_BIN" --version | grep -F 'version 4.33.1'
sha256sum -c SHA256SUMS
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT; mkdir "$out/objects"
export LEAN_PATH="$out/objects"
unset LEAN_SRC_PATH
while read -r m; do
  (cd lean; "$LEAN_BIN" -j1 -DElab.async=false -DwarningAsError=true -o "$out/objects/$m.olean" "$m.lean") > "$out/$m.log" 2>&1
  cmp "$out/$m.log" "$ROOT/verification/author/$m.log"
  cmp "$out/$m.log" "$ROOT/verification/neutral/$m.log"
  cat "$out/$m.log"
done < MODULES.txt
echo 'PASS strict source-only replay (Lean 4.33.1, no Mathlib dependencies)'
