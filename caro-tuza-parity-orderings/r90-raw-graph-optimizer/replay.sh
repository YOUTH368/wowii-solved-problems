#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$PWD"
BASE0="$(cd "../r88-executable-flow-optimizer" && pwd)"
BASE="$(cd "../r89-quadratic-graph-recognition" && pwd)"
LEAN_BIN="${LEAN_BIN:-lean}"
"$LEAN_BIN" --version | grep -F 'version 4.33.1'
(cd "$BASE0"; echo '46015aed18ce40407b0b7c64005ef55b172596209393231ca14318efe31f6cef  SHA256SUMS' | sha256sum -c -; sha256sum -c SHA256SUMS)
(cd "$BASE"; echo '4647fe3638f10a9f48514efd5650bf4d5c0f8fcff29a565c309b7ecc67b8cdb9  SHA256SUMS' | sha256sum -c -; sha256sum -c SHA256SUMS)
sha256sum -c SHA256SUMS
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT; mkdir "$out/objects"
unset LEAN_SRC_PATH
export LEAN_PATH="$out/objects"
for pack in "$BASE0" "$BASE" "$ROOT"; do
 while read -r m; do
  (cd "$pack/lean"; "$LEAN_BIN" -j1 -DElab.async=false -DwarningAsError=true -o "$out/objects/$m.olean" "$m.lean") > "$out/$m.log" 2>&1
  cmp "$out/$m.log" "$pack/verification/author/$m.log"
  cmp "$out/$m.log" "$pack/verification/neutral/$m.log"
  cat "$out/$m.log"
 done < "$pack/MODULES.txt"
done
echo 'PASS strict base + extension source-only replay'
