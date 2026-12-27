#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$PWD"
BASE="$(cd "../r88-divisor-hamilton-construction" && pwd)"
LEAN_BIN="${LEAN_BIN:-lean}"
"$LEAN_BIN" --version | grep -F 'version 4.33.1'
(cd "$BASE"; echo '200f09df7dc97ddd634dcf35bf8e6ef39641bb104b521c1df8012aeb6b57e253  SHA256SUMS' | sha256sum -c -; sha256sum -c SHA256SUMS)
sha256sum -c SHA256SUMS
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT; mkdir "$out/objects"
unset LEAN_SRC_PATH
: "${MATHLIB_PACKAGES:?Set path to pinned prebuilt Mathlib & sibling packages}"
external=""
while read -r p sha; do
 [ "$(git -C "$MATHLIB_PACKAGES/$p" rev-parse HEAD)" = "$sha" ]
 d="$MATHLIB_PACKAGES/$p/.lake/build/lib/lean"; [ ! -d "$d" ] || external="${external:+$external:}$d"
done < "$BASE/external-pins.txt"
export LEAN_PATH="$out/objects:$external"
for pack in "$BASE" "$ROOT"; do
 while read -r m; do
  (cd "$pack/lean"; "$LEAN_BIN" -j1 -DElab.async=false -DwarningAsError=true -o "$out/objects/$m.olean" "$m.lean") > "$out/$m.log" 2>&1
  cmp "$out/$m.log" "$pack/verification/author/$m.log"
  cmp "$out/$m.log" "$pack/verification/neutral/$m.log"
  cat "$out/$m.log"
 done < "$pack/MODULES.txt"
done
echo 'PASS strict base + extension source-only replay'
