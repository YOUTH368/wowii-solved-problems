#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$PWD"
: "${MATHLIB_PACKAGES:?Set path to pinned prebuilt Mathlib & sibling packages}"
LEAN_BIN="${LEAN_BIN:-lean}"
"$LEAN_BIN" --version | grep -F 'version 4.33.1'
external=""
while read -r p sha; do
 [ "$(git -C "$MATHLIB_PACKAGES/$p" rev-parse HEAD)" = "$sha" ]
 d="$MATHLIB_PACKAGES/$p/.lake/build/lib/lean"; [ ! -d "$d" ] || external="${external:+$external:}$d"
done < external-pins.txt
sha256sum -c SHA256SUMS
out=$(mktemp -d); mkdir "$out/objects"
export LEAN_PATH="$out/objects:$external"
while read -r m; do
 (cd lean; "$LEAN_BIN" -j1 -DElab.async=false -DwarningAsError=true -o "$out/objects/$m.olean" "$m.lean") > "$out/$m.log" 2>&1
 cmp "$out/$m.log" "$ROOT/verification/author/$m.log"
 cmp "$out/$m.log" "$ROOT/verification/neutral/$m.log"
 cat "$out/$m.log"
done < MODULES.txt
echo 'PASS strict source-only component replay'
