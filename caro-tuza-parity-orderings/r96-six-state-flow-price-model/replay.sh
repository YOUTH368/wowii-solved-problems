#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$PWD"
LEAN_BIN="${LEAN_BIN:-lean}"
"$LEAN_BIN" --version | grep -F 'version 4.33.1'
BASE0="$(cd "../r88-executable-flow-optimizer" && pwd)"
(cd "$BASE0"; echo "46015aed18ce40407b0b7c64005ef55b172596209393231ca14318efe31f6cef  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE1="$(cd "../r89-quadratic-graph-recognition" && pwd)"
(cd "$BASE1"; echo "4647fe3638f10a9f48514efd5650bf4d5c0f8fcff29a565c309b7ecc67b8cdb9  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE2="$(cd "../r90-raw-graph-optimizer" && pwd)"
(cd "$BASE2"; echo "e119e93bc2f60bf7922a5e5b497c883abe37ef4d37aae6c57295f3ba06555a2e  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE3="$(cd "../r91-weighted-class-cost" && pwd)"
(cd "$BASE3"; echo "6b047ff18aae841cb87319a9d809a43a2a99c8d4157ea5b96dd1d40d2b9b6950  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE4="$(cd "../r93-arbitrary-signature-costs" && pwd)"
(cd "$BASE4"; echo "8034391259c5a88f32cb43f68782cf82eb423447fbfbc9b2f60e22e6e71ec993  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE5="$(cd "../r94-heterogeneous-global-optimizer" && pwd)"
(cd "$BASE5"; echo "9a7b5854a1830bec603b9aa6f28c39887c659dc42b1078ffb0cd9d37ded3c3f7  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE6="$(cd "../r95-finite-price-epigraph" && pwd)"
(cd "$BASE6"; echo "8cb2b4ab7e4315ddfa52d0537d1f2695901f6fb462778749ab7310418dcb2433  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
sha256sum -c SHA256SUMS
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT; mkdir "$out/objects"
unset LEAN_SRC_PATH
: "${MATHLIB_PACKAGES:?Set path to pinned prebuilt Mathlib & sibling packages}"
external=""
while read -r p sha; do
 [ "$(git -C "$MATHLIB_PACKAGES/$p" rev-parse HEAD)" = "$sha" ]
 d="$MATHLIB_PACKAGES/$p/.lake/build/lib/lean"; [ ! -d "$d" ] || external="${external:+$external:}$d"
done < "$ROOT/external-pins.txt"
export LEAN_PATH="$out/objects:$external"
for pack in "$BASE0" "$BASE1" "$BASE2" "$BASE3" "$BASE4" "$BASE5" "$BASE6" "$ROOT"; do
 while read -r m; do
  (cd "$pack/lean"; "$LEAN_BIN" -j1 -DElab.async=false -DwarningAsError=true -o "$out/objects/$m.olean" "$m.lean") > "$out/$m.log" 2>&1
  cmp "$out/$m.log" "$pack/verification/author/$m.log"
  cmp "$out/$m.log" "$pack/verification/neutral/$m.log"
  cat "$out/$m.log"
 done < "$pack/MODULES.txt"
done
echo 'PASS strict base + extension source-only replay'
