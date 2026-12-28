#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
OUT="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
mkdir -p "$OUT/port" "$OUT/logs"
LEAN_BIN="${LEAN_BIN:-lean}"
: "${MATHLIB_PACKAGES:?Set path to pinned prebuilt Mathlib & sibling packages}"
(cd "$ROOT"; sha256sum -c SHA256SUMS)
(cd "$ROOT/upstream"; sha256sum -c SHA256SUMS)
cp -R "$ROOT/upstream/HadwigerLean" "$OUT/port/"
cp "$ROOT/EndpointAudit.lean" "$OUT/port/"
cp "$ROOT/PORT.patch" "$OUT/PORT.patch"
(cd "$OUT/port"; patch --batch --forward -p1 < "$ROOT/PORT.patch")
external=""
while read -r p sha; do
 [ "$(git -C "$MATHLIB_PACKAGES/$p" rev-parse HEAD)" = "$sha" ]
 d="$MATHLIB_PACKAGES/$p/.lake/build/lib/lean"; [ ! -d "$d" ] || external="${external:+$external:}$d"
done < "$ROOT/external-pins.txt"
unset LEAN_SRC_PATH
export LEAN_PATH="$OUT/port:$external"
"$LEAN_BIN" --version | grep -F 'version 4.33.1'
cd "$OUT/port"
for f in HadwigerLean/Hypergraph/Indexed HadwigerLean/Probability/FiniteBernoulli HadwigerLean/Quantitative/BackwardPotential HadwigerLean/Quantitative/MatchingConstants HadwigerLean/Hypergraph/AlmostPerfectMatching HadwigerLean/Quantitative/MatchingApplication; do
 "$LEAN_BIN" -j1 -DElab.async=false -DwarningAsError=true -o "$f.olean" "$f.lean" > "$OUT/logs/$(basename "$f").log" 2>&1
done
"$LEAN_BIN" -j1 -DElab.async=false -DwarningAsError=true EndpointAudit.lean > "$OUT/logs/EndpointAudit.log" 2>&1
cmp "$OUT/logs/EndpointAudit.log" "$ROOT/EndpointAudit.log"
(cd "$OUT"; sha256sum -c "$ROOT/PORT-SHA256SUMS")
echo 'PASS LinearHadwiger pinned source + patch + exact strict near-perfect theorem replay'
