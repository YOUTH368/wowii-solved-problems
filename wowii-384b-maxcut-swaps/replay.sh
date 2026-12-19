#!/bin/sh
set -eu
a="$(cd "$1" && pwd)"
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
echo "1a6ab8c37988f97a4dfd7b689a0e45f655bb45bd26be1e8071c15861a8d1280b  $a/Anchor41.lean" | sha256sum -c -
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
lean_bin="$(cd "$a" && lake env which lean)"
lp="$(cd "$a" && lake env printenv LEAN_PATH)"
LEAN_PATH="$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$a" -o "$D/Anchor41.olean" "$a/Anchor41.lean"
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --stdin < W384FragileHighSideSwap.lean
