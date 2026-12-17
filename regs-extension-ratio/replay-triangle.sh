#!/bin/sh
set -eu
sha256sum -c TRIANGLE_SHA256SUMS
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
LEAN_PATH="$PWD:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$PWD" -o REGSBase.olean REGSBase.lean
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
cat TriangleChain-A.leanpart TriangleChain-B.leanpart > "$tmp"
printf '%s  %s\n' '3e1e0ed9b07bfccd584c9905041dfe93c541672fb610228f235ab4ac196f9aa1' "$tmp" | sha256sum -c -
LEAN_PATH="$PWD:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
