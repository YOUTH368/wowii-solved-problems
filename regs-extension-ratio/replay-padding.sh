#!/bin/sh
set -eu
sha256sum -c PADDING_SHA256SUMS
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
cp REGSBase.lean IsolatedPadding.lean "$D/"
cat TriangleChain-A.leanpart TriangleChain-B.leanpart > "$D/TriangleChain.lean"
printf '%s  %s\n' '3e1e0ed9b07bfccd584c9905041dfe93c541672fb610228f235ab4ac196f9aa1' "$D/TriangleChain.lean" | sha256sum -c -
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
for f in REGSBase TriangleChain IsolatedPadding; do
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$f.olean" "$D/$f.lean" || exit 1
done
