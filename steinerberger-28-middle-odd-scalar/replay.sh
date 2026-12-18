#!/bin/sh
set -eu
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
E="../steinerberger-28-middle-even-scalar"
cp "$E/EvenMiddleRaw.lean" "$E/EvenMiddleMath.lean" "$D/"
cp OddMiddleRaw.lean OddMiddleData.lean OddMiddleMath.lean OddMiddleWrappers.lean OddMiddleDerivative.lean "$D/"
cp CLOSURE_SHA256SUMS "$D/"
(cd "$D" && sha256sum -c CLOSURE_SHA256SUMS)
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
while read -r checksum src; do
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/${src%.lean}.olean" "$D/$src"
done < CLOSURE_SHA256SUMS
