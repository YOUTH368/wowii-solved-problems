#!/bin/sh
set -eu
sha256sum -c EULER_SHA256SUMS
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
for f in REGSBase REGSRank REGSPath; do
  LEAN_PATH="$PWD:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$PWD" -o "$f.olean" "$f.lean" || exit 1
done
LEAN_PATH="$PWD:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --stdin < REGSFinal.lean
