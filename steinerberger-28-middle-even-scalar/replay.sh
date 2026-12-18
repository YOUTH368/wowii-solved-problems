#!/bin/sh
set -eu
sha256sum -c SHA256SUMS
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
cat EvenMiddleData.part1 EvenMiddleData.part2 > "$D/EvenMiddleData.lean"
printf '%s  %s\n' '2317512fed88c17b0e7adce641554c63ee10b01e31203825b318dcbf87004641' "$D/EvenMiddleData.lean" | sha256sum -c -
cp EvenMiddleRaw.lean EvenMiddleMath.lean EvenMiddleWrappers.lean "$D/"
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
for m in EvenMiddleRaw EvenMiddleData EvenMiddleMath EvenMiddleWrappers; do
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$m.olean" "$D/$m.lean"
done
