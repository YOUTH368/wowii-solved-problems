#!/bin/sh
set -eu
b37="$(cd "$b37" && pwd)"
b36="$(cd "$b36" && pwd)"
b35="$(cd "$b35" && pwd)"
b34="$(cd "$b34" && pwd)"
b33="$(cd "$b33" && pwd)"
res33="$(cd "$res33" && pwd)"
lp="$(cd "$b37" && lake env printenv LEAN_PATH)"
lean_bin="$(cd "$b37" && lake env which lean)"
sha256sum -c SHA256SUMS
while read -r checksum src; do
  f=${src%.lean}
  LEAN_PATH="$PWD:$res33:$b33:$b34:$b35:$b36:$b37:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$PWD" -o "$f.olean" "$src"
done < SHA256SUMS
