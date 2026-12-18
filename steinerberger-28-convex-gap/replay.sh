#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$(pwd)
repo=$(git rev-parse --show-toplevel)
pin=f38815bd10adf2fbd94ca605d636e46217411673
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' 0
trap 'exit 1' HUP INT TERM
for f in Steinerberger28Shell.lean PaperCompact.lean PaperAttain.lean BandBase.lean GeFiveAll.lean; do
  git -C "$repo" show "$pin:manuscripts/audit/$f" > "$tmp/$f"
done
cp "$here/Steinerberger28ConvexGap.leanpart" "$tmp/"
(cd "$tmp" && sha256sum -c "$here/SHA256SUMS")
{
  cat "$tmp/Steinerberger28Shell.lean"; printf '\n'
  for f in PaperCompact.lean PaperAttain.lean; do
    sed '/^import /d' "$tmp/$f"; printf '\n'
  done
  sed -n '2909,$p' "$tmp/BandBase.lean" | sed '/^import /d'; printf '\n'
  sed -n '1,1156p' "$tmp/GeFiveAll.lean" | sed '/^import /d'; printf '\n'
  cat "$tmp/Steinerberger28ConvexGap.leanpart"
} > "$tmp/Full.lean"
(cd "$tmp" && printf '%s\n' '582028b21042c409f76540182c4559bbb25f83fd3292776c331eb758397b96a9  Full.lean' | sha256sum -c -)
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp/Full.lean"
