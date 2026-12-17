#!/bin/sh
set -eu
sha256sum -c RATIONAL_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
cat AllWindows-A.leanpart AllWindows-B.leanpart AllWindows-C.leanpart RationalRate.leanpart > "$tmp"
printf '%s  %s\n' '720095b5b39bf0af2aacc4af0c73c747880e7310b97e3287214b5a3538e913e3' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
