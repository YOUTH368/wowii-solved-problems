#!/bin/sh
set -eu
sha256sum -c ARBITRARY_CRITICAL_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
cat AllWindows-A.leanpart AllWindows-B.leanpart AllWindows-C.leanpart ArbitraryCritical.leanpart > "$tmp"
printf '%s  %s\n' '4a79a79fe7fb2b9dd4d66080ba73b3e4f5fd3021eab41982e340087dd8b692f8' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
