#!/bin/sh
set -eu
sha256sum -c L1_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
cat AlmostEverywhere.lean L1Convergence.leanpart MeanZero.leanpart > "$tmp"
printf '%s  %s\n' 'c9d2767b995711533697a2f6816ff5eb891b13fe31ce00b775effb07936864be' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
