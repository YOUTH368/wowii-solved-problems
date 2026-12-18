#!/bin/sh
set -eu
sha256sum -c ACTUAL_RATIONAL_ATOMS_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
cat AlmostEverywhere.lean LpRates.leanpart L1SharpLower.leanpart WeightedPrefixBridge.leanpart ActualLogLeading.part1.leanpart ActualLogLeading.part2.leanpart ActualWeakGrid.leanpart ActualRationalAtoms.leanpart > "$tmp"
printf '%s  %s\n' '8594e194ad75aea1f1f10f3030951bbffa8fb5ffb9a9e2c807c3826064c23620' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
