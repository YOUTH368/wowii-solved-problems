#!/bin/sh
set -eu
sha256sum -c ACTUAL_TOTIENT_ODD_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
printf '%s\n' 'import Mathlib.Data.Nat.Totient' > "$tmp"
cat AlmostEverywhere.lean LpRates.leanpart L1SharpLower.leanpart WeightedPrefixBridge.leanpart ActualLogLeading.part1.leanpart ActualLogLeading.part2.leanpart ActualWeakGrid.leanpart ActualRationalAtoms.leanpart ActualTotientOdd.leanpart >> "$tmp"
printf '%s  %s\n' 'e0347d031af3f883eafe507ace225f32d9f401b8d7fe7dec17cb41b9e4bf0663' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
