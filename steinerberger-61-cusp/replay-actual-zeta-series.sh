#!/bin/sh
set -eu
sha256sum -c ACTUAL_ZETA_SERIES_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
printf '%s\n' 'import Mathlib.Data.Nat.Totient' 'import Mathlib.NumberTheory.TsumDivisorsAntidiagonal' 'import Mathlib.NumberTheory.LSeries.RiemannZeta' > "$tmp"
cat AlmostEverywhere.lean LpRates.leanpart L1SharpLower.leanpart WeightedPrefixBridge.leanpart ActualLogLeading.part1.leanpart ActualLogLeading.part2.leanpart ActualWeakGrid.leanpart ActualRationalAtoms.leanpart ActualTotientOdd.leanpart ActualZetaSeries.leanpart >> "$tmp"
printf '%s  %s\n' 'fd203d4e01c3e7ff95e96d4ebbdfab72a64122deb98358dd586f2aba41070038' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
