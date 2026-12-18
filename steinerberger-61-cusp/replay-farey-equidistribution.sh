#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c ACTUAL_ZETA_SERIES_SHA256SUMS
sha256sum -c ACTUAL_ATOM_TAN_SHA256SUMS
sha256sum -c FAREY_DENOMINATOR_TAIL_SHA256SUMS
sha256sum -c FAREY_QUANTITATIVE_SHA256SUMS
sha256sum -c FAREY_EQUIDISTRIBUTION_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' 0
trap 'exit 1' HUP INT TERM
cat FareyEquidistributionHeader.leanpart FareyHeader.leanpart ActualAtomTanHeader.leanpart > "$tmp"
printf '%s\n' 'import Mathlib.Data.Nat.Totient' 'import Mathlib.NumberTheory.TsumDivisorsAntidiagonal' 'import Mathlib.NumberTheory.LSeries.RiemannZeta' >> "$tmp"
cat AlmostEverywhere.lean LpRates.leanpart L1SharpLower.leanpart WeightedPrefixBridge.leanpart ActualLogLeading.part1.leanpart ActualLogLeading.part2.leanpart ActualWeakGrid.leanpart ActualRationalAtoms.leanpart ActualTotientOdd.leanpart ActualZetaSeries.leanpart ActualAtomTan.leanpart AtomTailBounds.leanpart FareyArithmetic.leanpart FareyActual.leanpart FareyQuantitative.leanpart FareyRamanujanModes.leanpart FareyWeakLimit.leanpart >> "$tmp"
printf '%s  %s\n' 'ebd6002e4621c32b8fa5ef680333ecb77aebae266b372685e239e9b70a7380c9' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
