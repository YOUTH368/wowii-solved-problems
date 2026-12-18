#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c ACTUAL_ZETA_SERIES_SHA256SUMS
sha256sum -c ACTUAL_ATOM_TAN_SHA256SUMS
sha256sum -c FAREY_DENOMINATOR_TAIL_SHA256SUMS
sha256sum -c FAREY_QUANTITATIVE_SHA256SUMS
sha256sum -c FAREY_EQUIDISTRIBUTION_SHA256SUMS
sha256sum -c FAREY_SMOOTH_DISCREPANCY_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' 0
trap 'exit 1' HUP INT TERM
cat FareySmoothHeader.leanpart FareyEquidistributionHeader.leanpart FareyHeader.leanpart ActualAtomTanHeader.leanpart > "$tmp"
printf '%s\n' 'import Mathlib.Data.Nat.Totient' 'import Mathlib.NumberTheory.TsumDivisorsAntidiagonal' 'import Mathlib.NumberTheory.LSeries.RiemannZeta' >> "$tmp"
cat AlmostEverywhere.lean LpRates.leanpart L1SharpLower.leanpart WeightedPrefixBridge.leanpart ActualLogLeading.part1.leanpart ActualLogLeading.part2.leanpart ActualWeakGrid.leanpart ActualRationalAtoms.leanpart ActualTotientOdd.leanpart ActualZetaSeries.leanpart ActualAtomTan.leanpart AtomTailBounds.leanpart FareyArithmetic.leanpart FareyActual.leanpart FareyQuantitative.leanpart FareyRamanujanModes.leanpart FareyWeakLimit.leanpart FareySmoothDiscrepancy.leanpart >> "$tmp"
printf '%s  %s\n' 'a7b02f0d450a7dfddeda721d3160a9c51cace3be46cb94fa445ba0fa91885b64' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
