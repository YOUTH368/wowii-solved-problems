#!/bin/sh
set -eu
sha256sum -c LP_RATES_SHA256SUMS
t="$(mktemp)"
trap 'rm -f "$t"' EXIT HUP INT TERM
cat AlmostEverywhere.lean LpRates.leanpart > "$t"
printf '%s  %s\n' '3924c966d064796de80d4a0b0d928ee41cf636501d9d54bebdfe1834d28d770e' "$t" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$t"
