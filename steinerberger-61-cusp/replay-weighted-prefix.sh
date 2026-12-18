#!/bin/sh
set -eu
sha256sum -c WEIGHTED_PREFIX_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
cat AlmostEverywhere.lean LpRates.leanpart L1SharpLower.leanpart WeightedPrefixBridge.leanpart > "$tmp"
printf '%s  %s\n' 'cd4894f35fb7e3a742e5753065386cd742a8da0b19dd91b32a659fc0ed2aa76e' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
