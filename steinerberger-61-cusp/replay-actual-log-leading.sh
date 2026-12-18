#!/bin/sh
set -eu
sha256sum -c ACTUAL_LOG_LEADING_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
cat AlmostEverywhere.lean LpRates.leanpart L1SharpLower.leanpart WeightedPrefixBridge.leanpart ActualLogLeading.part1.leanpart ActualLogLeading.part2.leanpart > "$tmp"
printf '%s  %s\n' '042e40408e20e4a503cc15db055a12cfc966c58cb3ccc4ddef5c9d5c3e0f7d18' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
