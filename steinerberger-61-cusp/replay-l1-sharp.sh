#!/bin/sh
set -eu
sha256sum -c L1_SHARP_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
cat AlmostEverywhere.lean LpRates.leanpart L1SharpLower.leanpart > "$tmp"
printf '%s  %s\n' 'ca1fd0427f0cd025d1d8c66c3b128aaf775e84d7cb749d8a700e30b72f2579fd' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
