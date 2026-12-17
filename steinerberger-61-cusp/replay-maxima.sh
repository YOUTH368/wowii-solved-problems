#!/bin/sh
set -eu
sha256sum -c MAXIMA_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
cat AlmostEverywhere.lean L1Convergence.leanpart MeanZero.leanpart MovingHarmonic.leanpart UpperEnvelope.leanpart MaximumConvergence.leanpart > "$tmp"
printf '%s  %s\n' '8f08e28b8991523348e656225e767bc8dc4d238d3aa4efe66a97a35628fe04bc' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
