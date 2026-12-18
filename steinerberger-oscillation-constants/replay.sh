#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp)
trap 'rm -f "$tmp"' 0
trap 'exit 1' HUP INT TERM
cat PeriodicOscillation.part1.lean PeriodicOscillation.part2.lean | sed '$d' > "$tmp"
cat FixedPeriod.suffix.lean >> "$tmp"
printf '%s  %s\n' '86b68f0b79fca691fc962eff5896a5857a58d3465bd53fb4771e76d1d3413283' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
