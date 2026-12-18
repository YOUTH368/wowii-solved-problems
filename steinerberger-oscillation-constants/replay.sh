#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp)
trap 'rm -f "$tmp"' 0
trap 'exit 1' HUP INT TERM
cat PeriodicOscillation.part1.lean PeriodicOscillation.part2.lean | sed '$d' > "$tmp"
cat FixedPeriod.suffix.lean EvenCount.suffix.lean >> "$tmp"
printf '%s  %s\n' 'bb2bdbf45e5e40e9523b55dda9301ff8a6f9feeb03ff0375b328304715e83396' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
