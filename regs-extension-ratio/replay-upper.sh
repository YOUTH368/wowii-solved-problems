#!/bin/sh
set -eu
sha256sum -c UPPER_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
cat UpperImports.leanpart OddFamily.leanpart CoverCompatibility.leanpart ElementaryUpper.leanpart > "$tmp"
printf '%s  %s\n' '5d84bff4df9634bc4e0b7c7e5b319afeb0a304fd623784ac9ac52b2b8ddabc27' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
