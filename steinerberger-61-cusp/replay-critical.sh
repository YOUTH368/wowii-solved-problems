#!/bin/sh
set -eu
sha256sum -c CRITICAL_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
cat Critical-A.leanpart Critical-B.leanpart > "$tmp"
printf '%s  %s\n' 'b7874c082482494797607358f3087d2924bc3b35ae5faf142b42e40d4610d9f2' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
