#!/bin/sh
set -eu
sha256sum -c SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
cat OddFamily.leanpart MaximumCardinality.leanpart > "$tmp"
printf '%s  %s\n' '6e99276b22555a6ea42a562412d22f0e4953aa06ae9defde5984b1b82514ddf0' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
