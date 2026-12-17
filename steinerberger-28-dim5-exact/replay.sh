#!/bin/sh
set -eu
sha256sum -c SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
cat ../steinerberger-28-dim5/Steinerberger28Dim5.lean ExactRatio-1.leanpart ExactRatio-2.leanpart ExactRatio-3.leanpart ExactRatio-4.leanpart ExactRatio-5.leanpart ExactRatio-6.leanpart > "$tmp"
printf '%s  %s\n' '879de9d001fdab675e997e003c446c9443feeb7c6f0568056ffbe50fc4a7641c' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
