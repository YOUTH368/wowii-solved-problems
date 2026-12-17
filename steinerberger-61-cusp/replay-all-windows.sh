#!/bin/sh
set -eu
sha256sum -c ALL_WINDOWS_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT HUP INT TERM
cat AllWindows-A.leanpart AllWindows-B.leanpart AllWindows-C.leanpart > "$tmp"
printf '%s  %s\n' '6c821398146d7c3173605f4e6b4a34f8bf1cd3b992f1eca76bf1808b1a7e7c91' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
