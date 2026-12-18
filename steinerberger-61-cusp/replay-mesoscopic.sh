#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c MESOSCOPIC_SHA256SUMS
tmp="$(mktemp)"
trap 'rm -f "$tmp"' 0
trap 'exit 1' HUP INT TERM
cat MesoscopicHeader.leanpart AllWindows-A.leanpart AllWindows-B.leanpart AllWindows-C.leanpart MesoscopicSuffix.leanpart MesoscopicHyperfactorial.leanpart > "$tmp"
printf '%s  %s\n' '73c68dcf0342e0765dd5fa42b52d40230e1c6e8eda8a40831c5f1fae625773c3' "$tmp" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$tmp"
