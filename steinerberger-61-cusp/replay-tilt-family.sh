#!/bin/sh
set -eu
sha256sum -c TILT_FAMILY_SHA256SUMS
t="$(mktemp)"
trap 'rm -f "$t"' EXIT HUP INT TERM
{ printf 'import Mathlib\n'; cat AllWindows-A.leanpart AllWindows-B.leanpart AllWindows-C.leanpart ArbitraryCritical.leanpart TiltFamily.leanpart; } > "$t"
printf '%s  %s\n' 'f0336e8752f5be454bc82b1d0c9340fb806ca91a9c038d0693116131f6cc5f41' "$t" | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < "$t"
