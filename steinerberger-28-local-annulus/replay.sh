#!/bin/sh
set -eu
donor="$(cd "$1" && pwd)"
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
cat "$donor"/BandBase-1.leanpart "$donor"/BandBase-2.leanpart "$donor"/BandBase-3.leanpart "$donor"/BandBase-4.leanpart "$donor"/BandBase-5.leanpart > "$D/BandBase.lean"
printf '%s  %s\n' e8a2ba8d268e22a48e4505bb8ea2de0f3eeb08e2ad70bc26ebb72ecf44aa6e9d "$D/BandBase.lean" | sha256sum -c -
cat Stein28ActualLocalAnnulus.part1.lean Stein28ActualLocalAnnulus.part2.lean > "$D/Stein28ActualLocalAnnulus.lean"
printf '%s  %s\n' a727ab4937314084bf89126fff74fa0c4a59eafb07d907f48ee92d06d4045fa6 "$D/Stein28ActualLocalAnnulus.lean" | sha256sum -c -
lp="$(cd "$donor" && lake env printenv LEAN_PATH)"
lean_bin="$(cd "$donor" && lake env which lean)"
LEAN_PATH="$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/BandBase.olean" "$D/BandBase.lean"
printf '%s  %s\n' 610e998089561ae46fef8415d6bcec44cf5d7f2e98ee7b1574afc2c084ada15c "$donor/GeFiveGeometry.lean" | sha256sum -c -
cp "$donor/GeFiveGeometry.lean" Stein28InnerMassQuantitative.lean "$D/"
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/Stein28ActualLocalAnnulus.olean" "$D/Stein28ActualLocalAnnulus.lean"
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/GeFiveGeometry.olean" "$D/GeFiveGeometry.lean"
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/Stein28InnerMassQuantitative.olean" "$D/Stein28InnerMassQuantitative.lean"
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --stdin < Stein28ActualLocalQuantitative.lean
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --stdin < Stein28ActualLocalRegions.lean
