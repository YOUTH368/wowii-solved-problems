#!/bin/sh
set -eu
sha256sum -c SHA256SUMS
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
P=../steinerberger-28-positive-hole
Q=../steinerberger-28-ge33-canonical
S=../steinerberger-28-dim7
cat "$P"/BandBase-1.leanpart "$P"/BandBase-2.leanpart "$P"/BandBase-3.leanpart "$P"/BandBase-4.leanpart "$P"/BandBase-5.leanpart > "$D/BandBase.lean"
cat "$P"/GeFiveGeometry.lean "$P"/SetPrerequisites.leanpart "$P"/PositiveHoleEvariance.leanpart > "$D/GeFiveAll.lean"
cat "$Q"/UniqueMomentCore.leanpart "$Q"/UniqueMomentZero-A.leanpart "$Q"/UniqueMomentZero-B.leanpart > "$D/UniqueMomentBase.lean"
cp "$Q"/UniqueVerifiedCoupledGamma.lean "$Q"/UniqueSphereIsotropy.lean "$D/"
cp "$S"/Dim7SphereHeight.lean "$S"/Dim7Scalar.lean "$S"/Dim7AngularMean.lean "$S"/Dim7Normalized.lean "$S"/Dim7Borel.lean "$D/"
cp ./*.lean CLOSURE_SHA256SUMS "$D/"
(cd "$D" && sha256sum -c CLOSURE_SHA256SUMS)
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
while read -r checksum src; do
  f=${src%.lean}
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$f.olean" "$D/$src"
done < CLOSURE_SHA256SUMS
