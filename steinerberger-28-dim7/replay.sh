#!/bin/sh
set -eu
sha256sum -c SHA256SUMS
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
P=../steinerberger-28-positive-hole
Q=../steinerberger-28-ge33-canonical
cat "$P"/BandBase-1.leanpart "$P"/BandBase-2.leanpart "$P"/BandBase-3.leanpart "$P"/BandBase-4.leanpart "$P"/BandBase-5.leanpart > "$D/BandBase.lean"
cat "$P"/GeFiveGeometry.lean "$P"/SetPrerequisites.leanpart "$P"/PositiveHoleEvariance.leanpart > "$D/GeFiveAll.lean"
cat "$Q"/UniqueMomentCore.leanpart "$Q"/UniqueMomentZero-A.leanpart "$Q"/UniqueMomentZero-B.leanpart > "$D/UniqueMomentBase.lean"
cp "$Q"/UniqueVerifiedCoupledGamma.lean "$Q"/UniqueSphereIsotropy.lean "$D/"
cp Dim7Scalar.lean Dim7SphereHeight.lean Dim7AngularMean.lean Dim7Normalized.lean Dim7Borel.lean MODULE_SHA256SUMS "$D/"
(cd "$D" && sha256sum -c MODULE_SHA256SUMS)
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
for f in BandBase GeFiveAll UniqueMomentBase UniqueVerifiedCoupledGamma UniqueSphereIsotropy Dim7Scalar Dim7SphereHeight Dim7AngularMean Dim7Normalized Dim7Borel; do
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$f.olean" "$D/$f.lean" || exit 1
done
