#!/bin/sh
set -eu
sha256sum -c SOURCE_SHA256SUMS
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
P=../steinerberger-28-positive-hole
cat "$P"/BandBase-1.leanpart "$P"/BandBase-2.leanpart "$P"/BandBase-3.leanpart "$P"/BandBase-4.leanpart "$P"/BandBase-5.leanpart > "$D/BandBase.lean"
cat "$P"/GeFiveGeometry.lean "$P"/SetPrerequisites.leanpart "$P"/PositiveHoleEvariance.leanpart > "$D/GeFiveAll.lean"
cat UniqueMomentCore.leanpart UniqueMomentZero-A.leanpart UniqueMomentZero-B.leanpart > "$D/UniqueMomentBase.lean"
cat UniqueDGe33Thick-A.leanpart UniqueDGe33Thick-B.leanpart > "$D/UniqueDGe33Thick.lean"
cp UniqueVerifiedCoupledGamma.lean UniqueSphereIsotropy.lean UniqueThinGeometric.lean UniqueDGe33Final.lean UniqueDGe33Borel.lean MODULE_SHA256SUMS "$D/"
(cd "$D" && sha256sum -c MODULE_SHA256SUMS)
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
for f in BandBase GeFiveAll UniqueMomentBase UniqueVerifiedCoupledGamma UniqueSphereIsotropy UniqueThinGeometric UniqueDGe33Thick UniqueDGe33Final UniqueDGe33Borel; do
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$f.olean" "$D/$f.lean" || exit 1
done
