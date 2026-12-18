#!/bin/sh
set -eu
cd "$(dirname "$0")"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
P="../steinerberger-28-positive-hole"
Q="../steinerberger-28-ge33-canonical"
G="../steinerberger-28-shell-geometry"
O="../steinerberger-28-middle-odd-scalar"
E="../steinerberger-28-middle-even-scalar"
B="../steinerberger-28-middle-odd"
S="../steinerberger-28-dim6"
cat "$P"/BandBase-1.leanpart "$P"/BandBase-2.leanpart "$P"/BandBase-3.leanpart "$P"/BandBase-4.leanpart "$P"/BandBase-5.leanpart > "$D/BandBase.lean"
cat "$P"/GeFiveGeometry.lean "$P"/SetPrerequisites.leanpart "$P"/PositiveHoleEvariance.leanpart > "$D/GeFiveAll.lean"
cat "$Q"/UniqueMomentCore.leanpart "$Q"/UniqueMomentZero-A.leanpart "$Q"/UniqueMomentZero-B.leanpart > "$D/UniqueMomentBase.lean"
cp "$Q"/UniqueSphereIsotropy.lean "$Q"/UniqueVerifiedCoupledGamma.lean "$D/"
for src in GenericSphereHeight.lean AngularActual.lean AngularWronskian.lean AngularSeriesJets.lean AngularActualComparison.lean AngularSeriesBridge.lean AngularExplicitSeries.lean AngularVolumeSeries.lean MiddleShellGeometry.lean; do
  cp "$G/$src" "$D/"
done
cp "$E"/EvenMiddleRaw.lean "$E"/EvenMiddleMath.lean "$D/"
for src in OddMiddleRaw.lean OddMiddleData.lean OddMiddleMath.lean OddMiddleWrappers.lean OddMiddleDerivative.lean; do
  cp "$O/$src" "$D/"
done
cp "$B"/MiddleOddGeometric.lean "$D/"
cp "$S"/Dim6SphereHeight.lean "$S"/Dim6HighCutoff.lean "$D/"
cat "$E"/EvenMiddleData.part1 "$E"/EvenMiddleData.part2 > "$D/EvenMiddleData.lean"
cp "$E"/EvenMiddleWrappers.lean "$D/"
cp EvenMiddleJet.lean MiddleEvenRadial.lean MiddleEvenStation.lean MiddleEvenErrors.lean MiddleEvenHighCutoff.lean MiddleEvenGeometric.lean CLOSURE_SHA256SUMS "$D/"
(cd "$D" && sha256sum -c CLOSURE_SHA256SUMS)
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
while read -r checksum src; do
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/${src%.lean}.olean" "$D/$src"
done < CLOSURE_SHA256SUMS
