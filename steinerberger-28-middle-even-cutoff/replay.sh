#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
P=../steinerberger-28-positive-hole
Q=../steinerberger-28-ge33-canonical
cat "$P"/BandBase-1.leanpart "$P"/BandBase-2.leanpart "$P"/BandBase-3.leanpart "$P"/BandBase-4.leanpart "$P"/BandBase-5.leanpart > "$D/BandBase.lean"
cat "$P"/GeFiveGeometry.lean "$P"/SetPrerequisites.leanpart "$P"/PositiveHoleEvariance.leanpart > "$D/GeFiveAll.lean"
cat "$Q"/UniqueMomentCore.leanpart "$Q"/UniqueMomentZero-A.leanpart "$Q"/UniqueMomentZero-B.leanpart > "$D/UniqueMomentBase.lean"
cp "$Q"/UniqueSphereIsotropy.lean "$Q"/UniqueVerifiedCoupledGamma.lean "$D/"
G=../steinerberger-28-shell-geometry
S=../steinerberger-28-dim6
for src in GenericSphereHeight.lean AngularActual.lean AngularWronskian.lean AngularSeriesJets.lean AngularActualComparison.lean AngularSeriesBridge.lean AngularExplicitSeries.lean AngularVolumeSeries.lean MiddleShellGeometry.lean; do
  cp "$G/$src" "$D/"
done
cp "$S"/Dim6SphereHeight.lean "$S"/Dim6HighCutoff.lean "$D/"
cp MiddleEvenHighCutoff.lean CLOSURE_SHA256SUMS "$D/"
(cd "$D" && sha256sum -c CLOSURE_SHA256SUMS)
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
while read -r checksum src; do
  out="$(basename "$src" .lean).olean"
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$out" "$D/$src"
done < CLOSURE_SHA256SUMS
