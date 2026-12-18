#!/bin/sh
set -eu
sha256sum -c SHA256SUMS
cat BandBase-1.leanpart BandBase-2.leanpart BandBase-3.leanpart BandBase-4.leanpart BandBase-5.leanpart > BandBase.lean
printf '%s  %s\n' e8a2ba8d268e22a48e4505bb8ea2de0f3eeb08e2ad70bc26ebb72ecf44aa6e9d BandBase.lean | sha256sum -c -
lake env lean -j1 -DElab.async=false -DwarningAsError=true --root="$PWD" -o BandBase.olean BandBase.lean
cat GeFiveGeometry.lean SetPrerequisites.leanpart PositiveHoleEvariance.leanpart |
  lake env sh -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; lean -j1 -DElab.async=false -DwarningAsError=true --stdin'
