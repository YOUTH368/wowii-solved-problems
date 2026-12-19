#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < Stein28UnitBallBoundaryDerivative.lean
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < Stein28UnitBallBulkBoundary.lean
