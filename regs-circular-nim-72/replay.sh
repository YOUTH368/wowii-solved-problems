#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < CircularNim72Shift.lean
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < CircularNim72Scale.lean
