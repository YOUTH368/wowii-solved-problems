#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < CircularNimDoublingAllGE6.lean
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < CircularNimNonDyadic.lean
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < CircularNimQuartupling.lean
