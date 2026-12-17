#!/bin/sh
set -eu
sha256sum -c GLOBAL_SHA256SUMS
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < GlobalCentered.lean
