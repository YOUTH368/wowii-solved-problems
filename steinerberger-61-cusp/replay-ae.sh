#!/bin/sh
set -eu
sha256sum -c AE_SHA256SUMS
lake env lean -j1 -DElab.async=false -DwarningAsError=true --stdin < AlmostEverywhere.lean
