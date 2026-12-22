#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lp="${LEAN_DEP_PATH:-$(lake env printenv LEAN_PATH)}"
lean_bin="${LEAN_BIN:-$(lake env which lean)}"
LEAN_PATH="$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true OddCapLocal.lean

LEAN_PATH="$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true OddCandidate.lean

LEAN_PATH="$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true OddQMargin.lean

LEAN_PATH="$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true OddSplitRankLowSwapJoined.lean
