#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?Provide Lean 4.33.1 executable}"
: "${MATHLIB_PATH:?Provide pinned Mathlib and dependency olean directories}"
"$LEAN_BIN" --version | grep -F 'version 4.33.1'
sha256sum -c SOURCE-SHA256SUMS
mkdir -p replay-logs
export LEAN_PATH="$PWD/source:$MATHLIB_PATH"
while IFS= read -r m; do
  test ! -e "source/$m.olean"
  rc=0
  "$LEAN_BIN" -j1 -DElab.async=false -DwarningAsError=true --root="$PWD/source" -o "$PWD/source/$m.olean" "$PWD/source/$m.lean" > "replay-logs/$m.neutral.log" 2>&1 || rc=$?
  printf '%s\n' "$rc" > "replay-logs/$m.neutral.exit"
  cat "replay-logs/$m.neutral.log"
  test "$rc" = 0
done < modules.txt
python3 check-receipts.py replay-logs
