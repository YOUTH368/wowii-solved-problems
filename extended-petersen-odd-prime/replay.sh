#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
cd "$ROOT"
: "${MATHLIB_PACKAGES:?Set MATHLIB_PACKAGES to the directory containing the pinned mathlib and sibling Lake packages}"
MATHLIB_PACKAGES=$(cd "$MATHLIB_PACKAGES" && pwd)
LEAN_BIN="${LEAN_BIN:-lean}"
version=$("$LEAN_BIN" --version)
case "$version" in
  *"version 4.33.1"*"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"*) ;;
  *) echo "Unexpected Lean version: $version" >&2; exit 2;;
esac
# Validate the exact source revisions. Only use prebuilt external dependency
# libraries supplied by the reader; no existing project objects are imported.
external=""
while read -r name rev; do
  actual=$(git -C "$MATHLIB_PACKAGES/$name" rev-parse HEAD)
  [[ "$actual" = "$rev" ]] || { echo "$name revision mismatch" >&2; exit 2; }
  d="$MATHLIB_PACKAGES/$name/.lake/build/lib/lean"
  if [[ -d "$d" ]]; then external="${external:+$external:}$d"; fi
done < external-pins.txt
[[ -f "$MATHLIB_PACKAGES/mathlib/.lake/build/lib/lean/Mathlib.olean" ]] || {
  echo "Mathlib prebuilt library absent. Prepare dependencies first." >&2; exit 2;
}
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c VERIFICATION-SHA256SUMS
# Every invocation uses a unique clean output directory; no old project
# .olean, author .olean or neutral .olean is shipped or imported.
BUILD_DIR=$(mktemp -d "${TMPDIR:-/tmp}/epg-lean-replay.XXXXXX")
mkdir "$BUILD_DIR/objects" "$BUILD_DIR/logs"
export LEAN_PATH="$BUILD_DIR/objects:$external"
echo "Fresh replay output: $BUILD_DIR"
seen="$BUILD_DIR/seen"
touch "$seen"
count=0
while read -r m; do
  [[ -n "$m" ]] || continue
  # Check the local project import order before invoking Lean.
  while read -r dep; do
    case "$dep" in Mathlib*|Lean*|Init*) continue;; esac
    grep -Fxq "$dep" "$seen" || { echo "$m: unsatisfied project import $dep" >&2; exit 3; }
    [[ -f "$BUILD_DIR/objects/$dep.olean" ]]
  done < <(sed -n 's/^import //p' "lean/$m.lean")
  echo "Compiling $m"
  (cd lean; "$LEAN_BIN" -j1 -DElab.async=false -DwarningAsError=true -o "$BUILD_DIR/objects/$m.olean" "$m.lean") > "$BUILD_DIR/logs/$m.log" 2>&1 || {
    cat "$BUILD_DIR/logs/$m.log" >&2; exit 4;
  }
  cmp "$BUILD_DIR/logs/$m.log" "verification/neutral/$m.log"
  cmp "$BUILD_DIR/logs/$m.log" "verification/author/$m.log"
  python3 - "$BUILD_DIR/logs/$m.log" <<'PY'
import re,sys
lines=open(sys.argv[1]).read().splitlines()
if sys.argv[1].endswith("/CompositeHamiltonRotate.log"):
    lines=[line for line in lines if line not in {"Try this:", "  [apply] abel_nf"}]
for line in lines:
    if re.fullmatch(r"'[^']+' does not depend on any axioms", line):
        continue
    m = re.fullmatch(r"'[^']+' depends on axioms: \[(.*?)\]", line)
    assert m, line
    axioms=set(m.group(1).split(', ')) if m.group(1) else set()
    assert axioms <= {'propext','Classical.choice','Quot.sound'}, line
PY
  count=$((count+$(grep -c "^'.*' \(depends on axioms:\|does not depend on any axioms\)" "$BUILD_DIR/logs/$m.log")))
  cat "$BUILD_DIR/logs/$m.log"
  echo "$m" >> "$seen"
  sha256sum "$BUILD_DIR/objects/$m.olean"
done < MODULES.txt
expected=$(awk '/^Checkpoints:/ {print $2}' verification/checkpoint-count.txt)
[[ "$count" = "$expected" ]] || { echo "Checkpoint count mismatch" >&2; exit 5; }
echo "PASS $(wc -l < "$seen") modules; $count standard-axiom (or axiom-free) checks"
