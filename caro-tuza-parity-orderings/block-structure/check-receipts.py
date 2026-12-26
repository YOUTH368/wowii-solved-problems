#!/usr/bin/env python3
"""Check expected Lean axiom reports. This checks logs, not their provenance."""
import re, sys
from pathlib import Path
if not __debug__: raise SystemExit("Do not run this verifier with Python -O.")
root=Path(__file__).resolve().parent
logs=Path(sys.argv[1]) if len(sys.argv)>1 else root/"receipts"
mods=(root/"modules.txt").read_text().splitlines()
kind=sys.argv[2] if len(sys.argv)>2 else "neutral"
if kind not in ("author","neutral"): raise SystemExit("Expected author or neutral receipt kind")
cold=(len(sys.argv)>3 and sys.argv[3]=="--cold-prefix")
if cold: mods=(root/"verification"/"cold"/"modules.txt").read_text().splitlines()
expected=52 if cold else 63
total=0
allowed={"propext","Classical.choice","choice","Quot.sound"}
for m in mods:
    names=re.findall(r"^#print axioms\s+([\w.\']+)\s*$",(root/"source"/(m+".lean")).read_text(),re.M)
    if (logs/(m+"."+kind+".exit")).read_text().strip()!="0":
        raise SystemExit(f"{m}: nonzero compiler exit")
    s=(logs/(m+"."+kind+".log")).read_text()
    if re.search(r"(^|\n).*\b(?:error|warning):",s,re.I):
        raise SystemExit(f"{m}: compiler diagnostic")
    pat=r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    matches=list(re.finditer(pat,s))
    residual=re.sub(pat,"",s).strip()
    if residual:
        raise SystemExit(f"{m}: unexpected log lines {residual!r}")
    actual=[x.group(1) for x in matches]
    if len(actual)!=len(names) or any(not (a==n or a.endswith("."+n)) for a,n in zip(actual,names)): raise SystemExit(f"{m}: missing or mismatched named reports")
    for match in matches:
        axs=match.group(2)
        if axs is not None and not {x.strip() for x in axs.split(",")} <= allowed:
            raise SystemExit(f"{m}: unexpected axioms: {axs}")
    print(f"{m}: {len(matches)} expected reports")
    total+=len(matches)
if total!=expected: raise SystemExit(f"Expected {expected} named reports, got {total}")
print(f"PASS: {len(mods)} modules, {expected} expected standard-subset or axiom-free reports")
