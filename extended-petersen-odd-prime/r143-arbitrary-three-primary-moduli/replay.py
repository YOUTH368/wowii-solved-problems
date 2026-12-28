#!/usr/bin/env python3
"""Rebuild all 18 current R143 modules against exact pinned historical objects."""
import argparse, csv, hashlib, os, pathlib, re, shutil, subprocess, tempfile
ROOT = pathlib.Path(__file__).resolve().parent
DIRS = ['r143-arithmetic','r143-assembly','r143-packet']

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def table(p):
    with p.open() as f: return list(csv.DictReader(f, delimiter='\t'))
def require(test, msg):
    if not test: raise SystemExit(msg)
def standard_checks(log, count):
    data = log.decode()
    groups = re.findall(r'depends on axioms: \[([^\]]*)\]', data)
    require(all(set(g.strip().split(', ')) <= {'propext','Classical.choice','Quot.sound',''} for g in groups), 'Nonstandard axiom')
    require(len(groups) + data.count('does not depend on any axioms') == count, 'Unexpected printed endpoint count')
def distribution():
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        expected,name = line.split(None,1)
        require(sha(ROOT/name.strip()) == expected, 'Distributed file hash mismatch: '+name)
    rows = table(ROOT/'verification/EXACT-BUILD-HASHES.tsv')
    require(len(rows) == len({r['module'] for r in rows}) == 18, 'Incorrect module table')
    require(sum(int(r['checkpoints']) for r in rows) == 69, 'Incorrect check count')
    require([r['source'] for r in rows] == (ROOT/'MODULES.txt').read_text().splitlines(), 'Incorrect module order')
    for r in rows:
        m = r['module']
        src = ROOT/'lean'/r['source']
        require(sha(src) == r['source_sha256'], 'Source mismatch '+m)
        require(not re.search(r'(?m)^\s*(?:axiom|unsafe\s+(?:theorem|def))\b|\b(?:sorry|admit|native_decide)\b', re.sub(r'/-[\s\S]*?-/', '', src.read_text())), 'Unexpected proof construct '+m)
        for k in ('author','neutral'):
            p = ROOT/'verification'/k/(m+'.log')
            require(sha(p) == r['log_sha256'], k+' log mismatch '+m)
            standard_checks(p.read_bytes(), int(r['checkpoints']))
    return rows
def external_paths(packages):
    require(packages, 'Set MATHLIB_PACKAGES to the pinned .lake/packages directory')
    p = pathlib.Path(packages).resolve()
    result = []
    for line in (ROOT/'external-pins.txt').read_text().splitlines():
        name,rev = line.split()
        actual = subprocess.check_output(['git','-C',str(p/name),'rev-parse','HEAD'],text=True).strip()
        require(actual == rev, 'Wrong package revision: '+name)
        build = p/name/'.lake/build/lib/lean'
        if build.is_dir(): result.append(str(build))
    require((p/'mathlib/.lake/build/lib/lean/Mathlib').is_dir(), 'Mathlib must be built first')
    return result
def verified_paths(raw, rows, count, label):
    require(len(rows) == len({r['module'] for r in rows}) == count, label+' registry count mismatch')
    require(raw, 'Set the required '+label+' object path')
    paths = [str(pathlib.Path(p).resolve()) for p in raw.split(os.pathsep) if p]
    for r in rows:
        rel = pathlib.Path(*r['module'].split('.')).with_suffix('.olean')
        found = next((pathlib.Path(p)/rel for p in paths if (pathlib.Path(p)/rel).is_file()), None)
        require(found is not None, 'Missing '+label+' object '+r['module'])
        require(sha(found) == r['object_sha256'], label+' object mismatch '+r['module'])
    print(f'Verified {count} {label} objects (not rebuilt)', flush=True)
    return paths
def historical_paths(r136_raw, historical_raw):
    r136 = table(ROOT/'verification/R136-OBJECTS.tsv')
    historical = table(ROOT/'verification/HISTORICAL-OBJECTS.tsv')
    require(not ({r['module'] for r in r136} & {r['module'] for r in historical}), 'Overlapping prior registries')
    # R136 must resolve first, then the older dependencies, as in the neutral replay.
    paths = verified_paths(r136_raw, r136, 93, 'R136') + verified_paths(historical_raw, historical, 314, 'historical')
    for r in r136 + historical:
        rel = pathlib.Path(*r['module'].split('.')).with_suffix('.olean')
        found = next((pathlib.Path(d)/rel for d in paths if (pathlib.Path(d)/rel).is_file()), None)
        require(found is not None and sha(found) == r['object_sha256'], 'Shadowed dependency '+r['module'])
    return paths
def replay(out, rows, ext, hist, lean):
    for r in rows:
        src = out/r['source']
        src.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT/'lean'/r['source'], src)
        require(sha(src) == r['source_sha256'], 'Source mismatch '+r['module'])
    env = dict(os.environ)
    env.pop('LEAN_SRC_PATH', None)
    env['LEAN_PATH'] = os.pathsep.join([str(out/d) for d in DIRS]+hist+ext)
    for i,r in enumerate(rows,1):
        m = r['module']
        arg = r['source_argument']
        obj = pathlib.Path(arg).with_suffix('.olean')
        cmd = [lean,'-j1','-DElab.async=false','-DwarningAsError=true','-o',str(obj),arg]
        proc = subprocess.run(cmd, cwd=out/r['cwd'],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log = out/'logs'/(m+'.log')
        log.parent.mkdir(exist_ok=True)
        log.write_bytes(proc.stdout)
        if proc.returncode:
            print(proc.stdout.decode(errors='replace'))
            raise SystemExit('Lean failed: '+m)
        standard_checks(proc.stdout, int(r['checkpoints']))
        require(sha(out/r['object']) == r['object_sha256'], 'Object mismatch '+m)
        require(sha(log) == r['log_sha256'], 'Log hash mismatch '+m)
        for k in ('author','neutral'):
            require(log.read_bytes() == (ROOT/'verification'/k/log.name).read_bytes(), k+' log mismatch '+m)
        print(f'PASS {i}/{len(rows)} {m} {r["checkpoints"]}',flush=True)
    for r in rows:
        require(sha(out/r['source']) == r['source_sha256'], 'Source changed during replay')
        require(sha(out/r['object']) == r['object_sha256'], 'Object changed during replay')
    print('PASS 18 freshly compiled modules / 69 printed axiom checks',flush=True)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=pathlib.Path, help='new empty output directory; default is temporary')
    p.add_argument('--check-only', action='store_true', help='distribution, logs, external pins and historical object hashes; no compilation')
    a = p.parse_args()
    rows = distribution()
    lean = os.environ.get('LEAN_BIN','lean')
    v = subprocess.check_output([lean,'--version'], text=True)
    require('version 4.33.1' in v and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in v, 'Incorrect Lean toolchain')
    ext = external_paths(os.environ.get('MATHLIB_PACKAGES'))
    hist = historical_paths(os.environ.get('R136_LEAN_PATH',''), os.environ.get('HISTORICAL_LEAN_PATH',''))
    if a.check_only:
        print('PASS distribution and pins: 18 listed modules / 69 recorded checks; no compilation')
        return
    if a.out:
        out = a.out.resolve()
        out.mkdir(parents=True, exist_ok=True)
        require(not any(out.iterdir()), 'Output directory must be empty')
        replay(out,rows,ext,hist,lean)
    else:
        with tempfile.TemporaryDirectory(prefix='r143-replay-') as t: replay(pathlib.Path(t),rows,ext,hist,lean)
if __name__ == '__main__': main()
