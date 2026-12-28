#!/usr/bin/env python3
"""Recompile exact core sources; optionally check/replay the incremental EPG bridge."""
import argparse, csv, hashlib, os, pathlib, re, shutil, subprocess, tempfile

ROOT=pathlib.Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def table(p):
 with p.open() as f:return list(csv.DictReader(f,delimiter="\t"))
def require(test,msg):
 if not test:raise SystemExit(msg)
def expected_axioms(log,count):
 data=log.decode()
 groups=re.findall(r'depends on axioms: \[([^\]]*)\]',data)
 require(all(set(g.strip().split(', '))<={'propext','Classical.choice','Quot.sound',''} for g in groups),'Nonstandard axiom')
 require(len(groups)+data.count('does not depend on any axioms')==count,'Unexpected printed endpoint count')
def verify_distribution():
 for line in (ROOT/'SHA256SUMS').read_text().splitlines():
  expected,name=line.split(None,1)
  require(sha(ROOT/name.strip())==expected,'Distributed file hash mismatch: '+name)
def external_paths(packages):
 require(packages is not None,'Set MATHLIB_PACKAGES to the pinned Mathlib .lake/packages directory')
 p=pathlib.Path(packages).resolve()
 result=[]
 for line in (ROOT/'external-pins.txt').read_text().splitlines():
  name,rev=line.split()
  actual=subprocess.check_output(['git','-C',str(p/name),'rev-parse','HEAD'],text=True).strip()
  require(actual==rev,'Wrong package revision: '+name)
  build=p/name/'.lake/build/lib/lean'
  if build.is_dir():result.append(str(build))
 require((p/'mathlib/.lake/build/lib/lean/Mathlib').is_dir(),'Mathlib must be built first')
 return result

def resolve_historical(paths):
 rows=table(ROOT/'verification/HISTORICAL-OBJECTS.tsv')
 require(len(rows)==312,'Historical registry count mismatch')
 require(paths,'Optional bridge needs R121 historical objects: set HISTORICAL_LEAN_PATH')
 paths=[str(pathlib.Path(p).resolve()) for p in paths.split(os.pathsep) if p]
 for row in rows:
  rel=pathlib.Path(*row['module'].split('.')).with_suffix('.olean')
  found=next((pathlib.Path(p)/rel for p in paths if (pathlib.Path(p)/rel).is_file()),None)
  require(found is not None,'Missing historical object '+row['module'])
  require(sha(found)==row['object_sha256'],'Historical object mismatch '+row['module'])
 print('Verified 312 unique historic objects, not rebuilt',flush=True)
 return paths

def replay(out,rows,ext,hist,lean,check_only=False):
 for row in rows:
  src=out/row['source']
  src.parent.mkdir(parents=True,exist_ok=True)
  shutil.copyfile(ROOT/'lean'/row['source'],src)
  require(sha(src)==row['source_sha256'],'Source mismatch '+row['module'])
 core_dirs=sorted({str((out/r['source']).parent) for r in rows if r['scope']!='new-epg'})
 bridge_dirs=sorted({str((out/r['source']).parent) for r in rows if r['scope']=='new-epg'})
 paths=bridge_dirs+core_dirs+hist+ext
 env=dict(os.environ)
 env.pop('LEAN_SRC_PATH',None)
 env['LEAN_PATH']=os.pathsep.join(paths)
 for row in rows:
  if check_only:continue
  cwd=out/row['cwd']
  arg=row['source_argument']
  obj=pathlib.Path(arg).with_suffix('.olean')
  cmd=[lean,'-j1','-DElab.async=false','-DwarningAsError=true','-o',str(obj),arg]
  proc=subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
  log=out/'logs'/f"{row['module']}.log";log.parent.mkdir(exist_ok=True);log.write_bytes(proc.stdout)
  if proc.returncode:
   print(proc.stdout.decode(errors='replace'))
   raise SystemExit(f"Lean failed: {row['module']}")
  expected_axioms(proc.stdout,int(row['checkpoints']))
  require(sha(out/row['object'])==row['object_sha256'],'Object mismatch '+row['module'])
  require(sha(log)==row['log_sha256'],'Log hash mismatch '+row['module'])
  for kind in ('author','neutral'):
   require(log.read_bytes()==(ROOT/'verification'/kind/log.name).read_bytes(),kind+' log mismatch '+row['module'])
  print('PASS',row['module'],row['checkpoints'],flush=True)
 for row in rows:
  require(sha(out/row['source'])==row['source_sha256'],'Source changed during replay')
  if not check_only:require(sha(out/row['object'])==row['object_sha256'],'Object changed during replay')
 print('PASS',len(rows),'modules /',sum(int(r['checkpoints']) for r in rows),'checks' if not check_only else 'listed (distribution/pins only)',flush=True)

def main():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--epg',action='store_true',help='also independently compile four EPG bridge modules using hash-verified historical objects')
 p.add_argument('--out',type=pathlib.Path,help='new empty output directory; defaults to temporary directory')
 p.add_argument('--check-only',action='store_true',help='verify distribution and package pins only; no Lean compilation')
 a=p.parse_args()
 verify_distribution()
 rows=table(ROOT/'verification/EXACT-BUILD-HASHES.tsv')
 require(len(rows)==47,'Incorrect module table')
 selected=[r for r in rows if a.epg or r['scope']!='new-epg']
 lean=os.environ.get('LEAN_BIN','lean')
 version=subprocess.check_output([lean,'--version'],text=True)
 require('version 4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version,'Incorrect Lean toolchain')
 ext=external_paths(os.environ.get('MATHLIB_PACKAGES'))
 hist=resolve_historical(os.environ.get('HISTORICAL_LEAN_PATH','')) if a.epg else []
 if a.out:
  out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
  require(not any(out.iterdir()),'Output directory must be empty')
  replay(out,selected,ext,hist,lean,a.check_only)
 else:
  with tempfile.TemporaryDirectory(prefix='r125-replay-') as t:
   replay(pathlib.Path(t),selected,ext,hist,lean,a.check_only)
if __name__=='__main__':main()
