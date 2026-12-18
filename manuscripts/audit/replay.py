from pathlib import Path
import sys,subprocess,hashlib,time,json,shutil,os
from concurrent.futures import ThreadPoolExecutor
os.chdir(Path(__file__).resolve().parent)
P=Path('.')
log=P/'logs'
log.mkdir(exist_ok=True)
for f in P.glob('*/*.lean'):
 if f.name!='GeFiveGeometry.lean':shutil.copyfile(f,f.name)
d=P/'steinerberger-28-positive-hole'
b=b''.join((d/f'BandBase-{i}.leanpart').read_bytes() for i in range(1,6))
assert hashlib.sha256(b).hexdigest()=='e8a2ba8d268e22a48e4505bb8ea2de0f3eeb08e2ad70bc26ebb72ecf44aa6e9d'
Path('BandBase.lean').write_bytes(b)
Path('Positive.lean').write_bytes(b''.join((d/f).read_bytes() for f in ['GeFiveGeometry.lean','SetPrerequisites.leanpart','PositiveHoleEvariance.leanpart']))
d5=P/'steinerberger-28-dim5-exact'
d7=P/'steinerberger-28-dim7'
d33=P/'steinerberger-28-ge33-canonical'
def joinfiles(n,files):
 b=b''.join(f.read_bytes() for f in files)
 if not Path(n+'.lean').exists() or Path(n+'.lean').read_bytes()!=b:Path(n+'.lean').write_bytes(b)
joinfiles('ExactFive',[P/'Steinerberger28Dim5.lean']+[d5/f'ExactRatio-{i}.leanpart' for i in range(1,7)])
assert hashlib.sha256(Path('ExactFive.lean').read_bytes()).hexdigest()=='879de9d001fdab675e997e003c446c9443feeb7c6f0568056ffbe50fc4a7641c'
joinfiles('GeFiveAll',[P/'Positive.lean'])
joinfiles('UniqueMomentBase',[d33/(n+'.leanpart') for n in ['UniqueMomentCore','UniqueMomentZero-A','UniqueMomentZero-B']])
joinfiles('UniqueDGe33Thick',[d33/f'UniqueDGe33Thick-{i}.leanpart' for i in 'AB'])
for d in [d7,d33]:
 for row in (d/'MODULE_SHA256SUMS').read_text().splitlines():
  h,n=row.split()
  assert hashlib.sha256(Path(n).read_bytes()).hexdigest()==h
def run(n):
 f=Path(n+'.lean')
 h=hashlib.sha256(f.read_bytes()).hexdigest()
 t=time.time()
 args=['lean']+(['-j1','-DElab.async=false'] if n.startswith(('ExactFive','Unique','GeFiveAll','Dim7','BandBase','Positive')) else ['-j2'])+['-DwarningAsError=true','-o',n+'.olean',str(f)]
 with (log/(n+'.log')).open('wb') as out:
  code=subprocess.run(args,stdout=out,stderr=subprocess.STDOUT).returncode
 rec=dict(module=n,sha256=h,command=args,exit=code,seconds=round(time.time()-t,1))
 (log/(n+'.json')).write_text(json.dumps(rec))
 print(n,code,rec['seconds'],flush=True)
 return code
def chain(ns):
 for n in ns.split():
  if run(n):return False
 return True
groups=['BandBase Positive','REGSCaterpillarTwins','RegsHyperSwitch','RegsHyperSwitchFamily']+[f.stem for f in sorted(P.glob('Steiner*.lean'))]
if sys.argv[1:]==['--all']:
 import re,graphlib
 names=sorted(f.stem for f in P.glob('*.lean') if f.stem!='Smoke')
 deps={n:[k for k in re.findall(r'^import (\w+)',Path(n+'.lean').read_text(encoding='utf8'),re.M) if k in names] for n in names}
 groups=[' '.join(graphlib.TopologicalSorter(deps).static_order())]
elif sys.argv[1:]:groups=sys.argv[1:]
with ThreadPoolExecutor(2) as pool: ok=all(list(pool.map(chain,groups)))
sys.exit(int(not ok))
