"""Check literal Lean cycle certificate lists independently against actual edges."""
from pathlib import Path
from math import gcd
import re
root=Path(__file__).resolve().parents[1]/'lean'
def E(a,b):return frozenset((a,b))
def orbit(n,d):return {E(x,(x+d)%n) for x in range(n)}
def edges(seq):return {E(a,b) for a,b in zip(seq,seq[1:]+seq[:1])}
for f in sorted(root.glob('CompositeUnitCertificates*.lean')):
    n=int(re.search(r'(\d+)$',f.stem).group(1)); text=f.read_text()
    defs={}
    for side,a,n1,n2,vals in re.findall(r'def ([cd])(\d+) \(z : ZMod (\d+)\) : ZMod (\d+) := \(\[([^\]]*)\]',text):
        assert int(n1)==int(n2)==n
        seq=list(map(int,vals.split(',')))
        assert len(seq)==n and set(seq)==set(range(n)),(f,side,a)
        defs[(side,int(a))]=seq
    as_={a for side,a in defs}
    canonical={a for a in range(1,(n+1)//2) if gcd(n,a)!=1}
    assert canonical==as_,(f,canonical-as_,as_-canonical)
    for a in as_:
        C,D=edges(defs['c',a]),edges(defs['d',a])
        assert len(C)==len(D)==n and all(len(e)==2 for e in C|D)
        assert not C&D and C|D==orbit(n,a)|orbit(n,1),(f,a)
    print(f.name,'certificate pairs',len(as_),'actual edges verified',2*n*len(as_))
