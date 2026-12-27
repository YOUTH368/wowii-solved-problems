from pathlib import Path
exec(Path('r92-parity-neutral/hard_search.py').read_text().split('cnt=0;maxstates')[0])
def greedy(ds,mode):
    S=(1<<len(ds))-1;seq=[]
    while S:
        cand=[]
        for i in range(len(ds)):
            if S>>i&1:
                d=(ds[i]&S).bit_count()
                if not d or d%2:cand.append((d,i))
        if not cand:return False,seq,S
        if mode==0:d,i=min(cand)
        elif mode==1:d,i=max(cand)
        elif mode==2:d,i=min(cand,key=lambda x:x[1])
        else:d,i=rng.choice(cand)
        seq.append(i);S^=1<<i
    return True,seq,0
bad=[0]*4
c=0
for p in range(2,9):
 for s in range(2,5):
  for t in range(2,5):
   for i in range(2000):
    o=build(p,s,t)
    if not o:continue
    ds,M,P,N=o;c+=1
    for mode in range(4):
      ok,seq,stuck=greedy(ds,mode)
      if not ok:
       if bad[mode]==0:
         print("GREEDY FAILURE",mode,p,s,t,ds,M,P,N,seq,stuck,flush=True)
       bad[mode]+=1
print(c,bad)
