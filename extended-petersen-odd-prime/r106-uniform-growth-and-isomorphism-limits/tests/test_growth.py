from math import log2,gcd

def odd_exp(k):
    assert k>=3 and k%2
    r=3*(k+1)//4 if k%4==3 else (3*k+1)//4
    if k%4==3:
        ar=lambda i:i if i<r else i-1
        U={i for i in range(1,k+1) if i!=r and 3*i>=k+5 and ar(i)-1+2*i!=k+2*r-2}
    else:
        br=lambda i:i-1 if i<r else i-2
        U={i for i in range(2,k+1) if i!=r and 3*i>=k+5 and br(i)-1+2*i!=k+2*r}
    exp=0
    for j in range(k//2):
        P={k-2*j-1,k-2*j}
        exp+=int(P<=U) if (4*k+1)%3==0 and j%3==1 else len(P&U)
    return exp,len(U)

def even_count(h):
    n=8*h+1
    if n%3:
        d=h//3-(2*h+2)//9
        return 2**(h-d)*3**d, (h-d,d,0)
    q=h//3;L=(6*q+4)//9
    c=2*q//3+1-(q+4)//6
    g=q-L-((q+5)//6-(L+5)//6)-((q+4)//6-(L+4)//6)
    u=int(q%6==1 and L<q)
    v=max(0,(q+4)//6-(L+5)//6)
    e=h-c-g-u-2*v
    return 2**e*3**(g+u)*5**v,(e,g+u,v)

for n in [45,125,129,133,137,141,145,149,153,157]:
    k=(n-1)//4
    if k%2:
        e,u=odd_exp(k);print(n,k,2**e,'odd exp',e,'allowed ranks',u)
    else: 
        count,exps=even_count(k//2);print(n,k,count,'even powers (2,3,5)',exps)
print('exact slopes per k', [2/3,5/9,1/2+(log2(3)-1)/18,5/12+(log2(3)-1)/27+(log2(5)-2)/108])
# Sample asymptotic remainders, rigorous bounds are separately proved in paper.
lo=[float('inf')]*4;hi=[-float('inf')]*4
for k in range(2,2001):
    n=4*k+1
    if k%2:
        x=odd_exp(k)[0];i=0 if n%3 else 1;slope=[2/3,5/9][i]
    else:
        count,_=even_count(k//2);x=log2(count);i=2 if n%3 else 3;slope=[0,0,1/2+(log2(3)-1)/18,5/12+(log2(3)-1)/27+(log2(5)-2)/108][i]
    assert x+1e-9>=max(0,7*k//16-4)
    lo[i]=min(lo[i],x-slope*k);hi[i]=max(hi[i],x-slope*k)
print('1999 uniform finite inequalities sampled k=2..2000: PASS')
print('sampled log2 remainder ranges',list(zip(lo,hi)))
