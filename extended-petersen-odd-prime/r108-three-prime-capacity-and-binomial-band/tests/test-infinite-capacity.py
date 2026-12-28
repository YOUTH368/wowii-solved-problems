"""Finite regression of the two infinite packing-obstruction formulas.
These are tests of the construction and count, not a theorem of Class 2."""
for t in range(501):
    h=9*t+4; k=2*h; n=4*k+1
    slot=lambda j:h+j+1 if j<h else 2*h-j
    ev=lambda j:2*slot(j) if j<h else (2*h if j==2*h-1 else 2*slot(j)-2)
    G={j for j in range(3*t+1,12*t+5) if j%3==1}
    R={slot(j) for j in G}
    assert all(h//3<=j<h//3+h for j in G)
    assert all((h<i<=2*h and (4*h+1<=3*i or 3*i-3*h in R)) or
               (2<=i<=h and 2*h+2<3*i) for i in R)
    X={ev(j) if j in G else 2*slot(j)-1 for j in range(2*h)}
    assert len(X)==k and all(1<=x<=2*k for x in X)
    assert n%3==0 and len([x for x in X if x%3==0])==9*t+5>k//2
    k=36*t+17;n=4*k+1
    T={i for i in range(12*t+8,k+1) if i%3==0}
    r=(3*k+1)//4; collision=k+2*r+3
    assert all(i!=r and i!=1 and 3*i!=collision and 3*i>=k+5 for i in T)
    X={2*i if i in T else 2*i-1 for i in range(1,k+1)}
    assert len(X)==k and all(1<=x<=2*k for x in X)
    assert n%3==0 and len([x for x in X if x%3==0])==20*t+9>k//2
print("PASS: 501 even and 501 odd construction parameters. All masks admissible; literal cardinalities and prime overload strict. Not Class 2 claims.")
