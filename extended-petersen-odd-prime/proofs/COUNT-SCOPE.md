# Exact dependent-swap count and comparison with the old theorem

For h>=1, the first independent ranks F form integer interval [floor(h/3),h-1]; the second independent indices B form [(2h+2)//3+1,h]; and dependent ranks D form [(2h+2)//9,h//3-1], where // denotes floor. Empty intervals have cardinal zero. Thus
f=h-floor(h/3),
b=h-floor((2h+2)/3),
d=floor(h/3)-floor((2h+2)/9).
The latter difference is nonnegative for h>=1. In particular f+b=h since floor(h/3)+floor((2h+2)/3)=h. The partner map j↦3j+3 injects D into B. Assign arbitrary Boolean choices to F and B minus partners, and a ternary state to each D partner pair. The exact number of permitted choices and hence of resulting literal connection sets (injectivity via odd-length membership) is N(h)=2^(h-d)*3^d. Every counted graph for prime n=8h+1 is Class 1, with actual edge chromatic index 4h+1.

The original Horak–Rosa 2005 Theorem 7 balanced family has 2^h literal connection sets. Their squarefree-order multiplier-isomorphism characterization bounds each class by at most 2(n-1) labels including layer exchange. Thus the union of all old balanced isomorphism classes has at most 2^h*2*(8h) literal connection sets. For h>=1000, write t=floor(h/100)>=10. One has d>=10t, 3^(10t)>=2^(15t), and 2^(5t)>=2^(t+20)>=2^20*(t+1)>16h, hence 3^d>2^d*16h and therefore N(h)>2^h*2*(8h). It follows there are at least ceil((N(h)-2^h*2*(8h))/(2*(8h))) pairwise nonisomorphic graphs outside the old balanced classes, assuming the cited original isomorphism theorem. This is only a lower bound on that number and does not assert that every individual graph is new.

Lean formalization of the literal finite choice family, its injectivity, exact cardinal and Class-1 result has independent dual strict replay. The closed formula and large-h inequality are in a separate, independently strictly replayed source module, EvenEPGDependentCountClosed. The old multiplier-isomorphism theorem, its application to the lower bound on isomorphism classes, and Dirichlet's theorem are cited mathematical antecedents, not new Lean results. Broader historical novelty is not asserted and the complete Class-1 conjecture remains open.
