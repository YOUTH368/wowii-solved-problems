# Consecutive-anchor alternating rainbow keys

Let n=4k+1, k≥2. Choose integers 0≤r<s≤k, with closure directions p=2r+1, t=2s. Assume t−p=k−1 or p+t=3k+2. Delete p,t from the folded directions [1,2k]. The lower endpoints of the remaining adjacent pairs are
    l_j=2j+1 (j<r), 2j+2 (r≤j<s−1), 2j+3 (s−1≤j), j=0,…,k−2.
Thus l_j is strictly increasing with consecutive gaps at least two, and the pairs {l_j,l_j+1}, plus p,t, partition all folded directions. Set the even-indexed key vertices to j, j=0,…,k−1.

For j<k−1, let the odd-indexed middle vertex be n+j−l_j, and use steps −l_j, +(l_j+1) taking j to j+1. Each middle is ≥3k and <n, and they decrease strictly, so they avoid each other and all anchor vertices. For the closing j=k−1 use odd vertex t if t−p=k−1, giving +p,−t to 0; otherwise use n−t, giving +p,+t (sum n) to 0 modulo n. This closing middle lies in [k,3k), so it is distinct. Consequently all 2k vertices distinct, and each of 2k folded directions occurs once. Alternating layers S contains p and all the l_j, and T contains t and all l_j+1.

The construction admits independent local swaps: for any chosen regular j, replace middle n+j−l_j by j+l_j+1, exchanging the two layer assignments. The new middle must be ≥k and unequal to the special closing midpoint. The switched middle values increase strictly with j and satisfy ≤3k−2, disjoint from all unswitched regular middle values ≥3k. Thus there is no inter-switch constraint. The generic criterion verifies arbitrary masks, not merely an adjacent-slot count.

For even k=2h≥4 choose r=0,s=h, so p=1,t=k, closing middle k. Set U = {ceil(k/3),…,k−2}; every subset of U can be switched, since j+l_j+1≥3j+2≥k+2. The resulting literal S's number exactly 2^(k−1−ceil(k/3)): each independent switch changes the membership of its own lower direction l_j and no other position uses it. They all omit direction 3 (the unswitched first pair is {2,3}, and no high switch affects it). All previous even dependent masks contain 3, since the rank-2 switch would violate its admissibility rule. The two families are literally disjoint; they may have isomorphic copies under unit scaling or other graph symmetries, so this is not a nonisomorphic count.

When n=3q=4k+1 with q prime≥7, R110's universal keyed-layer decomposition and graph transfer turn every such actual alternating rainbow key into a Class-1 extended Petersen graph. This removes the need for restrictive old masks in this explicit family, but it does not prove key existence for every S/T partition or the unrestricted graph conjecture.

Regression: 47,250 no-swap keys / 31,500,750 exact key edges through k=500; 16,230 high-swap masks / 16,039,880 exact edges for h≤500 (exhaustive small masks, randomized otherwise). Finite tests are support only. Exact formal endpoint status tracked separately.
