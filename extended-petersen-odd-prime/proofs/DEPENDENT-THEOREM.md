# Enlarging the even-parameter construction by dependent swaps

This extends the simple swap family in EVEN-THEOREM.md, retaining the same signed step pattern. The dependent admissibility rule and actual graph factorization and chromatic-index conclusion are now formally verified; the exact finite count of literal connection sets is also formally verified; the exact finite cardinality, closed formula and large-h numeric comparison are formally verified; the asymptotics and application to isomorphism classes are separate paper-level arguments.

Let k=2h (h>=1), n=8h+1. Use zero-based rank j for first-block pair i=h+j+1, so 0<=j<h. Its default middle residue is 6h-j and its swapped middle is 2h+3j+2. In the second block i=h,...,2, the default middle is 2h+i-1 (rank j=2h-i) and swapped middle is 8h+1+(2h-3i+2). Closing pair has middle 2h. All pair endpoints are 0,...,2h-1. As before, each ordinary pair increases the running sum by 1, and the closing pair returns it to 0.

Define the following three index sets:
* F={j: 0<=j<h, 3j+2>=h}, free first-block swap ranks.
* B={i: 2<=i<=h, 3i>2h+2}, free second-block swap indices.
* D={j: 0<=j<h, 3j+2<h, 9j+9>2h+2}, additional dependent first-block ranks.

For each j in D, put b(j)=3j+3. Then b(j)>=3, b(j)<=h, and 3b(j)>2h+2, so b(j) belongs to B. The map b is injective. Independently enable or disable swaps in F and B. A swap at j in D is permitted only when the second-block index b(j) is also swapped; when b(j) is swapped, choose whether to swap j in D independently. All unlisted pairs are unchanged.

All preceding middle-residue bounds remain valid except that first-block swapped middles may now lie in [2h+2,5h-1]. The only interval potentially overlapping them is the default second-block middle interval [2h+1,3h-1]. A collision of first swapped rank j with default second index i occurs exactly when 2h+3j+2=2h+i-1, i.e. i=3j+3. For j in F this cannot happen because 3j+2>=h, yielding i>=h+1. For j in D, the required partner b(j)=3j+3 has been swapped, and is thus not a default middle. Every middle is otherwise distinct as in the old proof: default first-block labels in [5h+1,6h], swapped second labels in [7h+3,8h], closing singleton at 2h, all pair endpoints <=2h-1. The swapped first middle formula is strictly increasing in j; all other block formulas injective. The new walk remains a simple rainbow cycle of 2k distinct cyclic lengths, with alternate edges selecting S and complement, for every h>=1. For prime n this yields a full 1-factorization by the prior key-matching criterion.

## Counting (exact finite count and closed form formalized; asymptotics paper-level)

Every permitted pattern gives a distinct S, because it selects one length from each fixed pair, the first and second alternatives of which are distinct and all pairs use disjoint unsigned lengths. Write f=|F|, b=|B|, d=|D|. The exact number of permitted patterns is
  N(h)=2^f * 2^(b-d) * 3^d = 2^(f+b) * (3/2)^d.
Indeed, each partner in b(D) has three allowed choice combinations (both off, second on/first off, both on); F and B minus b(D) stay independently binary. For every positive h,
  f = h-ceil((h-2)/3),
  b = h-floor((2h+2)/3),
  d = max(0, floor((h-3)/3)-max(0,floor((2h-7)/9)+1)+1).
The exact bounds are obtained by counting the integer intervals in F, B, and D. In particular d=h/9+O(1). In particular f+b=h+O(1), so
  N(h)=2^{h+O(1)} (3/2)^{h/9+O(1)}.

## Asymptotic comparison to Theorem 7 (paper-level)

Horák–Rosa (2005) Theorem 7 (DOI10.1016/j.disc.2005.03.023) selects exactly one of A_i={2i-1,2k-2i+2} or B_i={2i,2k-2i+1} for i=1,...,h. There are 2^h balanced connection sets. The same article's isomorphism result for squarefree n reduces isomorphisms among EPGs to multiplier-isomorphisms (including layer exchange/complement). At prime n, any isomorphism class has at most 2(n-1) connection sets. Accordingly the union of all old balanced-isomorphism classes contains at most 2^h*2(n-1) connection sets.

For sufficiently large h with prime n=8h+1, N(h) is larger than this old upper bound by an exponentially growing factor. In particular at least (N(h)-2^h*2(n-1))/(2(n-1)) pairwise nonisomorphic Class-1 graphs in the new construction are outside the entire multiplier-balanced family, a number of order
  2^{h+(log_2(3/2))h/9-O(log h)}.
Dirichlet's theorem supplies infinitely many primes congruent to 1 modulo 8. Thus this gives a true asymptotic extension beyond the known Theorem 7 family even up to isomorphism. It does NOT prove that every individual new swap set lies outside old classes, nor that no other literature covers a particular family; further literature review and independent human review remain necessary. The new Lean count is for actual finite connection sets, not isomorphism classes. The uniform cardinal inequality N(h)>2^h*2(8h) for h≥1000 is formalized. The application to the external isomorphism characterization, asymptotic interpretation and Dirichlet’s theorem are not formalized.


## Exact formal endpoints

The admissibility predicate EvenEPG.admissibleDependent in lean/EvenEPGDependentLabels.lean requires that every enabled first-block index i (h<i<=2h) either satisfies 4h+1<=3i or enables its partner 3i-3h. The second-block condition is unchanged: 2<=i<=h and 2h+2<3i. In terms of rank j=i-h-1, the required partner is exactly 3j+3 as above.

The modules EvenEPGDependentLabels, EvenEPGDependentSteps, and EvenEPGDependentActual establish the label separation, signed step equalities including closure, and actual graph factorization. The final endpoints EvenEPG.even_prime_dependent_factors and EvenEPG.even_prime_dependent_chromaticIndex apply for every positive h with prime 8h+1 and every swap function satisfying this dependent admissibility predicate. The exact chromatic index is 4h+1. These endpoints were independently source-replayed with strict flags. No unrelated single-swap exclusion theorem is claimed as formalized.

The two newer modules add EvenEPG.prescribedEvenLengths_inj_dep (injectivity on admissible dependent swap functions), EvenEPG.finiteDependentFamily_card (the exact finite cardinality formula in terms of F, B and D), and EvenEPG.finiteDependentFamily_class1 (each actual counted connection set gives the exact chromatic index). Here F/B/D are finite integer sets explicitly filtered by the inequalities above; the independent choices consist of Boolean functions on F and B minus the partner set, and a Fin 3 function on D. The theorem does not equate distinct connection sets with nonisomorphic graphs.

EvenEPGDependentCountClosed adds the exact simplified formula and uniform strict excess over the numerical upper bound on the old balanced-isomorphism closure. See COUNT-SCOPE.md.
