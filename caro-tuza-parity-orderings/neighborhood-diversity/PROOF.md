# Type-A/Type-B ordering parameterized by neighborhood diversity

**Scope:** a parameterized tractability and exact optimization result, not an answer to the unrestricted complexity questions of Workshop 2024 §7. The mathematical finite-support ILP equivalence has been checked in the accompanying eleven-module Lean closure. Runtime analysis below uses external theorems and is not a verified algorithm implementation.

## 1. Definitions and reverse deletion

For a finite simple graph G with vertex order v_1,...,v_n, let d^-(v_i) and d^+(v_i) count neighbors before and after v_i. Type A requires d^- to be zero or odd, and Type B allows additionally d^+=0. The latter is equivalent to the workshop's condition including the even-positive sink alternative because odd and zero values were already allowed.

Reverse the order. At any step let R be the surviving vertex set, including the vertex v about to be deleted. Then its number of earlier neighbors in the forward order is exactly d_{G[R]}(v). Its number of later neighbors is d_G(v)-d_{G[R]}(v). Thus a Type-A/B ordering exists iff there is a full reverse deletion sequence satisfying respectively:

(A) d_{G[R]}(v)=0 or d_{G[R]}(v) odd;

(B) (A), or d_{G[R]}(v)=d_G(v).

Reversing any such sequence produces the required ordering, with no extra hypotheses.

Let the graph have a neighborhood-diversity partition V_1,...,V_k into nonempty classes, each a clique (epsilon_i=1) or an independent set (epsilon_i=0), and between each pair either all edges or none. Singleton classes may use either convention. Write n_i=|V_i|, a_ij in {0,1} for the quotient adjacency between different classes, and r_i=|R intersect V_i|. For any surviving vertex of type i:

d_i(r)=epsilon_i(r_i-1)+sum_{j!=i} a_ij r_j.

All vertices in a surviving class have identical legality; original degree is d_i(n). In particular, a direct DP on r gives XP algorithm in k, with product_i (n_i+1) states, at most k options per state and O(k) work to compute each degree. This is not used to justify the FPT bound.

## 2. Finite automaton

The compressed alphabet is the k types. For each type retain one of at most five states:

U: untouched, r_i=n_i; its parity and whether n_i=1 are known.
M_0: touched with r_i>=2 and r_i even.
M_1: touched with r_i>=2 and r_i odd.
L: touched with r_i=1.
Z: exhausted, r_i=0.

The start tuple is U^k and the final tuple Z^k. The case n=0 is handled immediately as yes.

Define p_i=parity of remaining count from the symbol (U uses n_i mod 2), p_i=0 on M_0/Z, p_i=1 on M_1/L. A type is nonempty iff its symbol is not Z; its count is one iff L or U with n_i=1.

For a nonempty class i, residual-degree parity is
    q_i = epsilon_i(p_i-1) + sum_j a_ij p_j (mod 2).
The degree is zero iff every adjacent type is Z and either epsilon_i=0 or r_i=1, determined by the symbols.
It equals original degree iff no neighbor has been removed: every adjacent type is U, and either epsilon_i=0 or its own type is U. This is equivalent because all types are nonempty initially; every removal from an adjacent type removes one neighbor, and if a clique type loses a vertex, each survivor loses one neighbor within the class. In a singleton clique the only positive state is U, so the convention is harmless.

A transition labelled i can be taken only when the corresponding symbolic A or B criterion holds. Other coordinates are unchanged. The allowed one-coordinate transitions are:

- U -> Z if n_i=1;
- U -> L if n_i=2;
- U -> M_{(n_i-1) mod 2} if n_i>=3;
- M_0 -> M_1 or L;
- M_1 -> M_0;
- L -> Z;
- Z has no i-transition.

These are all possibilities for a decrement by exactly one. At M_0 the choice whether to cross the boundary is guessed. The graph is finite: at most 5^k states and 2k*5^k directed labelled transitions.

**Lemma.** There is a valid deletion sequence iff this automaton has a walk from U^k to Z^k with exactly n_i transitions of label i, for every i.

Proof, forward: record all r_i along a deletion sequence and map their actual statuses to the symbols. The degree conditions were exactly preserved, and each decrement follows the transition rules, yielding the walk and prescribed counts.

Proof, backward: fix an accepted walk with prescribed label counts. At each state define r_i as n_i minus the number of previous label-i transitions. This is a nonnegative integer because the whole walk has exactly n_i such transitions. The start has r_i=n_i, final 0. In U, the count is n_i because the only i-transition leaving U never returns to U. In Z no future i-transition is possible, hence r_i=0. In L there is exactly one future i-transition before acceptance (L->Z); hence r_i=1. In M_0/M_1, the coordinate has already left U and must eventually pass L then Z; at least two future i-transitions are necessary, hence r_i>=2. Every i-transition changes parity by one, including from U, and the other transitions preserve it; by induction parity is exactly p_i. Therefore all five statuses are truthful at every step. In particular a label i never deletes an exhausted class and the original and residual degree tests coincide with those on actual survivors. Starting with the concrete vertices, choose any surviving vertex of the indicated class at each step. This is a legal deletion sequence by the quotient property, and it deletes every vertex. QED.

There is no false parity-only reduction: keeping both threshold status and exact letter totals is essential.

## 3. Fixed-parameter decision and construction

For any finite directed labelled automaton with start s != finish t, let F be the transition support (set of edges used at least once). Enumerate all supports F, at most 2^{2k*5^k}. Keep only supports whose underlying undirected edge graph is connected and contains s,t (isolated vertices outside the support are irrelevant).

For each retained support introduce one integer x_e>=1 per e in F, representing its number of traversals. For each state v impose
    sum_{e out of v} x_e - sum_{e into v} x_e
      = 1 if v=s, -1 if v=t, 0 otherwise.
For each label i impose
    sum_{e labelled i} x_e = n_i.
All transitions not in F have multiplicity 0. Every actual walk satisfies these conditions. Conversely, an integral solution defines a directed multigraph with x_e parallel copies of each transition e. Add one extra arc t->s. The resulting weakly connected directed multigraph is balanced at each vertex, so it has a directed Euler circuit (Hierholzer's theorem). Rotate the circuit to start immediately after the extra arc and omit that arc; the result is an Euler trail from s to t through the original multigraph, giving an accepted walk with the prescribed label counts. No connectivity condition based solely on flow is omitted.

For each F, the integer program contains at most 2k*5^k variables, bounded by a function of k, and all coefficients except n_i are in {-1,0,1}; the binary encoding length is f(k) poly(log n). By fixed-dimensional integer programming (Lenstra 1983), feasibility and an integral solution can be found in f(k) times a polynomial in this encoding length. All support enumeration, state generation and connectivity checks cost only f(k). Constructing the neighborhood partition and quotient from an explicitly given graph is polynomial (Lampis). Thus both decision and search run in f(k)n^{O(1)} time: FPT in neighborhood diversity. This already proves fixed-parameter tractability. Section 6 gives a sharper bound by using an external Parikh-image membership algorithm.

An actual integral solution has total sum x_e=sum n_i=n. Euler trail construction needs O(n+|F|) after expanding transitions, and choosing arbitrary remaining concrete vertices of each class needs O(n) using lists. Reverse sequence to obtain the original forward ordering.

The result also applies to a vertex-cover parameter p because nd(G)<=p+2^p. The dependence on p obtained this way is not claimed optimal. It does not imply polynomial time on threshold graphs or all cographs (their neighborhood diversity need not be bounded), nor solve general §7.

## 4. Literature and significance

- Exact problem source: Zs. Tuza, §7, Open problems of the 32nd Workshop on Cycles and Colourings (arXiv:2411.10046), https://arxiv.org/abs/2411.10046 .
- Equivalent OMO/OEO definitions and questions: Y. Caro, Zs. Tuza, Mathematics 12(23), 3665 (2024), https://doi.org/10.3390/math12233665 .
- Neighborhood diversity: M. Lampis, Algorithmic Meta-theorems for Restrictions of Treewidth, https://www.lamsade.dauphine.fr/~mlampis/papers/metatheorems_journal.pdf .
- Fixed-dimension ILP: H. W. Lenstra Jr., Integer Programming with a Fixed Number of Variables, Mathematics of Operations Research 8(4), 538–548 (1983), https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1983i/art.pdf .
- Related general DCAO parameterized work: Finding Degree-Constrained Acyclic Orientations, IPEC 2023, https://doi.org/10.4230/LIPIcs.IPEC.2023.19 . General arbitrary degree lists behave differently; our parity/zero/untouched language is the special structural feature.
- Dual-critical (single source), Király/Kisfaludi-Bak, https://arxiv.org/abs/1410.1653 ; T-odd orientations allow even positive indegrees and aren't Type A unless the even vertices are sources.
- Parikh-image membership is a standard finite-automata problem; our Euler/ILP proof is self-contained using that standard technique, not a new generic Parikh theorem.

Targeted searches for OMO/OEO and neighborhood diversity or DCAO and neighborhood diversity found no exact matching result as of this review (December 26, 2026). This is not a guarantee of priority. The substantial candidate contribution is the five-state reduction preserving both parity and the two boundary conditions; the ILP and Euler machinery are standard. This is a parameterized partial answer to both original algorithmic problems, not a general resolution.

## 5. Optimization extension: minimum violated vertices

For either ordering type, define the defect of an arbitrary vertex ordering as the number of vertices violating its local condition. This extension strengthens pure recognition even when no valid ordering exists. Retain *all* one-coordinate transitions of the automaton (not just those passing the symbolic eligibility test) and assign cost c_e=0 if the symbolic condition at the pre-transition state holds and c_e=1 otherwise. The exact-letter and boundary-state lemma did not rely on legality for truthful status; it therefore applies unchanged to every such walk. Concrete reverse deletion sequences now correspond to accepted walks with the same defect, since status legality equals actual vertex legality at each step. The reverse correspondence is similarly exact. In the support ILP, impose the additional inequality sum_e c_e x_e<=b for a trial defect budget b. This is still a fixed-dimensional ILP with coefficients 0/1 and a polynomial encoding. By binary search on b=0,...,n (or direct integer optimization), obtain an optimal value and an attaining walk. Thus one can find an order with the fewest violated vertices in FPT time parameterized by neighborhood diversity, with the same fixed-parameter dependence. Zero optimum recovers recognition. This is not the same as minimizing edges or vertices deleted from the graph to obtain a legal order.

Independent review found no defect in the five-state proof. The reviewer also independently compared 800 optimum computations across 400 arbitrary quotient types against direct forward exhaustive DP, with agreement. This is computational corroboration only, not formal proof of ILP complexity. The standard Parikh-flow support technique should be credited to related regular-language work (e.g. https://epub.uni-regensburg.de/74605/1/3649855.pdf); the ordering-specific finite automaton and objective reduction are the new candidate contribution.

## 6. Improved bound using Parikh membership

Let the weighted automaton of Section 5 have at most 5^k states and at most 2k 5^k transitions. Add a new alphabet symbol #, distinct from each class label. Replace each cost-one transition of label i from state s to t by two transitions from s to a new private intermediate state (label i) and from that intermediate state to t (label #). Use a different intermediate state for each cost-one transition, with no other outgoing transition. Cost-zero transitions stay unchanged. The new alphabet has k+1 letters and the number of states M is at most (1+2k)5^k. Walks from the original start to the original accepting state correspond precisely to the original weighted walks, with the number of # letters equal to the cost. Counts of the original labels are unchanged.

Hence the exact-defect question for target c is NFA Parikh membership with target vector (n_1,...,n_k,c). By Anthony Widjaja To, *Parikh Images of Regular Languages: Complexity and Applications*, Theorem 6.3, [arXiv:1002.1464](https://arxiv.org/abs/1002.1464) ([author PDF](https://anthonywlin.github.io/papers/parikh.pdf)), the membership runtime for M states, a letters, and binary counts bounded by b is 2^{O(a^2 log(aM)+log log(b+2))}, with harmless constant conventions at small b. Here a=k+1, log(aM)=O(k+log(k+1)), and b<=N. Thus the exact-defect question takes 2^{O(k^3)} poly(log(N+2)) time on the quotient input.

To test whether defect is at most c, one can add a # self-loop at the original all-exhausted accepting state, which has no original outgoing transition. It pads the number of marker letters to c without changing any class count. The resulting membership question is monotone in c; binary search from zero to N determines the optimum with O(log(N+2)) queries. The optimum can be computed in 2^{O(k^3)} poly(log(N+2)) time on a binary-size quotient input (parameter-dependent construction included). For an explicit input graph, compute the quotient in polynomial time.

To construct an actual optimal ordering, use the original unpadded marker automaton and the exact optimum vector. At each step, try arcs from the current state whose labels have remaining positive counts, decrement the corresponding target coordinate, and test existence of a continuation from the new state to the original accepting state. Whenever a continuation exists, keep that arc and the new vector. The invariant is that a continuation remains possible. The construction uses at most N+c<=2N steps, polynomially many membership calls times a function of k, and reconstructs the original weighted walk by deleting the private intermediate transitions. Read the class labels as reverse deletions, choose actual vertices in their classes, and reverse. The final deterministic runtime for explicit graph input and an actual optimal order is **2^{O(k^3)} N^{O(1)}**. For binary-compressed multiplicities, witness output itself may have length N, so a polynomial-log(N) time bound for writing the whole order is not claimed.

This sharpened complexity argument has been checked independently on paper, including the precise primary-source theorem and padding/continuation construction. It is not a Lean-verified complexity theorem. The Lean source proves the earlier, independent exact support-ILP characterization. The generic automata marker trick and the treatment of fixed-alphabet Parikh images are standard techniques; the proposed mathematical contribution is the graph-specific five-status reduction and its exact defect correspondence.
