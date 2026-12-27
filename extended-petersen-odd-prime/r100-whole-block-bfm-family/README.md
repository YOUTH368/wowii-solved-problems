# Whole-block switched families at every odd EPG modulus

8 new modules / 50 strict independently replayed endpoints; 167 inherited modules / 869 inherited endpoints from pinned adjacent packages. All new proofs use only standard logical axioms. The classical BFM Hamilton decomposition theorem is an explicit hypothesis, not a newly declared axiom.

**CompositeWholeExponentialFamily.whole_block_exponential**: for every k≥32, n=4k+1, assuming the published BFM theorem for connected four-regular cyclic Cayley graphs at n, constructs exactly 2^floor(n/64) distinct literal connection sets whose extended Petersen graphs have optimal chromatic index 2k+1. Unlike prior reserve-density results, there is no prime-support or totient-density condition.

**CompositeWholeExponentialFamily.whole_default_chromaticIndex**: at every k≥2, assuming BFMAt k, the actual odd/even positive folded length partition gives chromatic index 2k+1.

The construction pairs consecutive ranks from the top; if k is odd, retains rank1 singleton (unit lengths 1 and 2). Independently swap only whole paired blocks in the high band. The two lengths of every ordinary block in each resulting layer differ exactly 2, giving a connected simple four-regular Cayley graph as n is odd. The published BFM theorem supplies two Hamilton cycles, and the exact formal key-edge rotation, block edge coverage and rainbow factorization then build the perfect matchings. Both even and odd key layer images and the literal powerset count are checked.

This is a conditional Lean result and a paper-level theorem using the known BFM theorem, not a new proof of BFM itself. The earlier unconditional one-unit formalization alone cannot replace BFM for every both-nonunit block. It is not a proof for arbitrary connection sets and does not count pairwise nonisomorphic graphs.

Independent tests: 7,480 signed layer sets and 4,038,000 actual length slots. A finite direct-grid construction tested 2,985 consecutive both-nonunit pairs and 3,762 general connected pairs (5,483,754 total edges). Actual full graph tests: 22 examples, 3,232 perfect factors, 1,802,044 exact edges and 1,592 pair blocks including 258 both-nonunit. In particular n=105,165,945 have totient density <1/2, and all 14 whole-block switches were used at n=945. Tests are not a general Lean BFM proof.

Prior Horák–Rosa balanced prime results (2005) and BFM (1989) are acknowledged; no novelty of the classical result, full conjecture resolution, or human peer review claimed. See the scope note.

Replay with pinned adjacent prior packages and Mathlib; set LEAN_BIN and MATHLIB_PACKAGES then run ./replay.sh.
