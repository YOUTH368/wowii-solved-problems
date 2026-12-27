# All admissible semiprime orders with smaller prime at least five

6 new modules / 39 independently checked endpoints; 114 inherited modules / 588 inherited endpoints in adjacent pinned R88–R91 packages. Strict Lean 4.33.1, exact independent source/object/log bytes, standard logical axioms only.

At n=pq, 5≤p<q distinct odd primes and pq≡1 mod4, the literal odd/even folded-length split has edge chromatic number equal to regular degree (n+1)/2. In the low band, for a=pv choose v if p∤v, and otherwise 2q−v (which is a unit with the same parity, and a≡−p(2q−v) modulo n). The sign-reflected local divisor decomposition has the same unoriented edge orbit. High-band partners for a=qw stay as before, and the bands are disjoint under 4q<p(q−11). The nine exceptional small pairs outside the band condition are explicitly classified and all nine finite certificates checked by the Lean kernel (including n=65 correction). No external Hamilton or rainbow-key assumption remains.

**CompositeAllSignedSemiprimeDefault.all_signed_semiprime_default** (see exact module for endpoint name) is the complete p≥5 default theorem, and **CompositeSignedSemiprimeExponentialFamily.signed_semiprime_uniform_exponential_family** proves for q≥200 the existence of at least 2^{floor(pq/2000)} distinct literal connection sets, each giving a Class-1 graph. The more precise lower score is 2^{floor(q/200)(floor(p/2)−1)}. Shifted ranks sit strictly between matching bands, avoid both prime factors, and are admissible for both parity key constructions. Different switch subsets give different literal sets; no enumeration of graph isomorphism types is asserted.

Tests include actual full graph verification of nine exceptional semiprimes (665 factors, 114905 edges), and ten signed complete graph checks including p=5 with q up to 241 (4,190 factors, 4,350,710 edges). Larger key-only tests are explicitly separate. The unrestricted Horák–Rosa conjecture remains unsolved. This does not cover p=3, more than two distinct prime factors, or arbitrary connection sets.

Prior art: Horák–Rosa 2005 (DOI 10.1016/j.disc.2005.03.023), 2024 workshop §3 arXiv:2411.10046, classical Bermond–Favaron–Mahéo Hamilton decomposition JCTB 46 (1989), 142–153. Targeted public search did not locate these exact constructive families; not an absolute priority guarantee. AI-assisted research and independent AI Lean replay are not human peer review.

Replay with the four adjacent older packages and pinned Mathlib; set LEAN_BIN and MATHLIB_PACKAGES then ./replay.sh.
