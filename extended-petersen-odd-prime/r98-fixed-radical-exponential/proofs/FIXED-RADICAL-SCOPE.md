# Fixed radical families above half totient density

Let n=4k+1 and D=∏_{p|n}p, A=∏_{p|n}(p−1), with each prime occurring once in the products. Assume D<2A and k≥max(32,16D,D²). Then the construction gives exactly

    2^floor(n/(64D))

distinct literal connection sets giving Class-1 extended Petersen graphs, with chromatic index 2k+1.

Here D and A depend only on the fixed prime support. Our theorem applies with arbitrary positive exponents of its primes, with n≡1 mod4 and sufficient size. It does not claim every connection set works or count nonisomorphic graphs.

## Why the hypothesis naturally arises

The totient identity D φ(n)=n A implies D<2A iff φ(n)/n>1/2. Let I(n) be the parity correction from R97, so I(n)≤D. Write n=DM. Strict density gives 2A≥D+1 and therefore 2φ(n)≥n+M. At k≥D², M≥4D. With L=floor(k/(16D)), 8L≤M, so

    φ(n)≥2k+2L+I(n).

This is exactly the reserve capacity criterion from R97.

To supply L high admissible switches, choose ranks i=D(floor(k/D)−L+j)+1 for 0≤j<L. They are distinct, 1≤i≤k, 7k<8i, and adjacent lengths 2i−1, 2i are congruent to 1, 2 modulo every prime dividing n. All such primes are odd, so both lengths are units. Reserve both lengths at each rank before matching each nonunit to an unused unit of the same parity. Then any subset of the ranks can be switched independently in an actual rainbow key (even or odd k). By the previously independently checked one-unit Hamilton construction and graph assembly, each subset yields an optimal edge-colouring. The count is 2^L=2^floor(n/(64D)).

This is a single support-uniform theorem, not a list of improved constants for special masks. For example S={3,5,17} has density (2·4·16)/(3·5·17)=128/255 just above 1/2, and the theorem still gives exponential families at any sufficiently large n whose exact prime support is S. The n=2025, S={3,5} actual graph is tested end-to-end (1,013 factors, 2,051,325 edges, 472 two-length blocks).

## Prior art and scope

Horák–Rosa, Discrete Mathematics 2005, DOI 10.1016/j.disc.2005.03.023, §2.6/Theorem 7, gives balanced sets for prime n and even k and remarks on exponentially many nonisomorphic examples. BFM, JCTB 46 (1989), 142–153, DOI 10.1016/0095-8956(89)90040-3, proves classical degree-four Cayley Hamilton decomposition. These classical contributions are not claimed original. R97's targeted public searches did not locate the same explicit composite support matching/count criteria, but cannot exclude earlier or unpublished overlap. The new scope here is a uniform fixed-support sufficient theorem, not a necessary threshold for edge-colouring itself; it does not settle the general conjecture that every eligible extended Petersen graph is Class 1. AI-assisted proof development and independent Lean replay are not human peer review.
