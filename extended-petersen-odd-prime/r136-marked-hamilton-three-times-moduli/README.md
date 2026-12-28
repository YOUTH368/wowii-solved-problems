# R136 — Prescribed-edge Hamilton decompositions at three-times moduli

A finite marked Hamilton-decomposition theorem and its application to the extended Petersen graphs, with exact Lean replay evidence.

## Mathematical statements

For $n=4k+1$, directions are the positive folded representatives $1,\ldots,2k$ of nonzero residues modulo sign. A *keyed* Hamilton decomposition of the circulant on a set of directions partitions its undirected edges into Hamilton cycles, one per direction, and includes the edge prescribed for that direction in its assigned cycle. The prescribed edges are arbitrary; they need not form a matching.

The actual local theorems are:

- **Common-gcd triple.** For three distinct folded directions $a,b,c$, if $\gcd(n,b)=\gcd(n,c)=d$ and $\gcd(a,d)=1$, every choice of prescribed edges admits a keyed decomposition. See `CommonGcdFull.keyed`. The proof uses rectangular switches in cyclic grid coordinates.
- **Unequal-divisor triple.** For the normalized directions $1,b,c$, where $b,c$ are distinct odd divisors of $n$, each at least 3 with quotients at least 3, the theorem applies under the strict bounds $\operatorname{finish}(b,c)<n$ and $4(b+c-2)<n$. Here $\operatorname{finish}(b,c)=3b+3c-2$ is the explicit packet-width function in the supplied Lean sources. See `UnequalPacket.normalized_keyed`, along with `ThreeMUnequalClosure.unequal_witness` and `ThreeMAssembly.folded_unit_triple` for the application and unit/sign transport. These are precisely the normalized-divisor assumptions formalized here, not the more general unmarked six-valent Hamilton-decomposition theorem.

For the main finite theorem, let $m>1$ be odd, $3\nmid m$, and $n=3m=4k+1$. Set $F=\varphi(m)$ and

$$
Q=\#\{d:1<d<m,\ d\mid m,\ \varphi(m/d)/2\text{ is odd}\}.
$$

If $5F>4m$ and $5F-4m+2\ge 2Q$, **every** $k$-element set of folded directions admits a keyed Hamilton decomposition for **every** prescribed set of origins. In particular $F/m\ge 5/6$ suffices for the two arithmetic inequalities. See `ThreeMFull.keyed_layer` and `ThreeMFull.keyed_layer_five_sixths`. The exact arithmetic partition is `ThreeMPartition.keyed_partition`.

An extended Petersen graph has two cyclic layers with complementary $k$-element direction sets on the same $n$ labels and one spoke per label. The degree is $2k+1$. There is an absolute $N$ such that for every $n\ge N$ satisfying the above arithmetic conditions, **all** these graphs have chromatic index $2k+1$ (Class 1). The threshold is uniform over moduli and literal balanced connection sets, not an explicit numerical bound. See `ThreeMFull.eventual_three_m_class1` and `ThreeMFull.eventual_five_sixths_class1`. These endpoints assume neither a local Hamilton-decomposition witness nor a supplied rainbow key: the common-gcd and unequal-divisor constructions, finite allocation, and the earlier absolute eventual rainbow-key theorem provide them.

The proof mechanism is to allocate the folded half-set into eligible singletons, compatible pairs and marked triples, then apply the common-support rainbow-key transfer: each factor loses its marked edge and is split into two alternating near-perfect matchings, which are paired across the layers using spokes. The remaining marked edges and spokes form one last perfect matching.

**Scope:** this does not settle the unrestricted extended Petersen graph conjecture. It covers the displayed $n=3m$, $3\nmid m$ classes, and is not a result for arbitrary powers of 3 or all small moduli. The local common-gcd statement is formalized at $n=4k+1$; the unequal-gcd result is formalized only for normalized divisor packets under the stated bounds. The elementary broader family consequences at a fixed radical are not separately counted as fresh Lean endpoints.

## Exact verification

All **93 current modules / 308 printed axiom checks** were built author-side and freshly rebuilt from the frozen same sources by a different reviewer in an isolated build path. The dependency order is in [MODULES.txt](MODULES.txt). All **279 source/object/log hashes** matched byte-for-byte with the frozen author artifacts. The current sources were compiled with Lean 4.33.1 under `-j1 -DElab.async=false -DwarningAsError=true`, with no incomplete proofs or nonstandard axioms: only subsets of `propext`, `Classical.choice`, `Quot.sound` (including axiom-free checks). The count refers to printed axiom-dependency checks, not independent new mathematical theorems.

The breakdown is arithmetic 12 modules / 62 checks, assembly 3 / 18, unequal packets 9 / 42, common-gcd 47 / 151, cycles 6 / 10, loose gadgets 15 / 24, and the $d=1$ case 1 / 1.

The independent build additionally resolved **314 unique earlier project modules**, verified their source/object hashes against prior independent/published manifests, and reused those objects rather than rebuilding them in this round. These historical dependencies are listed in [verification/HISTORICAL-OBJECTS.tsv](verification/HISTORICAL-OBJECTS.tsv), including their source/object hashes and prior release identifiers. Pinned external Mathlib package objects were reused. No current author project objects were used in the independent rebuild. The complete expected current source/object/log hashes, checkpoints and original relative module arguments are in [verification/EXACT-BUILD-HASHES.tsv](verification/EXACT-BUILD-HASHES.tsv), with separate [author logs](verification/author) and [independent logs](verification/neutral). Compiled binary objects are not distributed here.

## Reproducibility

Use the exact Lean 4.33.1 compiler (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, original platform x86_64 Linux), prebuilt Mathlib packages pinned in [external-pins.txt](external-pins.txt), and the exact historically verified object set. The earlier proof sources/replay instructions are in the repository history, including the [R121 fixed rainbow-key release](https://github.com/YOUTH368/wowii-solved-problems/tree/5cef5698ebcf38655310ba12478df48abbc9dcad/extended-petersen-odd-prime/r121-eventual-rainbow-keys-and-class1) and [R125 matching-threshold release](../r125-exact-arithmetic-matching-thresholds).

```sh
sha256sum -c SHA256SUMS
export LEAN_BIN=/path/to/lean
export MATHLIB_PACKAGES=/path/to/pinned/.lake/packages
export HISTORICAL_LEAN_PATH=/path/to/exact/prior/objects:/another/prior/object/directory
./replay.sh --check-only
./replay.sh --out /new/empty/directory
```

The historical path must contain the precise objects in the registry; the first resolved object for each module is checked against its expected digest before use. The script reconstructs the original relative module invocations, checks every current source and both logs, and when compiling compares all fresh output object/log hashes. `--check-only` checks distribution, current source/log evidence, compiler and package pins, and historical object hashes, but does not execute a Lean proof build. The fresh replay here is **incremental**, not a source-only rebuild of all historical dependencies. Expected object hashes refer to the original pinned toolchain and platform.

## Context and prior work

- P. Horák and A. Rosa, *Extended Petersen graphs*, Discrete Math. 299 (2005), 129–140, [DOI](https://doi.org/10.1016/j.disc.2005.03.023): the extended Petersen graph setting and conjecture.
- J.-C. Bermond, O. Favaron and M. Mahéo, *Hamiltonian decomposition of Cayley graphs of degree 4*, J. Combin. Theory Ser. B 46 (1989), 142–153, [DOI](https://doi.org/10.1016/0095-8956(89)90040-3): four-valent Cayley Hamilton decompositions.
- M. Dean, *Hamilton cycle decomposition of 6-regular circulants of odd order*, J. Combin. Des. 15 (2007), 91–97, [DOI](https://doi.org/10.1002/jcd.20118), and E. E. Westlund, J. Liu and D. L. Kreher, *6-regular Cayley graphs on abelian groups of odd order are hamiltonian decomposable*, Discrete Math. 309 (2009), 5106–5110, [DOI](https://doi.org/10.1016/j.disc.2009.03.043): unmarked six-valent decompositions.
- C. Fan, D. R. Lick and J. Liu, *Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian groups*, Discrete Math. 158 (1996), 49–62, [DOI](https://doi.org/10.1016/0012-365X(95)00035-U): classical product/switch constructions.
- R. Javadi and M. Miralaei, *A conjecture on rainbow Hamiltonian cycle decomposition*, Discrete Math. 349 (2026), 114676, [DOI](https://doi.org/10.1016/j.disc.2025.114676): a rainbow-decomposition result in the distinct dense, complete-graph regime.
- The earlier R121 key theorem supplies the actual eventual equal-support rainbow keys. R125 gives exact thresholds for universal compatible pairing; failure of that pairing criterion is not a non-colourability result. R136 instead allows marked triples, addressing the three-times moduli above.

The contribution concerns the prescribed-edge constraints and arithmetic partition, not ordinary unmarked Hamilton decomposability. No priority claim about unpublished work is made.

Lean code retains the repository MIT license, mathematical expository material CC BY 4.0. Earlier dependencies retain their licenses and attributions, including the separately maintained Apache-2.0 Norin–Steiner matching port. No private manuscript is included.
