# Arbitrary balanced low-band layers and exact central-binomial family

13 new modules / 76 independently strict replayed checkpoints; 358 inherited modules / 2009 inherited endpoints.

R116 goes beyond the six-way independent quartets of R115: every balanced selection of the entire low direction band is permitted. All statements included here are author/independently exact Lean replays with identical source, object and log bytes, using standard axioms only.

## Balanced adjacent-pair grouping and four-vertex blocks

For an arbitrary even k and any partition of 1,…,2k into two equal halves, first group adjacent consecutive pairs by their number of selected lengths. The pairs with two selected lengths and pairs with zero selected lengths have equal counts, so they can be paired; the mixed pairs have even count and pair among themselves. AdjPairGrouping, AdjPairPartition and AdjPairIndexed verify an actual fixed-point-free pairing and indexed partition into four-direction groups, each containing two selected and two complementary directions.

A block consisting of a,a+1,b,b+1 for 1≤a and a+1<b has the signed sum a−(a+1)−b+(b+1)=0. Any specified assignment of two labels to one color and two to the other can be ordered alternately. FourDirectionCycle and FourDirectionBlock prove this gives a genuine translated simple C4 on four vertices in the cyclic group, with disjoint endpoint assignments in each color, equal support and exact edge orbits. AdjacentPairBlock verifies the actual signed arithmetic and cast into reduced directions. AdjacentPairInteger also produces an integer translate of the walk with all vertices in [0,a+b+1]; all consecutive absolute differences are the specified labels. This bound is independent of their alternating order.

AdjacentBlocksActual is the actual graph transfer for a partition into such blocks with pairwise disjoint translated supports. It does not assume the existence of an arbitrary graph key, but disjoint placement of all the blocks remains a genuine extra condition; this conditional theorem alone does not establish the EPG conjecture for all even k.

## A complete and larger low-band family

Let k=2h, n=8h+1, with

  1≤m,    3m+1≤h,    24m−16≤4h−1.

Choose **any** set S of 2m elements from the low reduced direction band {2,3,…,4m+1}, not only the restricted six-way choices of each originally prescribed quartet. Balanced adjacent-pair grouping splits these 4m lengths into m valid C4 blocks with two of each color. Since the largest label is 4m+1, every bounded integer local block has offsets in [0,8m−1]. The adaptive translation argument from R115 packs these arbitrary four-point sets disjointly inside the unused middle band of the unchanged core cycle: a new block has at most 16i forbidden shifts after i blocks have been placed, and the combined translation-plus-span bound is 24m−16. All low labels, every remaining core label, and edge directions are verified by LowBlockInventory, LowBlockPacking and LowBlockCertificate.

The left connection set is the fixed core's left directions union the arbitrary balanced low selection. LowLayerCount proves that intersecting with the low interval recovers S exactly, and the explicit layer equals the one obtained from the actual graph certificate irrespective of how its low directions were grouped or placed.

Thus LowFamilyActual.low_family_class1 proves there are exactly

  binom(4m,2m)

distinct literal layer sets in this family, and every member's extended Petersen graph has chromatic index 2k+1 whenever n=3q with q≥7 prime. LowFamilyActual.low_family_linear and low_family_modulus give the explicit linear choice

  m = floor((h+3)/6) = floor((n+23)/48)

for h≥4. This is the central-binomial family rather than a product of six choices per fixed quartet. For m≥2 its count is strictly larger than 6^m (the elementary counting comparison follows by admitting all balanced low subsets, rather than only two per fixed block). We make no claim that these literal sets correspond to pairwise nonisomorphic graphs, or that this family is disjoint from every previous one.

## Scope and independent diagnostics

Independent diagnostics checked 4,620 arbitrary balanced low-band keys and 864,968 folded key edges, plus 52 actual semiprime graphs with 4,076 perfect matchings and 768,924 literal graph edges. These are finite regressions, not substitutes for the formal proof.

No general arbitrary-layer or asymptotic universal theorem is included in this formal package.
