<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: attainment within the convex class

For every positive finite prescribed volume in every positive finite-dimensional real inner-product space, a compact convex region attains the minimum of the variance of the distance between two independent uniform samples, among **all measurable convex regions** of that volume. The endpoint uses Mathlib's extended variance with the normalized restricted Haar measure as the uniform law.

This is about the convex class only. It does not give its minimum variance, characterize the best convex regions, or assert uniqueness. It complements the [strict convex gap](../steinerberger-28-convex-gap/) in dimension at least five; that separate result shows that the attained convex minimum is larger than the unrestricted minimum.

## Proof outline

1. A positive finite-volume convex set can be replaced by its compact convex closure, with no change to the restricted measure, hence no change to the sampling law.
2. For a volume-one convex body, take a smaller affine copy inside it. Its product mass is the contraction ratio to the power `2d`, and its distance distribution is a scaled copy of the original one. The variance integral over this subset controls the squared mean distance. Centering then turns the squared pair moment into twice the ordinary second moment.
3. The second-moment bound gives a common enclosing ball for a centered minimizing sequence. Blaschke selection supplies a Hausdorff-convergent convex subsequence. The boundary of its limit has Haar measure zero, so dominated convergence preserves volume, the centroid, and both distance moments.
4. Normalize Haar measure by the reciprocal of the prescribed volume to apply the volume-one result.

The component results are based on classical convex geometry and compactness; no priority is claimed for those ingredients. For example, the stronger classical covariance-based circumradius bound is in [Kannan, Lovász and Simonovits, Theorem 4.1](https://www.renyi.hu/~miki/KannanLovSimIso.pdf). The original question about unrestricted shapes and variance is [Steinerberger §28](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30). AI assistance was used.

## Exact replay

Lean `4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Run `lake update`, `lake exe cache get`, and `sh replay.sh` in this directory. The exact source SHA-256 is `ac8c694d0a66321bf1e575d23d7aad40cacca74b8e81302cb585591101f529b7`; its mathematical scope and strict replay were independently verified. Check the endpoint `Stein28ConvexAttains.prescribed_volume_convex_attains_extended_distance_variance`. It uses only the standard Lean axioms.

Lean code: [MIT](LICENSE). Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
