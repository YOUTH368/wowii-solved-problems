<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28 in the plane: the same-area disk minimizes distance variance

Stefan Steinerberger’s [Some Open Problems, §28](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) asks for a sharp variance inequality for the distance between two independent uniform points in a region of prescribed positive finite volume. This project treats **dimension two**. See the [separate one-dimensional and higher-dimensional results](../steinerberger-28-shell/).

For a planar measurable region of area **A > 0**, use the disk of radius **√(A/π)** as the comparison. There is no convexity, connectedness, or boundedness premise. The statement of optimal shape is up to translation and changes on sets of area zero, not pointwise convexity of every representative.

## Verified statements

- `VarianceCut.planar_finite_area_set_disk_variance`: the same-area disk minimizes pair-distance variance for every positive finite area competitor with finite pair-distance second moment. The coordinate moment needed by the capped-law theorem is derived, not assumed.
- `VarianceCut.planar_finite_area_set_disk_extended_variance`: the same lower bound for all positive finite areas, with ∞ assigned when the pair-distance second moment is infinite. It does not use a totalized real-valued integral in this case.
- `VarianceCut.planar_disk_optimality_at_radius`: for every radius r > 0, among planar probability laws with finite second moment and density bounded by 1/(πr²), the uniform disk is optimal. Equality holds exactly when rescaling by the factor 1/r and translating the mean to zero gives the uniform unit-disk law. For measurable regions this gives the literal set-level equivalence in `VarianceCut.planar_finite_area_set_disk_variance_eq_iff` and `VarianceCut.planar_finite_area_set_disk_extended_variance_eq_iff`: equality holds exactly when the set equals a translated same-area disk almost everywhere. The latter does not assume a finite moment. `VarianceCut.evariance_eq_extendedPairDistanceVariance` identifies the extended functional with Mathlib’s extended variance for every planar probability law.

The proof uses strict negative type of distance to compare pair means through the disk's distance potential. A radial potential estimate and the density cap then control the potential term by the competitor's second moment. A lower bound for the disk's mean distance used in the comparison is proved from exact disk moments and a polynomial lower bound, not assumed. Radius changes, disk normalization, and the null circular boundary are handled in Lean.

## Sharp explicit constant and complete planar statement

The unit disk has pair-distance second moment 1 and mean 128/(45π); the latter is also recorded by [Bonnet, Gusakova, Thäle, and Zaporozhets](https://arxiv.org/pdf/2010.03351#page=3). Thus the sharp coefficient multiplying the area is **c₂ = [1 − (128/(45π))²]/π**. The Lean declaration `DiskMeanProof.planar_area_evariance_sharp_iff` now verifies this explicit coefficient and the if-and-only-if optimizer characterization in a single theorem, using Mathlib’s `evariance`. It assumes only measurability and positive finite area, and permits infinite second moments. To evaluate the disk mean, the proof matches bounded even moments through a binomial identity and then uses uniform polynomial approximation of the square root. For infinite second moment, the shifted second moment is infinite for every real shift, which explains the extended convention used in the source.

## Reproduce

Lean 4.33.1; Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake update
lake exe cache get
lake env lean -j1 -DElab.async=false -DwarningAsError=true Steinerberger28Planar.lean
```

The result was independently replayed under this strict toolchain. The printed axioms are `propext`, `Classical.choice`, and `Quot.sound` only. Source SHA-256: `ec5226ac39698994ede0127884c6b2d95f107c7c397dbec16cfeba2ebc2ec976`.

The work used AI assistance. It makes no priority claim. Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
