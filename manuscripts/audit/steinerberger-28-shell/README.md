<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: minimizing the variance of distances at fixed volume

Stefan Steinerberger’s [Some Open Problems, §28](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) asks which region of fixed volume minimizes the variance of the distance between two independent uniform draws.

## What Lean proves

In a finite-dimensional real Euclidean space of dimension **at least four**, fix any finite positive volume. Among measurable sets of that volume for which the distance between two independent uniform draws has finite second moment:

- A concentric spherical shell attains the minimum variance.
- Every minimizing set agrees, up to a Lebesgue-null set and a translation, with a concentric spherical shell.
- The shell has positive thickness; its inner radius may be zero. The theorem does not identify the minimizing radii or show when the inner radius is positive.

The final Lean statement is `DistanceVarianceSet.prescribed_volume_shell_minimizer_and_all_optima` in [Steinerberger28Shell.lean](Steinerberger28Shell.lean). The same file proves existence for finite positive density caps in every positive finite dimension, and includes the [earlier relaxed shell-structure theorem](https://github.com/YOUTH368/wowii-solved-problems/tree/41d91de5240ffb644be771be7d1284e44cf4ff37/steinerberger-28-shell). The shell theorem above does **not** cover dimensions one through three; the separately formalized one-dimensional theorem is below, and the [planar disk theorem](../steinerberger-28-planar/) is a separate project. Neither a high-dimensional asymptotic formula nor uniqueness of the optimal radius ratio is part of this formalization.

## Argument

1. **Existence.** A dimension-dependent lower bound on the variance controls the mean pair distance for all competitors no worse than a reference ball. Center each competitor and move its faraway mass into unused density capacity in a fixed central ball. This preserves the cap and cannot increase variance: the decrease in the second moment dominates the change in the squared mean pair distance. The search may therefore be restricted to probability laws on a compact ball, where the cap is weakly closed and both pair-distance moments are continuous. The minimum is attained, and the minimizing law can be recentered.
2. **Structure.** Strict negative type of Euclidean distance gives rotation invariance of a centered capped minimizer by midpoint averaging. A first-variation argument gives the adjusted radial cost ‖x‖² − 2 M P(x), where M is mean pair distance and P is the distance potential. In dimensions at least four the potential is strictly concave in the squared radius; the coercive adjusted cost is strictly convex there. A mass-one sublevel interval filled at the cap is the minimizing law, hence it is uniform volume on a shell.
3. **Original problem.** For prescribed volume v, take the cap to be 1/v. The shell has exactly volume v and gives an admissible uniform set law. Since every equal-volume uniform set law is capped, the two minima agree. For any minimizing set, centering its law and using the shell structure gives equality with a translated shell up to null sets. Lean also connects finite pair-distance second moment to finite ambient second moment.

The source question is credited above. The proof and its formalization were developed with AI assistance. This release makes no priority claim.

## Dimension one: the exact minimum and all optimizers

The standalone [Steinerberger28LineExtended.lean](Steinerberger28LineExtended.lean) proves `DistanceVarianceGini.line_uniform_extendedVariance_sharp_iff`. For every measurable subset of the real line of length `0 < v < ∞`, the extended variance of the distance between two independent uniform draws is at least **`v^2/18`**. Equality holds exactly when the set is an interval of length `v` up to a Lebesgue-null set. The Lean statement uses `Ioc b (b + v)`; changing endpoints does not change the law. It uses Mathlib’s extended variance, so it includes laws without a finite pair-distance second moment (their extended variance is infinite). This is the one-dimensional theorem, not a claim for dimensions two or three.

The proof writes the quantile of a capped law as an affine map plus a nondecreasing remainder. The extra remainder cannot lower the distance variance, and equality makes the remainder constant almost everywhere. The exact one-dimensional source was independently replayed under the strict pinned toolchain, with only the standard three axioms. SHA-256: `d6cfd2729d92be640cd1a58e7b15e0fcfc98d672c095176803743938e05eba21`.

## Reproduce

Lean 4.33.1; Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake update
lake exe cache get
lake env lean -j1 -DElab.async=false -DwarningAsError=true Steinerberger28Shell.lean
lake env lean -j1 -DElab.async=false -DwarningAsError=true Steinerberger28LineExtended.lean
```

Shell source SHA-256: `ae295a973e763c9e5a1b1860c0bc4ec512fd8945e41134e0cf483168054bdbeb`. The verified final statement prints only `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean code: [MIT](LICENSE).
