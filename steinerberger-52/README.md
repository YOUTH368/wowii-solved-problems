<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Sharp-order bounds for reaching a small residual by row projections

The formalizations were developed with AI assistance and independently replayed against the pinned toolchain. The mathematical prose is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); the Lean code is [MIT](LICENSE).

## Provenance and scope

Stefan Steinerberger's *Some Open Problems*, §52, asks whether the logarithmic factor in his projection bound is necessary. The original paper is [Approximate Solutions of Linear Systems at a Universal Rate](https://arxiv.org/abs/2207.03388), SIAM J. Matrix Anal. Appl. 44 (2023). Michał Dereziński and Xiaoyu Dong [explicitly answered the existence question](https://arxiv.org/html/2604.09909v1#S2.SS4) by a random-iterate argument in April 2026. The upper bound below is an independent deterministic formalization, not a claim to solve their already-answered question. Its row selection is the established maximum-distance Kaczmarz rule; see [Nutini et al. (2016), §4.3](https://proceedings.mlr.press/r14/nutini16a.html). The 2-by-2 matrix and kernel-line initialization below are already used by [Yu and Diakonikolas (2026), equation (23) and the end of §2.3](https://arxiv.org/abs/2609.32034) to study cyclic and randomized updates. Here we give a direct-sum bound against every sequence of individual row projections for the normalized residual criterion. We do not claim publication priority.

## Upper bound

For a consistent system Ax=b let e=y−x, R(e)=||Ae||², and F=||A||_F². A projection onto nonzero row a_i changes e to e' = e − (a_i·e)a_i/||a_i||² and lowers ||e||² by d_i=(a_i·e)²/||a_i||². The weighted average of the d_i, with weights ||a_i||²/F, is R(e)/F; consequently choosing a maximizing row guarantees this much decrease. Zero rows cause no change. The maximizing rule can be implemented using the known residual Ay−b; it does not need x.

Choose an absolute tolerance δ>0. If every iterate through index q=floor(F/δ²) failed R(e)≤δ²||e₀||², then the first q+1 projections would each decrease squared error strictly more than δ²||e₀||²/F. The total would exceed the starting squared error, an impossibility. Therefore a prefix of at most q row projections succeeds, while never increasing distance to x. With δ=ε||A|| and n columns, q≤floor(n/ε²). The zero matrix is trivial. The Lean statement has a consistency witness x, arbitrary initial iterate, zero rows allowed and F>0.

## Lower bound

Let n=2r, r≥1, and 0<ε≤1/2. Put c=1−4ε² and s=√(1−c²)>0. Take A to be the block diagonal direct sum of r copies of the two rows (1,0) and (c,s), and initialize each block's error at (0,1). The blocks are invertible since s>0. To obtain the original problem's starting point y₀=0, take x to be the negative of this error and set b=Ax.

After any sequence of projections, each block's error (u,v) belongs to at least one of the two row kernel lines, since it starts on one line and any update of that block projects it to a line. On either line its squared residual u²+(cu+sv)² is exactly s²(u²+v²). Its squared error is always at most 1. Thus the total squared error E begins at r, the squared residual is always s²E, and any one projection can decrease E by at most s²≤8ε². Independently, each block matrix has squared operator norm at most 2 by Cauchy–Schwarz on its two unit rows. If the target ||Ay−b||≤ε||A||·||e₀|| holds, then s²E≤2ε²r. Because s²=8ε²−16ε⁴≥4ε², this requires E≤r/2. Consequently the sequence length is at least r/(16ε²)=n/(32ε²), for every row selection rule, even adaptive or randomized. This is a worst-case Ω(n/ε²) bound; together with the upper bound it gives Θ(n/ε²) for even n. Odd n≥3 can be handled by appending a 1-by-1 identity block with zero initial error, without changing the two-dimensional dynamics or increasing the operator bound; this final odd-dimensional corollary is paper-only.

This lower bound concerns indivisible exact row projections. It does not apply to arbitrary linear-system solvers, projections implementing multiple simultaneous equations, or averaging the iterates. It does not identify the optimal universal constant.

## Lean replay

Both files use Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. Run `lake update`, then `lake exe cache get`, then `lake env lean -DwarningAsError=true Steinerberger52Affine.lean` and `lake env lean -DwarningAsError=true Steinerberger52Lower.lean`. The SHA-256 values are respectively `546c88cd474a14ee973f3e52e89826500c9a4e0339eff400d8c2e33b2a84c6c2` and `8d28eec572cf851439e388cd428d004fbe68ecc5c54b3cee8b082c9ed82f7133`. The upper theorem is Steinerberger52.no_log_affine; the lower is Steinerberger52Lower.lower. Both print only the axioms propext, Classical.choice, and Quot.sound. The lower works in directly indexed 2D blocks; its theorem proves the spectral bound pointwise and states the stronger residual threshold 2ε²r. The identification with ordinary real block-diagonal matrices and translation that starts y₀=0 are displayed above.
