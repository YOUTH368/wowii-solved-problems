<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# REGS C4-saturation on ladders: a reachable Node–Kayles checkpoint

The [original REGS question](https://dwest.web.illinois.edu/regs/c4sat.html) asks for the winner of the normal-play C4-saturation game on a ladder of even width. The REGS exposition already gives a list-game reduction and points out a Dawson’s Chess case. The result here is a concrete Lean equivalence for a specified reachable position, not a claim of priority or a solution of the initial-position question.

On the actual coordinate graph with two rows, Lean proves that every simple C4 is one grid cell (`grid_four_cycle_is_square`) and checks that the encoded red-edge legality is exactly C4-freeness (`legal_iff_grid_c4_free`). From the empty position one can legally color every horizontal edge red, leaving the rungs uncolored (`actual_grid_all_rails_checkpoint_reachable`). From this position onward, a legal move is exactly the choice of an available rung, and selecting a rung removes it and both of its path neighbors from availability (`actual_grid_step_from_railRed_iff`, `available_after_rung_iff`, and `rungAdj_iff_consecutive`). This is Node–Kayles on the rung path, stated by concrete legal-move correspondence rather than an abstract game-library isomorphism.

The checkpoint is reachable by some legal play; no player is proved able to force it, and no winner or periodicity statement for the initial even ladder is proved.

## Exact replay

Use pinned Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Run `lake update`, `lake exe cache get`, and `sh replay.sh`. The source SHA-256 is `0f40cad5acbfdcaf8dc09ed8c33c1aafbd840fc0d6cf88548af2af7039e0eff5`. The exact source was independently strictly replayed; all eight checked declarations use only standard axioms. AI assistance was used.

[Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean code: MIT](LICENSE).
