# Independent neutral review: AutomatonCost

PASS exact source, compiled object and author/neutral logs byte-identical. Source SHA-256 322b4d639db41853eb950a50ccc2f20c68aba6aada586b94ff4c940bff49fedc; compiled object SHA-256 8422bd83e033b0fd37a0fcda8f1e507fce663a1c2b8e770b54c2e26c49e0e394. Strict Lean 4.33.1 replay in a clean isolated directory preserving relative source module path r84-parity/AutomatonCost.lean, LEAN_PATH=r84-parity containing independently compiled AutomatonTrace. Eight standard axiom checkpoints, no sorry/admit/custom axiom/native_decide/unsafe source declarations. Evidence in r84-neutral/isolated-automaton/r84-parity/AutomatonCost.neutral.log and corresponding hash/version files.

Logical scope of eight checked endpoints:
* groupCount_word counts the number of word occurrences belonging to a duplicate-free set of labels. Nodup is essential, otherwise summing across duplicate labels would overcount.
* groupCount_neighbors instantiates with a Boolean neighbor-label predicate, assuming exact membership correspondence for labels appearing in the particular word.
* xorParity_exact recovers parity of group count from valid past flags.
* anySeen_exact recovers whether at least one occurrence exists in the group from valid past flags.
* anyLive_exact recovers whether at least one occurrence remains in the group from valid remaining flags.
* transitionSignature_exact gives parity and zero flags of numeric earlier/later group counts using valid past flags of q and a valid suffix trace from r.
* signature_defect proves exact numerical Boolean defect predicate for Type A and B under the previously confirmed official definitions.
* automaton_defect_exact combines count equivalence and flag exactness, proving predicate equality for supplied Boolean adjacency and actual before/after occurrence words.

Important verified behavior: earlier flags come from the old state q and later flags from the new state r, so when a label is adjacent to itself (a clique type), the current occurrence is not counted provided the supplied past and future lists exclude the current occurrence. This reflects the intended paper transition. The theorem deliberately does not need a step relation between q and r because its assumptions already guarantee correspondence to the two supplied words independently. It does not itself certify that q and r arise in a single accepted word, that a supplied adjacency predicate is the actual quotient adjacency, or that the objective aggregated over all transitions is optimized by an ILP. It substantially formalizes the local automaton cost/signature semantics but remains distinct from a complete formal optimizer proof.

No mathematical error found. The graph-to-label encoding and cover-label projection conditions, sequence reconstruction, global DP/ILP optimality and complexity remain paper-level unless separately demonstrated as formal statements. Combined with AutomatonTrace and independently checked ComponentOrderCost and CoverNeighbourCounts, the exact word-level costs and given-order graph decomposition have verified components.
