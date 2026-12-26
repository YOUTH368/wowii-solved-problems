/- SPDX-License-Identifier: MIT -/
import MultipartiteMinB
set_option warningAsError true
namespace MultipartiteParity

/-- Although a Type-B order may have many sink exceptions, the exact optimal
violation count improves on Type A by at most one in complete multipartite
graphs. -/
theorem typeA_typeB_min_gap (s : List ℕ) :
    minB s ≤ potential s ∧ potential s ≤ minB s+1 := by
  have h := oddParts_le_active s
  constructor
  · exact minB_le_potential s
  · unfold potential minB
    split_ifs <;> omega

/-- The improvement is exactly one precisely for a non-edgeless graph with
no odd parts, or an odd number of odd parts at least three. Otherwise the two
optimal violation counts agree. -/
theorem typeA_typeB_exact_gap (s : List ℕ) :
    potential s=minB s+(if 1 < activeParts s ∧
      (oddParts s=0 ∨ (3 ≤ oddParts s ∧ oddParts s%2=1)) then 1 else 0) := by
  have h := oddParts_le_active s
  unfold potential minB
  split_ifs <;> omega

#print axioms typeA_typeB_min_gap
#print axioms typeA_typeB_exact_gap
end MultipartiteParity
