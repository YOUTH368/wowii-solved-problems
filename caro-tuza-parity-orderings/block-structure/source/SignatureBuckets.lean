/- SPDX-License-Identifier: MIT -/
import BlockSignature
set_option warningAsError true
namespace ParityBlock

def Valid (s : Sig) : Prop := s.odd = true → s.hasIn = true

theorem signature_valid (i o : ℕ) : Valid (signature i o) := by
  unfold Valid signature
  simp only [decide_eq_true_eq]
  omega

theorem merge_valid (a b : Sig) (ha : Valid a) (hb : Valid b) : Valid (merge a b) := by
  rcases a with ⟨a₁,a₂,a₃⟩
  rcases b with ⟨b₁,b₂,b₃⟩
  cases a₁ <;> cases a₂ <;> cases a₃ <;>
  cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp_all [Valid, merge]

def bucket (s r : ℕ) : Fin 4 :=
  if r = 0 then 0
  else if r = s-1 then 1
  else if r % 2 = 1 then 2 else 3

/-- Each clique rank belongs to a bucket whose signature is constant, even
if the clique has arbitrarily many vertices. -/
theorem clique_bucket_signature (s r : ℕ) (hs : 2 ≤ s) (hr : r < s) :
    signature r (s-1-r) =
      if bucket s r = 0 then ⟨false,false,true⟩
      else if bucket s r = 1 then ⟨decide ((s-1)%2=1),true,false⟩
      else if bucket s r = 2 then ⟨true,true,true⟩
      else ⟨false,true,true⟩ := by
  unfold bucket signature
  by_cases h0 : r = 0
  · subst r
    have hpos : 0 < s - 1 := by omega
    simp [hpos]
  · by_cases he : r = s-1
    · subst r
      have hpos : 0 < s - 1 := by omega
      simp [h0, hpos]
    · have hip : 0 < r := by omega
      have hop : 0 < s - 1 - r := by omega
      by_cases hp : r % 2 = 1 <;> simp [h0, he, hip, hop, hp]

theorem bucket_eq_signature_eq (s r t : ℕ) (hs : 2 ≤ s)
    (hr : r<s) (ht : t<s) (h : bucket s r = bucket s t) :
    signature r (s-1-r) = signature t (s-1-t) := by
  rw [clique_bucket_signature s r hs hr, clique_bucket_signature s t hs ht, h]

#print axioms signature_valid
#print axioms merge_valid
#print axioms clique_bucket_signature
#print axioms bucket_eq_signature_eq
end ParityBlock
