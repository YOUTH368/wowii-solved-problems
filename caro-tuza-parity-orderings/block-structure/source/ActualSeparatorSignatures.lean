/- SPDX-License-Identifier: MIT -/
import ActualSeparatorRank
set_option warningAsError true
set_option maxHeartbeats 0
namespace ParityBlock
variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Pointwise comparison preservation on a larger set preserves actual
neighbor counts to any subset, even if the marked vertex is outside
that subset (e.g. separator vertex counting forgotten neighbors). -/
theorem rankCount_congr_on {U S : Finset V} {f F : V → ℤ} {v : V}
    (backward : Bool) (hUS : U ⊆ S) (hv : v ∈ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, F x < F y ↔ f x < f y) :
    rankCount G backward U F v = rankCount G backward U f v := by
  unfold rankCount
  congr 1
  ext u
  simp only [rankedNeighbors,Finset.mem_filter]
  by_cases hu : u ∈ U
  · cases backward <;> simp [comesBefore,hu,h u (hUS hu) v hv,h v hv u (hUS hu)]
  · simp [hu]

theorem orderSignature_congr_on {U S : Finset V} {f F : V → ℤ} {v : V}
    (hUS : U ⊆ S) (hv : v ∈ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, F x < F y ↔ f x < f y) :
    orderSignature G U F v = orderSignature G U f v := by
  unfold orderSignature
  rw [rankCount_congr_on G false hUS hv h,rankCount_congr_on G true hUS hv h]

/-- Signature additivity on genuinely disjoint neighbor sets.
Shared separator edges are not counted twice here. -/
theorem orderSignature_union_disjoint {U W : Finset V} (F : V → ℤ) (v : V)
    (hd : Disjoint U W) :
    orderSignature G (U ∪ W) F v =
      merge (orderSignature G U F v) (orderSignature G W F v) := by
  have hc (b : Bool) : rankCount G b (U ∪ W) F v =
      rankCount G b U F v + rankCount G b W F v := by
    have hU : rankedNeighbors G b (U ∪ W) F v =
        rankedNeighbors G b U F v ∪ rankedNeighbors G b W F v := by
      ext u
      simp only [rankedNeighbors,Finset.mem_filter,Finset.mem_union]
      tauto
    have hd' : Disjoint (rankedNeighbors G b U F v) (rankedNeighbors G b W F v) := by
      apply Finset.disjoint_left.mpr
      intro u hu hw
      exact Finset.disjoint_left.mp hd ((Finset.mem_filter.mp hu).1)
        ((Finset.mem_filter.mp hw).1)
    unfold rankCount
    rw [hU,Finset.card_union_of_disjoint hd']
  unfold orderSignature
  rw [hc false,hc true,merge_signature]

theorem separatorExclusive_disjoint (S T : Finset V) :
    Disjoint (S \ T) (T \ S) := by
  apply Finset.disjoint_left.mpr
  intro v hvS hvT
  exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_sdiff.mp hvT).1

/-- Actual tree-decomposition-style join of two arbitrary ordered
pieces. Common bag order is preserved, and each common vertex's
signature to forgotten vertices is exactly the merge of the two
child signatures, not including or double-counting any bag edges. -/
theorem actual_separator_outside_signature_join {S T : Finset V} (f g : V → ℤ)
    (hAgree : CommonOrder S T f g) (hf : RankDistinct S f) (hg : RankDistinct T g) :
    ∃ F : V → ℤ, RankDistinct (S ∪ T) F ∧
      (∀ x ∈ S, ∀ y ∈ S, F x < F y ↔ f x < f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, F x < F y ↔ g x < g y) ∧
      (∀ v ∈ S ∩ T, orderSignature G ((S \ T) ∪ (T \ S)) F v =
        merge (orderSignature G (S \ T) f v) (orderSignature G (T \ S) g v)) := by
  obtain ⟨F,hF,hLS,hRT⟩ := actual_separator_order f g hAgree hf hg
  refine ⟨F,hF,hLS,hRT,?_⟩
  intro v hv
  have hVS : v ∈ S := (Finset.mem_inter.mp hv).1
  have hVT : v ∈ T := (Finset.mem_inter.mp hv).2
  rw [orderSignature_union_disjoint G F v (separatorExclusive_disjoint S T),
    orderSignature_congr_on G Finset.sdiff_subset hVS hLS,
    orderSignature_congr_on G Finset.sdiff_subset hVT hRT]

/-- No edge joining the two exclusive interiors: a hypothesis provided
by the running-intersection property of a tree-decomposition join.
With it, all forgotten vertices retain their actual full signatures. -/
theorem actual_separator_join_with_interior_signatures {S T : Finset V} (f g : V → ℤ)
    (hAgree : CommonOrder S T f g) (hf : RankDistinct S f) (hg : RankDistinct T g)
    (hedge : EdgesWithinPieces G S T) :
    ∃ F : V → ℤ, RankDistinct (S ∪ T) F ∧
      (∀ x ∈ S, ∀ y ∈ S, F x < F y ↔ f x < f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, F x < F y ↔ g x < g y) ∧
      (∀ v ∈ S ∩ T, orderSignature G ((S \ T) ∪ (T \ S)) F v =
        merge (orderSignature G (S \ T) f v) (orderSignature G (T \ S) g v)) ∧
      (∀ v ∈ S \ T, orderSignature G (S ∪ T) F v = orderSignature G S f v) ∧
      (∀ v ∈ T \ S, orderSignature G (S ∪ T) F v = orderSignature G T g v) := by
  obtain ⟨F,hF,hL,hR,hB⟩ := actual_separator_outside_signature_join G f g hAgree hf hg
  refine ⟨F,hF,hL,hR,hB,?_,?_⟩
  · intro v hv
    have hVS := (Finset.mem_sdiff.mp hv).1
    have hVT := (Finset.mem_sdiff.mp hv).2
    exact (orderSignature_restrict_left G F hVS hVT hedge).trans
      (orderSignature_congr_on G (fun _ h => h) hVS hL)
  · intro v hv
    have hVT := (Finset.mem_sdiff.mp hv).1
    have hVS := (Finset.mem_sdiff.mp hv).2
    exact (orderSignature_restrict_right G F hVT hVS hedge).trans
      (orderSignature_congr_on G (fun _ h => h) hVT hR)

#print axioms rankCount_congr_on
#print axioms orderSignature_union_disjoint
#print axioms actual_separator_outside_signature_join
#print axioms actual_separator_join_with_interior_signatures
end ParityBlock
