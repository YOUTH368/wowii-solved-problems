/- SPDX-License-Identifier: MIT -/
import MonoPoolInventory

namespace MonoPoolSparse
open Finset MonoActualBlock MonoPoolInventory MonoPairExposure MonoDifferenceInventory
open ActivePairPools AdjPairPartition DifferenceBudget TranslationDegrees EPGOrbit
abbrev V (k:ℕ) := ZMod (4*k+1)

def support {k:ℕ} {A B:Finset (Fin k)} (e:A≃B) (i:A) : Finset (V k) :=
  monoSupport (lower i.val:V k) (lower (e i).val:V k) 1

theorem lower_cast_inj (k:ℕ) : Function.Injective (fun i:Fin k=>(lower i:V k)) := by
  intro i j he
  have hi:=lower_bounds i
  have hj:=lower_bounds j
  have hv:=congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv
  apply Fin.ext
  unfold lower at hv
  omega

/-- A small mono pool has a trivial active-support bound; a large
pool admits a simultaneous sparse pairing by the finite permutation
lemma. Every actual support is the explicit C4 with its two diagonals. -/
theorem sparse_mate {k:ℕ} (A B:Finset (Fin k)) (hcard:A.card=B.card)
    (hAB:Disjoint A B) (r:ℕ) (hbudget:(4*k+1)*8^r<r.factorial) :
    ∃ e:A≃B,∀ δ:V k,δ≠0→
      (active (support e) δ).card≤8*r+7 ∨ (active (support e) δ).card≤r := by
  classical
  let e:A≃B := Fintype.equivOfCardEq (by simpa using hcard)
  by_cases small : A.card<8*r+8
  · refine ⟨e,fun δ _=>Or.inl ?_⟩
    have h := card_le_univ (active (support e) δ)
    simp at h
    omega
  · let a : A→V k := fun i=>lower i.val
    let b : A→V k := fun i=>lower (e i).val
    have hb : Function.Injective b := by
      intro i j h
      exact e.injective (Subtype.ext (lower_cast_inj k h))
    have hN : 0<Fintype.card A := by
      rw [Fintype.card_coe]
      exact lt_of_lt_of_le (by omega : 0<8*r+8) (Nat.le_of_not_gt small)
    have hr : 2*r≤Fintype.card A := by
      rw [Fintype.card_coe]
      exact le_trans (by omega : 2*r≤8*r+8) (Nat.le_of_not_gt small)
    have hbgt : Fintype.card (V k)*8^r<r.factorial := by simpa [V,ZMod.card] using hbudget
    obtain ⟨σ,hσ⟩ := mono_sparse a b 1 (fun z:V k=>z) r hb hN hr hbgt
    let f:A≃B := σ.trans e
    refine ⟨f,fun δ hδ=>Or.inr ?_⟩
    exact mono_active_bound k r (fun i:A=>lower i.val) (fun i:A=>lower (f i).val) δ hδ
      (fun i=>lower_bounds i.val) (fun i=>lower_bounds (f i).val)
      (pairLengths_disjoint hAB f)
      (by
        have hset : diagTags k (fun i:A=>lower i.val) (fun i:A=>lower (f i).val) δ =
            (univ.filter (fun i:A=>diagonalHit (a i) (b (σ i)) 1 δ)) := by
          ext i
          simp only [diagTags,mem_filter,mem_univ,true_and];rfl
        rw [hset]
        -- Finset filtering is independent of the chosen decision procedure.
        convert hσ δ using 1)

/-- The sparse choice simultaneously supplies the actual colored
C4 endpoints and exact direction cover of the mono pools. -/
theorem mono_sparse_family {k:ℕ} (P:Finset (Fin k)) (S:Finset (Fin (2*k)))
    (hbal:∑ i∈P,AdjPairGrouping.score (colorOf S) i=P.card)
    (r:ℕ)(hbudget:(4*k+1)*8^r<r.factorial) :
    let A := bucket P (colorOf S) 2
    let B := bucket P (colorOf S) 0
    ∃ e:A≃B,
      Function.Injective (poolLabel e) ∧
      univ.image (poolLabel e)=poolDir (A∪B) ∧
      (∀ i b a,poolLabel e (i,b,a)∈S ↔ b=false) ∧
      (∀ i b,Function.Injective (matching i.val (e i).val b)) ∧
      (∀ i b,Set.range (matching i.val (e i).val b)=(support e i:Set (V k))) ∧
      (∀ i b a,s(matching i.val (e i).val b (a,false),matching i.val (e i).val b (a,true))∈
        edgeOrbit ((((poolLabel e (i,b,a)).val+1:ℕ)):V k)) ∧
      (∀ δ:V k,δ≠0→(active (support e) δ).card≤8*r+7 ∨ (active (support e) δ).card≤r) := by
  dsimp
  let A:=bucket P (colorOf S) 2
  let B:=bucket P (colorOf S) 0
  have hAB : Disjoint A B := bucket_disjoint P _ 2 0 (by decide)
  obtain ⟨e,hs⟩:=sparse_mate A B (bucket_counts P _ hbal).1.symm hAB r hbudget
  refine ⟨e,poolLabel_inj hAB e,poolLabel_image e,pool_color P S e,?_,?_,?_,hs⟩
  · intro i b
    apply matching_inj
    intro he
    apply disjoint_left.mp hAB i.property
    rw [he]
    exact (e i).property
  · exact fun i b=>matching_support i.val (e i).val b
  · exact fun i b a=>matching_edge i.val (e i).val b a

theorem support_card {k:ℕ} {A B:Finset (Fin k)} (hAB:Disjoint A B) (e:A≃B) (i:A) :
    (support e i).card=4 := by
  have hne : i.val≠(e i).val := by
    intro h
    exact (disjoint_left.mp hAB i.property) (by rw [h];exact (e i).property)
  have he : support e i=(univ : Finset (Fin 2×Bool)).image (matching i.val (e i).val false) := by
    ext x
    have hr := matching_support i.val (e i).val false
    change x∈(monoSupport (lower i.val:V k) (lower (e i).val:V k) 1 : Finset (V k)) ↔ _
    change x∈(monoSupport (lower i.val:V k) (lower (e i).val:V k) 1 : Set (V k)) ↔ _
    rw [←hr]
    simp
  rw [he,card_image_of_injective _ (matching_inj _ _ hne false)]
  decide

#print axioms support_card
#print axioms lower_cast_inj
#print axioms sparse_mate
#print axioms mono_sparse_family
end MonoPoolSparse
