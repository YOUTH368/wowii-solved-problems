/- SPDX-License-Identifier: MIT -/
import UnifiedLocalPieces

set_option maxHeartbeats 4000000

namespace SparseBlockFamily
open Finset EPGOrbit TranslationDegrees UnifiedBlockData UnifiedLocalPieces
open ActivePairPools AdjPairPartition
abbrev V (k:ℕ) := ZMod (4*k+1)

/-- Finite tag and slot inventory, actual local matching data, and a
uniform nonzero difference bound. Existence of translations is not
a field of the certificate. -/
structure Family (k:ℕ) (S D:Finset (Fin (2*k))) (B:ℕ) where
  T : Type
  I : T→Type
  ft : Fintype T
  dt : DecidableEq T
  fi : ∀ t,Fintype (I t)
  data : Data k S D T I
  sparse : letI := ft; letI := dt;
    ∀ δ:V k,δ≠0→(active data.U δ).card≤B

noncomputable def ofData {k B:ℕ} {S D:Finset (Fin (2*k))}
    {T:Type} {I:T→Type} [Fintype T] [DecidableEq T] [∀ t,Fintype (I t)]
    (A:Data k S D T I)
    (h:∀ δ:V k,δ≠0→(active A.U δ).card≤B) : Family k S D B :=
  ⟨T,I,inferInstance,inferInstance,inferInstance,A,h⟩

noncomputable def combine {k B C:ℕ} {S D E:Finset (Fin (2*k))}
    (A:Family k S D B) (H:Family k S E C) (hd:Disjoint D E) :
    Family k S (D∪E) (B+C) := by
  letI := A.ft
  letI := A.dt
  letI := H.ft
  letI := H.dt
  letI : ∀ t:A.T,Fintype (A.I t) := A.fi
  letI : ∀ t:H.T,Fintype (H.I t) := H.fi
  letI : ∀ t:A.T⊕H.T,Fintype (sumSlot A.I H.I t) := fun t=>
    match t with
    | .inl a=>A.fi a
    | .inr b=>H.fi b
  refine ofData (join A.data H.data hd) ?_
  intro δ hδ
  rw [join_active]
  exact Nat.add_le_add (A.sparse δ hδ) (H.sparse δ hδ)

/-- Relabel only the direction-set proof and the numerical upper bound.
All matching data and the tag type remain unchanged. -/
noncomputable def widen {k B C:ℕ} {S D E:Finset (Fin (2*k))}
    (A:Family k S D B) (hd:D=E) (hB:B≤C) : Family k S E C := by
  subst E
  exact ⟨A.T,A.I,A.ft,A.dt,A.fi,A.data,fun δ hδ=>(A.sparse δ hδ).trans hB⟩

/-- Every balanced active even-sized pair pool has a sparse family over
its exact original (not renumbered) direction set. -/
theorem active_family {k:ℕ} (P:Finset (Fin k)) (S:Finset (Fin (2*k)))
    (hbal:∑ i∈P,AdjPairGrouping.score (colorOf S) i=P.card)
    (hEven:Even P.card) (r:ℕ) (hbudget:(4*k+1)*256^r<r.factorial) :
    Nonempty (Family k S (poolDir P) (12*r+10)) := by
  classical
  let A:=bucket P (colorOf S) 2
  let B:=bucket P (colorOf S) 0
  let M:=bucket P (colorOf S) 1
  let χ:=fun i:Fin k=>colorOf S i false
  have h8 : (4*k+1)*8^r<r.factorial := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 8≤256) _)) hbudget
  have hAB : Disjoint A B := bucket_disjoint _ _ _ _ (by decide)
  obtain ⟨e,hs⟩:=MonoPoolSparse.sparse_mate A B (bucket_counts P _ hbal).1.symm hAB r h8
  let F : Family k S (poolDir (A∪B)) (8*r+7) := ofData (monoData P S e) (by
    intro δ hδ
    rcases hs δ hδ with h|h
    · exact h
    · exact h.trans (by omega))
  have hM : Even M.card := mixed_even P _ hbal hEven
  obtain ⟨σ,keep,hkeep,hsp⟩:=MixedFamilyBudget.choose_mixed_family M χ hM r hbudget
  let G : Family k S (poolDir M) (4*r+3) := ofData (mixedData P S M rfl σ keep hM hkeep) (by
    intro δ hδ
    have hh : active (mixedData P S M rfl σ keep hM hkeep).U δ =
        active (MixedFamilyMatching.support M σ keep χ) δ := by
      ext t
      simp only [active,mem_filter,mem_univ,true_and]
      unfold mixedData
      generalize MixedFamilyMatching.local_family P S M rfl σ keep hM hkeep = hh
      rcases hh with ⟨hi,hC,hcol,hcard,hm,he,hEdge⟩
      rfl
    rw [hh]
    convert hsp δ hδ using 1)
  have hdis : Disjoint (poolDir (A∪B)) (poolDir M) := by
    apply poolDir_disjoint
    rw [disjoint_union_left]
    exact ⟨bucket_disjoint P _ 2 1 (by decide),bucket_disjoint P _ 0 1 (by decide)⟩
  have hcover : poolDir (A∪B) ∪ poolDir M=poolDir P := by
    rw [←poolDir_union]
    congr 1
    rw [show A∪B∪M=B∪M∪A by ac_rfl]
    exact bucket_union P _
  exact ⟨widen (combine F G hdis) hcover (by omega)⟩

/-- Odd and even cases of the complete finite sparse-family theorem.
The odd case includes one six-point absorber. The full proof uses no
packing or matching-existence assumption. -/
theorem full_family (k:ℕ) (hk:2≤k) (S:Finset (Fin (2*k))) (hS:S.card=k)
    (r:ℕ)(hbudget:(4*k+1)*256^r<r.factorial) :
    Nonempty (Family k S univ (12*r+11)) := by
  classical
  rcases Nat.even_or_odd k with he|ho
  · have hbal : ∑ i∈(univ : Finset (Fin k)),AdjPairGrouping.score (colorOf S) i=(univ : Finset (Fin k)).card := by
      simpa using AdjPairPartition.score_balance S hS
    obtain ⟨F⟩:=active_family univ S hbal (by simpa using he) r hbudget
    have hu : poolDir (univ : Finset (Fin k))=univ := (ActivePoolActual.even_active_pools he S hS).2.2.2
    exact ⟨widen F hu (by omega)⟩
  · have hk3 : 3≤k := by
      obtain ⟨n,hn⟩:=ho
      omega
    let top : Fin k := ⟨k-1,by omega⟩
    obtain ⟨x,y,p,m,hxy,hyt,hp,hm,hR,hc,hE,hpc,hbal,hmono,hMix,hDir⟩:=
      ActivePoolActual.odd_active_pools ho hk3 S hS
    let P:=OddAbsorberResidual.remainingPairs top x y
    have he : Even P.card := by
      change Even (OddAbsorberResidual.remainingPairs top x y).card
      rw [hpc]
      obtain ⟨n,hn⟩:=ho
      exact ⟨n-1,by omega⟩
    obtain ⟨F⟩:=active_family P S hbal he r hbudget
    let G : Family k S (OddLocalDecomposition.dirSet6 top x y p) 1 := ofData
      (oddData S top x y hxy hyt p hp m hm hR hc hE) (by
        intro δ _
        exact (card_le_univ _).trans (by decide))
    have hd : Disjoint (poolDir P) (OddLocalDecomposition.dirSet6 top x y p) := by
      rw [hDir]
      exact disjoint_compl_left
    have hcover : poolDir P∪OddLocalDecomposition.dirSet6 top x y p=univ := by
      rw [hDir]
      change (OddLocalDecomposition.dirSet6 top x y p)ᶜ ∪ OddLocalDecomposition.dirSet6 top x y p=univ
      rw [union_comm];exact union_compl _
    exact ⟨widen (combine F G hd) hcover (by omega)⟩

#print axioms combine
#print axioms active_family
#print axioms full_family
end SparseBlockFamily
