/- SPDX-License-Identifier: MIT -/
import CompositeIsolatedReserve
import CompositeKeyedLayer

namespace CompositeIsolatedRankLayers
open Finset CompositeKeyedLayer CompositePairCycles CompositeIsolatedReserve
abbrev V (k : ℕ) := ZMod (4*k+1)

def switchedLength (T : Finset ℕ) (b : Bool) (i : ℕ) : ℕ :=
    if b != decide (i∈T) then 2*i else 2*i-1

theorem switched_bounds (T : Finset ℕ) (b : Bool) (i : ℕ) :
    2*i-1 ≤ switchedLength T b i ∧ switchedLength T b i ≤ 2*i := by
  unfold switchedLength
  split <;> omega

theorem switched_inj (T : Finset ℕ) (b : Bool) :
    Set.InjOn (switchedLength T b) (Set.Ici 1) := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  have h1 := switched_bounds T b i
  have h2 := switched_bounds T b j
  omega

theorem switched_mem (k : ℕ) (T : Finset ℕ) (b : Bool) (i : ℕ)
    (hi : i∈Icc 1 k) : switchedLength T b i∈Icc 1 (2*k) := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hi
  have hc := switched_bounds T b i
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem switched_disjoint (k : ℕ) (T : Finset ℕ) (b : Bool) (X Y : Finset ℕ)
    (hX : X⊆Icc 1 k) (hY : Y⊆Icc 1 k) (hd : Disjoint X Y) :
    Disjoint (X.image (switchedLength T b)) (Y.image (switchedLength T b)) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨i,hi,he⟩ := mem_image.mp ha
  obtain ⟨j,hj,hf⟩ := mem_image.mp hb
  have he' := switched_inj T b (show 1 ≤ i from (mem_Icc.mp (hX hi)).1)
    (show 1 ≤ j from (mem_Icc.mp (hY hj)).1) (he.trans hf.symm)
  exact disjoint_left.mp hd hi (he'.symm ▸ hj)

theorem switched_pair_gcd (k : ℕ) (T : Finset ℕ) (b : Bool) (i j : ℕ)
    (hi : 0 < i) (hij : i < j) (hgap : j ≤ i+2) (hit : i∉T) (hjt : j∉T) :
    (4*k+1).gcd ((switchedLength T b i).gcd (switchedLength T b j))=1 := by
  cases b
  · simpa [switchedLength,hit,hjt] using pair_folded_coprime k i j 1 hi hij hgap (by decide)
  · simpa [switchedLength,hit,hjt] using pair_folded_coprime k i j 0 hi hij hgap (by decide)

def pairRanks (P : List (ℕ×ℕ)) : Finset ℕ :=
    (P.flatMap (fun e=>[e.1,e.2])).toFinset

theorem keyed_rank_pairs (k : ℕ) (hk : 0<k) (bfm : BFMAt k)
    (T : Finset ℕ) (b : Bool) (P : List (ℕ×ℕ)) (key : ℕ→V k)
    (hN : (P.flatMap (fun e=>[e.1,e.2])).Nodup)
    (hsub : pairRanks P⊆Icc 1 k)
    (hT : Disjoint (pairRanks P) T)
    (hgap : ∀ e∈P,e.1<e.2 ∧ e.2≤e.1+2) :
    KeyedLayer k ((pairRanks P).image (switchedLength T b)) key := by
  induction P with
  | nil => simpa [pairRanks] using keyed_empty k key
  | cons e P ih =>
    let f := switchedLength T b
    have hEq : pairRanks (e::P)={e.1,e.2}∪pairRanks P := by simp [pairRanks,List.flatMap_cons]
    rw [hEq] at hsub hT ⊢
    have hE : ({e.1,e.2}:Finset ℕ)⊆Icc 1 k := (subset_union_left.trans hsub)
    have hP : pairRanks P⊆Icc 1 k := subset_union_right.trans hsub
    have hd : Disjoint ({e.1,e.2}:Finset ℕ) (pairRanks P) := by
      rw [List.flatMap_cons,List.nodup_append] at hN
      apply disjoint_left.mpr
      intro a ha hb
      exact hN.2.2 a (by simpa using ha) a (List.mem_toFinset.mp hb) rfl
    have hpN : (P.flatMap (fun e=>[e.1,e.2])).Nodup := by
      rw [List.flatMap_cons,List.nodup_append] at hN
      exact hN.2.1
    have hi := hE (mem_insert_self _ _)
    have hj := hE (mem_insert_of_mem (mem_singleton_self _))
    have hiT : e.1∉T := fun ht=>disjoint_left.mp hT (mem_union_left _ (mem_insert_self _ _)) ht
    have hjT : e.2∉T := fun ht=>disjoint_left.mp hT (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))) ht
    obtain ⟨hij,hg⟩ := hgap e (by simp)
    have hne : f e.1≠f e.2 := fun he=> (Nat.ne_of_lt hij) (switched_inj T b (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 he)
    have hpair : KeyedLayer k (({e.1,e.2}:Finset ℕ).image f) key := by
      rw [show ({e.1,e.2}:Finset ℕ).image f={f e.1,f e.2} by simp]
      exact keyed_pair hk bfm key (switched_mem k T b _ hi) (switched_mem k T b _ hj) hne
        (switched_pair_gcd k T b e.1 e.2 (by have := (mem_Icc.mp hi).1; omega) hij hg hiT hjT)
    have htail := ih hpN hP (Disjoint.mono_left subset_union_right hT) (fun e he=>hgap e (by simp [he]))
    rw [image_union]
    apply keyed_union key _ _ (switched_disjoint k T b _ _ hE hP hd) hpair htail
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact switched_mem k T b i (hE hi)
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact switched_mem k T b i (hP hi)

/-- Actual keyed layers for any switch subset of an isolated reserve,
conditional only on the published full BFM theorem. The reserved
lengths are unit singleton cycles, while other ranks are paired. -/
theorem isolated_keyed_layer (k : ℕ) (hk : 0<k) (bfm : BFMAt k)
    (U T : Finset ℕ) (hU : U⊆Icc 1 k) (hiso : ∀ i∈U,i+1∉U)
    (heven : (k-U.card)%2=0) (hunit : ∀ i∈U,(4*k+1).Coprime (2*i-1) ∧ (4*k+1).Coprime (2*i))
    (hT : T⊆U) (b : Bool) (key : ℕ→V k) :
    KeyedLayer k ((Icc 1 k).image (switchedLength T b)) key := by
  obtain ⟨P,hN,hmem,hgap⟩ := isolated_rank_pairing k U hU hiso heven
  have hP : pairRanks P=Icc 1 k\U := by
    ext i
    simp only [pairRanks,List.mem_toFinset,mem_sdiff]
    exact hmem i
  have htail := keyed_rank_pairs k hk bfm T b P key hN
    (by rw [hP]; exact sdiff_subset)
    (by rw [hP]; exact Disjoint.mono_right hT disjoint_sdiff.symm)
    hgap
  let f := switchedLength T b
  have hhead := keyed_biUnion U (fun i=>{f i}) key
    (fun i hi=>singleton_subset_iff.mpr (switched_mem k T b i (hU hi)))
    (fun i hi j hj hne=>by
      have hneq : f i≠f j := fun he=>hne (switched_inj T b (mem_Icc.mp (hU hi)).1 (mem_Icc.mp (hU hj)).1 he)
      simp [hneq])
    (fun i hi=>keyed_singleton key (switched_mem k T b i (hU hi)) (by
      unfold f switchedLength
      split
      · exact (hunit i hi).2
      · exact (hunit i hi).1))
  have he : U.biUnion (fun i=>{f i})=U.image f := by ext a; simp [eq_comm]
  rw [he] at hhead
  have hd : Disjoint (U.image f) ((pairRanks P).image f) :=
    switched_disjoint k T b U (pairRanks P) hU (by rw [hP]; exact sdiff_subset) (by rw [hP]; exact disjoint_sdiff)
  have hcov : U∪pairRanks P=Icc 1 k := by rw [hP,union_comm,sdiff_union_of_subset hU]
  rw [←hcov,image_union]
  apply keyed_union key _ _ hd hhead htail
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact switched_mem k T b i (hU hi)
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact switched_mem k T b i (by rw [hP] at hi; exact (mem_sdiff.mp hi).1)

#print axioms switched_bounds
#print axioms switched_inj
#print axioms switched_mem
#print axioms switched_disjoint
#print axioms switched_pair_gcd
#print axioms keyed_rank_pairs
#print axioms isolated_keyed_layer
end CompositeIsolatedRankLayers
