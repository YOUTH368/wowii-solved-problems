/- SPDX-License-Identifier: MIT -/
import CompositeWholeBlockRanks
import CompositeIsolatedRankLayers
import CompositeAbstractKeyedEPG

namespace CompositeWholeBlockKeyedLayer
open Finset EPGGraph EPGOrbit EPGHole EPGGeneral OddEPG
open CompositeWholeBlockRanks CompositeIsolatedRankLayers CompositeKeyedLayer CompositePairCycles
open CompositeAbstractKeyedEPG
abbrev V (k : ℕ) := ZMod (4*k+1)

theorem switched_block_gcd (k : ℕ) (T : Finset ℕ) (hT : T⊆range (k/16))
    (b : Bool) (j : ℕ) (hj : j<k/2) :
    (4*k+1).gcd ((switchedLength (blockSwitch k T) b (k-2*j-1)).gcd
      (switchedLength (blockSwitch k T) b (k-2*j)))=1 := by
  have h1 := blockSwitch_whole k T hT j (k-2*j-1) hj (by simp [rankBlock])
  have h2 := blockSwitch_whole k T hT j (k-2*j) hj (by simp [rankBlock])
  by_cases h : j∈T
  · have ha := h1.mpr h
    have hb := h2.mpr h
    cases b
    · simpa [switchedLength,ha,hb] using whole_block_coprime k j 0 hj (by decide)
    · simpa [switchedLength,ha,hb] using whole_block_coprime k j 1 hj (by decide)
  · have ha : k-2*j-1∉blockSwitch k T := h ∘ h1.mp
    have hb : k-2*j∉blockSwitch k T := h ∘ h2.mp
    cases b
    · simpa [switchedLength,ha,hb] using whole_block_coprime k j 1 hj (by decide)
    · simpa [switchedLength,ha,hb] using whole_block_coprime k j 0 hj (by decide)

theorem whole_keyed_block (k : ℕ) (hk : 0<k) (bfm : BFMAt k)
    (T : Finset ℕ) (hT : T⊆range (k/16)) (b : Bool) (key : ℕ→V k)
    (j : ℕ) (hj : j<k/2) :
    KeyedLayer k ((rankBlock k j).image (switchedLength (blockSwitch k T) b)) key := by
  let a := k-2*j-1
  let c := k-2*j
  let f := switchedLength (blockSwitch k T) b
  have ha : a∈Icc 1 k := mem_Icc.mpr ⟨by dsimp [a]; omega,by dsimp [a]; omega⟩
  have hc : c∈Icc 1 k := mem_Icc.mpr ⟨by dsimp [c]; omega,by dsimp [c]; omega⟩
  have hab : a≠c := by dsimp [a,c]; omega
  have hne : f a≠f c := fun h=>hab (switched_inj _ _ (mem_Icc.mp ha).1 (mem_Icc.mp hc).1 h)
  rw [show rankBlock k j={a,c} from rfl,show ({a,c}:Finset ℕ).image f={f a,f c} by simp]
  exact keyed_pair hk bfm key (switched_mem k _ b a ha) (switched_mem k _ b c hc) hne
      (switched_block_gcd k T hT b j hj)

theorem whole_keyed_layer (k : ℕ) (hk : 0<k) (bfm : BFMAt k)
    (T : Finset ℕ) (hT : T⊆range (k/16)) (b : Bool) (key : ℕ→V k) :
    KeyedLayer k ((Icc 1 k).image (switchedLength (blockSwitch k T) b)) key := by
  let f := switchedLength (blockSwitch k T) b
  let B := fun j=> (rankBlock k j).image f
  have hsub (j : ℕ) (hj : j∈range (k/2)) : rankBlock k j⊆Icc 1 k := by
    intro i hi
    have hr := rankBlock_sound k j i (mem_range.mp hj) hi
    exact mem_Icc.mpr ⟨by omega,hr.2.1⟩
  have hmain := keyed_biUnion (range (k/2)) B key
    (fun j hj=>by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact switched_mem k _ b i (hsub j hj hi))
    (fun i hi j hj hne=>switched_disjoint k _ b _ _ (hsub i hi) (hsub j hj)
       (rankBlock_disjoint k i j (mem_range.mp hi) (mem_range.mp hj) hne))
    (fun j hj=>whole_keyed_block k hk bfm T hT b key j (mem_range.mp hj))
  have hcover : (range (k/2)).biUnion B=(Icc (k%2+1) k).image f := by
    ext a
    constructor
    · intro ha
      obtain ⟨j,hj,haj⟩ := mem_biUnion.mp ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp haj
      have hs := rankBlock_sound k j i (mem_range.mp hj) hi
      exact mem_image.mpr ⟨i,mem_Icc.mpr ⟨by omega,hs.2.1⟩,rfl⟩
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      obtain ⟨j,hj,hij⟩ := (rankBlock_covers k i).mpr ⟨by omega,hu⟩
      exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_image.mpr ⟨i,hij,rfl⟩⟩
  rw [hcover] at hmain
  by_cases he : k%2=0
  · rwa [he,zero_add] at hmain
  · have ho : k%2=1 := by omega
    rw [ho] at hmain
    have h1 : 1∉blockSwitch k T := by
      intro h
      obtain ⟨j,hj,hij⟩ := mem_biUnion.mp h
      have hs := rankBlock_sound k j 1 (by have := mem_range.mp (hT hj); omega) hij
      omega
    have hu : (4*k+1).Coprime (f 1) := by
      cases b
      · simp [f,switchedLength,h1]
      · have htwo : (4*k+1).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
        simpa [f,switchedLength,h1] using htwo
    have hfirst : KeyedLayer k (({1}:Finset ℕ).image f) key := by
      rw [image_singleton]
      exact keyed_singleton key (switched_mem k _ b 1 (mem_Icc.mpr ⟨by omega,by omega⟩)) hu
    have h1sub : ({1}:Finset ℕ)⊆Icc 1 k := singleton_subset_iff.mpr (mem_Icc.mpr ⟨by omega,by omega⟩)
    have h2sub : Icc (1+1) k⊆Icc 1 k := by intro i hi; have := mem_Icc.mp hi; exact mem_Icc.mpr ⟨by omega,by omega⟩
    have hd : Disjoint ({1}:Finset ℕ) (Icc (1+1) k) := by
      apply disjoint_left.mpr
      intro i hi hj
      have he := mem_singleton.mp hi
      have hh := mem_Icc.mp hj
      omega
    have hcov : ({1}:Finset ℕ)∪Icc (1+1) k=Icc 1 k := by
      ext i
      simp only [mem_union,mem_singleton,mem_Icc]
      omega
    rw [←hcov,image_union]
    apply keyed_union key _ _ (switched_disjoint k _ b _ _ h1sub h2sub hd) hfirst hmain
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact switched_mem k _ b i (h1sub hi)
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact switched_mem k _ b i (h2sub hi)

/-- Conditional actual rainbow graph transfer for whole-block switches.
The BFM premise is the published connected 4-regular abelian Cayley
Hamilton decomposition theorem, not a Lean axiom. -/
theorem whole_rainbow_chromaticIndex (k : ℕ) (hk : 0<k) (bfm : BFMAt k)
    (T : Finset ℕ) (hT : T⊆range (k/16)) (d : Bool→Fin k→V k)
    (hL : ∀ b, ((univ : Finset (Fin k)).image (fun i=>(d b i).val)) =
      (Icc 1 k).image (switchedLength (blockSwitch k T) b))
    (hi : Function.Injective (fun p : Bool × Fin k => d p.1 p.2))
    (hmem : ∀ b i, d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1), ∃ b i,d b i=x)
    (f : Fin (2*k) → V k) (hf : Function.Injective f)
    (hkey : ∀ b i, s((pairForSide f b i).1,(pairForSide f b i).2)∈edgeOrbit (d b i)) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (d false))) (2*k+1) := by
  apply keyed_rainbow_chromaticIndex k hk d _ hi hmem honto f hf hkey
  intro b key
  rw [hL b]
  exact whole_keyed_layer k hk bfm T hT b key

#print axioms switched_block_gcd
#print axioms whole_keyed_block
#print axioms whole_keyed_layer
#print axioms whole_rainbow_chromaticIndex
end CompositeWholeBlockKeyedLayer
