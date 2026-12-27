/- SPDX-License-Identifier: MIT -/
import MatchedKeyedLayer
import CompositeFourPrimeEPG

namespace MatchedRainbowEPG
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral OddEPG CompositePairCycles CompositeKeyedLayer CompositeFourPrimeEPG SquareKeyedLayer MatchedKeyedLayer CompositeUnitNormalize
abbrev V (k : ℕ) := ZMod (4*k+1)

theorem keyed_slot_layer_matching (k : ℕ) (hk : 0<k) (P : ℕ → ℕ)
    (d x : Fin k → V k) (hi : Function.Injective d)
    (hm : ∀ i, d i∈positiveLengths (4*k+1))
    (hclosed : ∀ i, ¬ (4*k+1).Coprime (d i).val → ∃ j, (d j).val=P (d i).val)
    (hunit : ∀ a∈Icc 1 (2*k), ¬(4*k+1).Coprime a → (4*k+1).Coprime (P a))
    (hinj : ∀ a∈Icc 1 (2*k), ∀ b∈Icc 1 (2*k), ¬(4*k+1).Coprime a → ¬(4*k+1).Coprime b → P a=P b → a=b)
    (hpair : ∀ a∈Icc 1 (2*k), ¬(4*k+1).Coprime a → PairDecomp k (a:V k) (P a:V k)) :
    ∃ c : Fin k → V k → V k,
      (∀ i, Function.Bijective (c i)) ∧
      (∀ i, orbitEdge (d i) (x i)∈cyclicOrderCover (c i)) ∧
      (slotCyclesAll k c).Nodup ∧
      (slotCyclesAll k c).toFinset=edgeCover (slotLengthSet d) := by
  classical
  let X := (univ : Finset (Fin k)).image (fun i=>(d i).val)
  have hX : X⊆Icc 1 (2*k) := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨h₀,h₁⟩ := (mem_positiveLengths_iff (d i)).mp (hm i)
    apply mem_Icc.mpr
    omega
  have hit : Function.Injective (fun i => (d i).val) := (ZMod.val_injective (4*k+1)).comp hi
  let key := fun a : ℕ => if h : ∃ i : Fin k, (d i).val=a then x (Classical.choose h) else 0
  have hkDef (i : Fin k) : key (d i).val=x i := by
    have h : ∃ j : Fin k,(d j).val=(d i).val := ⟨i,rfl⟩
    simp only [key,dif_pos h]
    congr 1
    exact hit (Classical.choose_spec h)
  have hclosedX : ∀ a∈X, ¬ (4*k+1).Coprime a → P a∈X := by
    intro a ha hnu
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj⟩ := hclosed i hnu
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  obtain ⟨cN,hBij,hKey,hDis,hCover⟩ := keyed_layer_matching k hk X hX P hclosedX
    (fun a ha => hunit a (hX ha))
    (fun a ha b hb => hinj a (hX ha) b (hX hb))
    (fun a ha => hpair a (hX ha)) key
  let c := fun i : Fin k => cN (d i).val
  have hmem (i : Fin k) : (d i).val∈X := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hc (i : Fin k) : Function.Bijective (c i) := hBij _ (hmem i)
  have hkey (i : Fin k) : orbitEdge (d i) (x i)∈cyclicOrderCover (c i) := by
    have h := hKey _ (hmem i)
    rw [ZMod.natCast_zmod_val,hkDef] at h
    exact h
  have hcovEq : lengths k X=slotLengthSet d := by
    ext z
    simp only [lengths,X,slotLengthSet,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨a,⟨i,rfl⟩,h⟩
      exact ⟨i,by simpa only [ZMod.natCast_zmod_val] using h⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(d i).val,⟨i,rfl⟩,ZMod.natCast_zmod_val _⟩
  refine ⟨c,hc,hkey,?_,?_⟩
  · unfold slotCyclesAll
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => cyclicOrderEdges_nodup (c i) (hc i).injective (by omega : 2≤4*k),?_⟩
    apply (List.nodup_finRange k).imp_of_mem
    intro i j _ _ hij
    change (unorderedList (cyclicOrderEdges (c i))).Disjoint (unorderedList (cyclicOrderEdges (c j)))
    rw [List.disjoint_left]
    intro z hz hz'
    have hi : z∈cyclicOrderCover (c i) := by rw [←cyclicOrderEdges_cover]; exact List.mem_toFinset.mpr hz
    have hj : z∈cyclicOrderCover (c j) := by rw [←cyclicOrderEdges_cover]; exact List.mem_toFinset.mpr hz'
    exact disjoint_left.mp (hDis (d i).val (hmem i) (d j).val (hmem j) (fun h => hij (hit h))) hi hj
  · ext z
    simp only [slotCyclesAll,List.mem_toFinset,List.mem_flatMap,List.mem_finRange,true_and]
    rw [←hcovEq,←show edgeSetOf k X=edgeCover (lengths k X) from rfl,hCover]
    constructor
    · rintro ⟨i,hi'⟩
      refine ⟨(d i).val,hmem i,?_⟩
      change z∈cyclicOrderCover (c i)
      rw [←cyclicOrderEdges_cover]
      exact List.mem_toFinset.mpr hi'
    · rintro ⟨a,ha,he⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact ⟨i,List.mem_toFinset.mp (by rw [cyclicOrderEdges_cover]; exact he)⟩

/-- Actual rainbow graph assembly with a same-layer injective nonunit-to-unit matching and concrete Hamilton pair decompositions. -/
theorem matched_rainbow_factors (k : ℕ) (hk : 0<k) (P : ℕ → ℕ)
    (d : Bool → Fin k → V k)
    (hclosed : ∀ b i, ¬ (4*k+1).Coprime (d b i).val → ∃ j, (d b j).val=P (d b i).val)
    (hunit : ∀ a∈Icc 1 (2*k), ¬(4*k+1).Coprime a → (4*k+1).Coprime (P a))
    (hinj : ∀ a∈Icc 1 (2*k), ∀ b∈Icc 1 (2*k), ¬(4*k+1).Coprime a → ¬(4*k+1).Coprime b → P a=P b → a=b)
    (hpair : ∀ a∈Icc 1 (2*k), ¬(4*k+1).Coprime a → PairDecomp k (a:V k) (P a:V k))
    (hi : Function.Injective (fun p : Bool × Fin k => d p.1 p.2))
    (hmem : ∀ b i, d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1), ∃ b i,d b i=x)
    (f : Fin (2*k) → V k) (hf : Function.Injective f)
    (hkey : ∀ b i, s((pairForSide f b i).1,(pairForSide f b i).2) ∈ edgeOrbit (d b i)) :
    HasFactors (extendedPetersen (slotLengthSet (d false))) (2*k+1) := by
  classical
  let R := slotLengthSet (d false)
  have hR : R⊆positiveLengths (4*k+1) := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hmem false i
  have hComplement : slotLengthSet (d true)=positiveLengths (4*k+1)\R := by
    ext a
    simp only [R,slotLengthSet,mem_sdiff,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨hmem true i,?_⟩
      rintro ⟨j,hj⟩
      exact Bool.false_ne_true (congrArg Prod.fst (hi (a₁:=(false,j)) (a₂:=(true,i)) hj))
    · rintro ⟨ha,hn⟩
      obtain ⟨b,i,he⟩ := honto a ha
      cases b
      · exact False.elim (hn ⟨i,he⟩)
      · exact ⟨i,he⟩
  have hSide (b : Bool) : slotLengthSet (d b)=sideLengths R b := by cases b; rfl; exact hComplement
  let x := fun b i => (orientPair (d b i) (pairForSide f b i)).1
  have allLayers (b : Bool) := keyed_slot_layer_matching k hk P (d b) (x b)
    (fun i j he => congrArg Prod.snd (hi (a₁:=(b,i)) (a₂:=(b,j)) he))
    (hmem b) (hclosed b) hunit hinj hpair
  choose c hc hkMem hnd hcov using allLayers
  have hkey' (b i) : s((orientPair (d b i) (pairForSide f b i)).1,
      (orientPair (d b i) (pairForSide f b i)).2)∈cyclicOrderCover (c b i) := by
    rw [orientPair_difference _ _ (hkey b i)]
    exact hkMem b i
  exact composite_cyclicHamilton_factors k (by omega) R hR d f hf c hc hkey'
    (fun b => hnd b) (fun b => (hcov b).trans (congrArg edgeCover (hSide b)))

theorem matched_rainbow_chromaticIndex (k : ℕ) (hk : 0<k) (P : ℕ → ℕ)
    (d : Bool → Fin k → V k)
    (hclosed : ∀ b i, ¬ (4*k+1).Coprime (d b i).val → ∃ j, (d b j).val=P (d b i).val)
    (hunit : ∀ a∈Icc 1 (2*k), ¬(4*k+1).Coprime a → (4*k+1).Coprime (P a))
    (hinj : ∀ a∈Icc 1 (2*k), ∀ b∈Icc 1 (2*k), ¬(4*k+1).Coprime a → ¬(4*k+1).Coprime b → P a=P b → a=b)
    (hpair : ∀ a∈Icc 1 (2*k), ¬(4*k+1).Coprime a → PairDecomp k (a:V k) (P a:V k))
    (hi : Function.Injective (fun p : Bool × Fin k => d p.1 p.2))
    (hmem : ∀ b i, d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1), ∃ b i,d b i=x)
    (f : Fin (2*k) → V k) (hf : Function.Injective f)
    (hkey : ∀ b i, s((pairForSide f b i).1,(pairForSide f b i).2) ∈ edgeOrbit (d b i)) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (d false))) (2*k+1) := by
  classical
  exact hasFactors_chromaticIndex _ (matched_rainbow_factors k hk P d hclosed hunit hinj hpair hi hmem honto f hf hkey)

#print axioms keyed_slot_layer_matching
#print axioms matched_rainbow_factors
#print axioms matched_rainbow_chromaticIndex
end MatchedRainbowEPG
