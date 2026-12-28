/- SPDX-License-Identifier: MIT -/
import ThreeRectangleTransport
import ThreeMHighTotient
import EventualRainbowKey

namespace ThreeMAssembly
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG CompositeKeyedLayer
open ThreeRectangleTransport ThreeMBlocks ActualMatchingKey
abbrev V (k:ℕ) := ZMod (4*k+1)

/-- Convert actual marked-cycle witnesses to the literal layer interface. -/
theorem literal_triple {k a b c : ℕ} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (key:ℕ→V k)
    (h : KeyedTriple k (a:V k) (b:V k) (c:V k) (key a) (key b) (key c)) :
    KeyedLayer k {a,b,c} key := by
  obtain ⟨A,D,E,hA,hD,hE,hAD,hAE,hDE,hcov,hKa,hKb,hKc⟩:=h
  let F := fun t=>if t=a then A else if t=b then D else E
  refine ⟨F,?_,?_,?_,?_⟩
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · simpa [F] using hA
    · simpa [F,hab.symm] using hD
    · simpa [F,hac.symm,hbc.symm] using hE
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · simpa [F] using hKa
    · simpa [F,hab.symm] using hKb
    · simpa [F,hac.symm,hbc.symm] using hKc
  · intro s hs t ht hst
    simp only [mem_insert,mem_singleton] at hs ht
    rcases hs with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;>
      first | exact (hst rfl).elim | simpa [F,hab.symm,hac.symm,hbc.symm] using hAD |
        simpa [F,hab.symm,hac.symm,hbc.symm] using hAE |
        simpa [F,hab.symm,hac.symm,hbc.symm] using hDE |
        simpa [F,hab.symm,hac.symm,hbc.symm] using hAD.symm |
        simpa [F,hab.symm,hac.symm,hbc.symm] using hAE.symm |
        simpa [F,hab.symm,hac.symm,hbc.symm] using hDE.symm
  · intro e
    change e∈edgeCover (lengths k {a,b,c}) ↔ _
    rw [show lengths k {a,b,c}={(a:V k),(b:V k),(c:V k)} by simp [lengths],←hcov]
    simp only [mem_insert,mem_singleton,mem_union]
    constructor
    · rintro ((h|h)|h)
      · exact ⟨a,Or.inl rfl,by simpa [F] using h⟩
      · exact ⟨b,Or.inr (Or.inl rfl),by simpa [F,hab.symm] using h⟩
      · exact ⟨c,Or.inr (Or.inr rfl),by simpa [F,hac.symm,hbc.symm] using h⟩
    · rintro ⟨t,(rfl|rfl|rfl),h⟩
      · exact Or.inl (Or.inl (by simpa [F] using h))
      · exact Or.inl (Or.inr (by simpa [F,hab.symm] using h))
      · exact Or.inr (by simpa [F,hac.symm,hbc.symm] using h)


/-- The literal folded integer represents the residue or its negative. -/
theorem fold_cast (k x : ℕ) :
    (ThreeMBlocks.fold (4*k+1) x : V k)=(x:V k) ∨
    (ThreeMBlocks.fold (4*k+1) x : V k)=-(x:V k) := by
  have hlt : x%(4*k+1)<4*k+1 := Nat.mod_lt _ (by omega)
  unfold ThreeMBlocks.fold
  by_cases h : x%(4*k+1)≤4*k+1-x%(4*k+1)
  · left
    rw [min_eq_left h,ZMod.natCast_mod]
  · right
    rw [min_eq_right (by omega),Nat.cast_sub (by omega : x%(4*k+1)≤4*k+1),
      ZMod.natCast_self,zero_sub,ZMod.natCast_mod]

/-- Actual unit rescaling and sign folding of an arbitrary normalized
three-direction marked-cycle construction. -/
theorem folded_unit_triple (k u d e : ℕ) (hu : (4*k+1).Coprime u)
    (h : ∀ x y z : V k,KeyedTriple k 1 (d:V k) (e:V k) x y z)
    (x y z : V k) :
    KeyedTriple k (u:V k) (ThreeMBlocks.fold (4*k+1) (u*d):V k)
      (ThreeMBlocks.fold (4*k+1) (u*e):V k) x y z := by
  have hu' : IsUnit (u:V k) := (ZMod.isUnit_iff_coprime u _).mpr hu.symm
  obtain ⟨v,hv⟩:=hu'
  have hs (p q r :V k) : KeyedTriple k (u:V k) ((u*d:ℕ):V k)
      ((u*e:ℕ):V k) p q r := by
    have hh := triple_scale k v 1 d e (p*(↑v⁻¹:V k)) (q*(↑v⁻¹:V k))
      (r*(↑v⁻¹:V k)) (h _ _ _)
    rw [Nat.cast_mul,Nat.cast_mul,←hv,mul_comm (v:V k) (d:V k),mul_comm (v:V k) (e:V k)]
    simpa [mul_assoc] using hh
  rcases fold_cast k (u*d) with hb|hb <;> rcases fold_cast k (u*e) with hc|hc
  · rw [hb,hc]
    exact hs x y z
  · rw [hb,hc]
    apply triple_neg_third
    simpa [sub_eq_add_neg] using hs x y (z-((u*e:ℕ):V k))
  · rw [hb,hc]
    apply triple_neg_second
    simpa [sub_eq_add_neg] using hs x (y-((u*d:ℕ):V k)) z
  · rw [hb,hc]
    apply triple_neg_second
    apply triple_neg_third
    simpa [sub_eq_add_neg] using hs x (y-((u*d:ℕ):V k)) (z-((u*e:ℕ):V k))

/-- The exact equal-gcd local theorem required by the arithmetic blocks.
The hypothesis is on actual Hamilton witnesses, not only scalar data. -/
def EqualGcdWitness (k : ℕ) : Prop :=
    ∀ a b c d:ℕ,a∈Icc 1 (2*k)→b∈Icc 1 (2*k)→c∈Icc 1 (2*k)→
      a≠b→a≠c→b≠c→(4*k+1).gcd b=d→(4*k+1).gcd c=d→
      a.Coprime d→∀ x y z:V k,
        KeyedTriple k (a:V k) (b:V k) (c:V k) x y z

/-- Normalized divisor triple witness required by cross-class packets.
These conditions are simultaneously supplied by the finite arithmetic
partition. -/
def UnequalWitness (k : ℕ) : Prop :=
    ∀ d e:ℕ,3≤d→3≤e→Odd d→Odd e→d≠e→d∣4*k+1→e∣4*k+1→
      3*d+3*e-2<4*k+1→4*(d+e-2)<4*k+1→∀ x y z:V k,
      KeyedTriple k 1 (d:V k) (e:V k) x y z

/-- Exact finite GoodBlock witnesses transfer to the graph-local interface.
Neither local witness hypothesis is discharged here. -/
theorem good_block_keyed {k:ℕ} (hk:0<k) (hE:EqualGcdWitness k)
    (hU:UnequalWitness k) {D:Finset ℕ} (hs:D⊆Icc 1 (2*k))
    (hD:GoodBlock (4*k+1) D) (key:ℕ→V k) : KeyedLayer k D key := by
  rcases hD with ⟨u,rfl,hu⟩|⟨a,b,hab,rfl,hg⟩|
      ⟨u,a,b,d,hua,hub,hab,rfl,hga,hgb,hcop⟩|
      ⟨u,a,b,d,e,hua,hub,hab,rfl,hunit,hd,he,hdo,heo,hne,hdivd,hdive,ha,hb,hW,hM⟩
  · exact keyed_singleton key (hs (by simp)) hu
  · exact keyed_pair hk (CompositeOddBFMActual.bfm_actual k hk) key
      (hs (by simp)) (hs (by simp)) hab hg
  · exact literal_triple hua hub hab key
      (hE u a b d (hs (by simp)) (hs (by simp)) (hs (by simp))
        hua hub hab hga hgb hcop _ _ _)
  · apply literal_triple hua hub hab key
    have h := folded_unit_triple k u d e hunit
      (hU d e hd he hdo heo hne hdivd hdive hW hM) (key u) (key a) (key b)
    rwa [←ha,←hb] at h

/-- Lift the arithmetic partition itself; no key premise at the layer level. -/
theorem actual_layer_of_arithmetic {k:ℕ} (hk:0<k) (hE:EqualGcdWitness k)
    (hU:UnequalWitness k) {X:Finset ℕ} (hX:X⊆Icc 1 (2*k))
    (hP:ThreeMBlocks.Partition (4*k+1) X) (key:ℕ→V k) : KeyedLayer k X key := by
  obtain ⟨I,he,hI,hd⟩:=hP
  rw [←he]
  have hs (D:Finset ℕ) (hD:D∈I) : D⊆Icc 1 (2*k) := by
    intro x hx
    apply hX
    rw [←he]
    exact mem_biUnion.mpr ⟨D,hD,hx⟩
  exact keyed_biUnion I id key hs hd (fun D hD=>good_block_keyed hk hE hU (hs D hD) (hI D hD) key)

/-- R121 gives a uniform eventual key independently of the modulus;
this endpoint is deliberately conditional on both original local witness
theorems and the universal arithmetic partition. -/
theorem eventual_class1_of_arithmetic :
    ∃ N:ℕ,∀ k:ℕ,N≤4*k+1→EqualGcdWitness k→UnequalWitness k→
      (∀ X⊆Icc 1 (2*k),X.card=k→ThreeMBlocks.Partition (4*k+1) X)→
      ∀ R:Finset (V k),R⊆positiveLengths (4*k+1)→R.card=k→
      HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=EventualRainbowKey.eventual_literal_keys
  refine ⟨max N 5,?_⟩
  intro k hk hE hU hP R hR hc
  have hk0 : 0<k := by have :=(le_max_right N 5).trans hk;omega
  obtain ⟨K⟩:=hN k ((le_max_left _ _).trans hk) R hR hc
  apply class1_of_allKeyed hk0 K
  intro X hX hx key
  exact actual_layer_of_arithmetic hk0 hE hU hX (hP X hX hx) key


/-- For every modulus satisfying the exact finite criterion, the arithmetic
partition is supplied by the proved allocation theorem. Only the two
actual local marked-cycle witness theorems remain as premises. -/
theorem keyed_high_totient_layer {m k:ℕ} (hk:0 < k) (ho:Odd m) (hm:1 < m)
    (h3:¬ 3 ∣ m) (hn:3*m=4*k+1) (hF:4*m < 5*m.totient)
    (hQ:4*m+2*ThreeMSelected.Q m ≤ 5*m.totient+2)
    (hE:EqualGcdWitness k) (hU:UnequalWitness k)
    (X:Finset ℕ) (hX:X⊆Icc 1 (2*k)) (hc:X.card=k)
    (key:ℕ → V k) : KeyedLayer k X key := by
  have he : ThreeMClassCount.host (ThreeMInventory.n m)=Icc 1 (2*k) := by
    unfold ThreeMClassCount.host ThreeMInventory.n
    rw [hn,show (4*k+1)/2=2*k by omega]
  have hp := ThreeMPartition.keyed_partition X ho hm h3 hn hF hQ (he.symm ▸ hX) hc
  unfold ThreeMInventory.n at hp
  rw [hn] at hp
  exact actual_layer_of_arithmetic hk hE hU hX hp key

/-- Actual EPG result conditional only on the two local Hamilton witness
theorems. Arithmetic grouping and the eventual key are unconditional. -/
theorem eventual_three_m_class1 :
    ∃ N:ℕ,∀ m k:ℕ,N ≤ 4*k+1 → Odd m  →  1 < m  →  ¬ 3 ∣ m  →  3*m=4*k+1 → 
      4*m < 5*m.totient → 4*m+2*ThreeMSelected.Q m ≤ 5*m.totient+2 → 
      EqualGcdWitness k → UnequalWitness k → 
      ∀ R:Finset (V k),R⊆positiveLengths (4*k+1) → R.card=k → 
      HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=EventualRainbowKey.eventual_literal_keys
  refine ⟨max N 5,?_⟩
  intro m k hk ho hm h3 hn hF hQ hE hU R hR hc
  have hk0:0 < k := by have :=(le_max_right N 5).trans hk;omega
  obtain ⟨K⟩ := hN k ((le_max_left _ _).trans hk) R hR hc
  exact class1_of_allKeyed hk0 K
    (fun X hX hx key=>keyed_high_totient_layer hk0 ho hm h3 hn hF hQ hE hU X hX hx key)

theorem eventual_five_sixths_class1 :
    ∃ N:ℕ,∀ m k:ℕ,N ≤ 4*k+1 → Odd m  →  1 < m  →  ¬ 3 ∣ m  →  3*m=4*k+1 → 
      5*m ≤ 6*m.totient → EqualGcdWitness k → UnequalWitness k → 
      ∀ R:Finset (V k),R⊆positiveLengths (4*k+1) → R.card=k → 
      HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=eventual_three_m_class1
  refine ⟨N,?_⟩
  intro m k hk ho hm h3 hn ht hE hU R hR hc
  obtain ⟨hF,hQ⟩:=ThreeMHighTotient.high_totient_arithmetic ho hm ht
  exact hN m k hk ho hm h3 hn hF hQ hE hU R hR hc

#print axioms literal_triple
#print axioms fold_cast
#print axioms folded_unit_triple
#print axioms good_block_keyed
#print axioms actual_layer_of_arithmetic
#print axioms eventual_class1_of_arithmetic
#print axioms keyed_high_totient_layer
#print axioms eventual_three_m_class1
#print axioms eventual_five_sixths_class1
end ThreeMAssembly
