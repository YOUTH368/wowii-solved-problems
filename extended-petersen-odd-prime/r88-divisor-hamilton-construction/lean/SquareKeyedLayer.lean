/- SPDX-License-Identifier: MIT -/
import CompositeDivisorPair
import TotientKeyedLayer

namespace SquareKeyedLayer
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeKeyedLayer CompositeUnitNormalize CompositeOneUnitKeyed CompositeDivisorPair
abbrev V (k : ℕ) := ZMod (4*k+1)

theorem keyed_pair_from_decomposition {k a b : ℕ} (hk : 0<k) (key : ℕ → V k)
    (ha : a ∈ Icc 1 (2*k)) (hb : b ∈ Icc 1 (2*k)) (hab : a≠b)
    (hpair : PairDecomp k (a:V k) (b:V k)) : KeyedLayer k {a,b} key := by
  have ha' : (a:V k) ∈ positiveLengths (4*k+1) :=
    lengths_subset (X:={a}) (singleton_subset_iff.mpr ha) (mem_image.mpr ⟨a,mem_singleton_self _,rfl⟩)
  have hb' : (b:V k) ∈ positiveLengths (4*k+1) :=
    lengths_subset (X:={b}) (singleton_subset_iff.mpr hb) (mem_image.mpr ⟨b,mem_singleton_self _,rfl⟩)
  have hab' : (a:V k)≠b := fun h => hab (cast_injOn (k:=k) ha hb h)
  obtain ⟨cₐ,cᵦ,hca,hcb,hdis,hcov,hka,hkb⟩ := pair_cycles_keyed_of_decomposition k hk
    (a:V k) (b:V k) (key a) (key b) ha' hb' hab'
    hpair
  let c := fun z => if z=a then cₐ else cᵦ
  refine ⟨c,?_,?_,?_,?_⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · simpa only [c,if_pos rfl] using hca
    · simpa [c,hab.symm] using hcb
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · simpa [c] using hka
    · simpa [c,hab.symm] using hkb
  · intro z hz w hw hne
    simp only [mem_insert,mem_singleton] at hz hw
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl
    · exact (hne rfl).elim
    · simpa [c,hab.symm] using hdis
    · simpa [c,hab.symm] using hdis.symm
    · exact (hne rfl).elim
  · intro e
    change e∈edgeCover (lengths k {a,b}) ↔ _
    rw [show lengths k {a,b}={(a:V k),(b:V k)} by simp [lengths],← hcov]
    simp only [mem_union,mem_insert,mem_singleton]
    constructor
    · rintro (h|h)
      · exact ⟨a,Or.inl rfl,by simpa [c] using h⟩
      · exact ⟨b,Or.inr rfl,by simpa [c,hab.symm] using h⟩
    · rintro ⟨z,(rfl|rfl),hz⟩
      · exact Or.inl (by simpa [c] using hz)
      · exact Or.inr (by simpa [c,hab.symm] using hz)

/-- For a prime-square modulus, every nonunit positive folded length is
p times a nonzero unit strictly smaller than p. -/
theorem square_nonunit_factor (k p a : ℕ) (hn : 4*k+1=p*p) (hp : p.Prime)
    (ha : a∈Icc 1 (2*k)) (hnu : ¬ (4*k+1).Coprime a) :
    a=p*(a/p) ∧ 0<a/p ∧ a/p<p ∧ (4*k+1).Coprime (a/p) := by
  have hpn : ¬p.Coprime a := by
    rw [hn,←Nat.pow_two,Nat.coprime_pow_left_iff (by decide : 0<2)] at hnu
    exact hnu
  have hd := hp.dvd_iff_not_coprime.mpr hpn
  have he : a=p*(a/p) := (Nat.mul_div_cancel' hd).symm
  have ha' := mem_Icc.mp ha
  have hpos : 0<a/p := by
    by_cases hz : a/p=0
    · rw [hz,mul_zero] at he
      omega
    · exact Nat.pos_of_ne_zero hz
  have hlt : a/p<p := by
    apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
    omega
  have hunit : ¬p∣a/p := fun h => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hpos h)
  refine ⟨he,hpos,hlt,?_⟩
  rw [hn,←Nat.pow_two,Nat.coprime_pow_left_iff (by decide : 0<2)]
  exact hp.coprime_iff_not_dvd.mpr hunit

/-- The actual pair of a nonunit and its quotient by p has an unconditional
Hamilton decomposition, by the closed-form divisor snake and unit scaling. -/
theorem square_nonunit_pair (k p a : ℕ) (hk : 0<k)
    (hn : 4*k+1=p*p) (hp : p.Prime) (hp3 : 3≤p)
    (ha : a∈Icc 1 (2*k)) (hnu : ¬ (4*k+1).Coprime a)
    (hb : a/p∈Icc 1 (2*k)) (key : ℕ → V k) :
    KeyedLayer k {a,a/p} key := by
  obtain ⟨he,_,_,hunit⟩ := square_nonunit_factor k p a hn hp ha hnu
  have hab : a≠a/p := fun h => hnu (h ▸ hunit)
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime (a/p) (4*k+1)).mpr hunit.symm
  have h := pair_mulUnit u (divisor_pair_decomposition_auto k p p hn hp3 hp3)
  rw [one_mul,hu] at h
  rw [←Nat.cast_mul,←he] at h
  exact keyed_pair_from_decomposition hk key ha hb hab h

/-- If a prime-square layer is closed under taking a/p for its nonunits,
pair each nonunit to that quotient and leave the other units as individual
Hamilton cycles. All cycles have the prescribed keys; no BFM hypothesis. -/
theorem keyed_layer_square_closed (k p : ℕ) (hk : 0<k)
    (hn : 4*k+1=p*p) (hp : p.Prime) (hp3 : 3≤p)
    (X : Finset ℕ) (hX : X⊆Icc 1 (2*k))
    (hclosed : ∀ a∈X, ¬(4*k+1).Coprime a → a/p∈X)
    (key : ℕ → V k) : KeyedLayer k X key := by
  classical
  let N := X.filter (fun a => ¬(4*k+1).Coprime a)
  let D := fun a : ℕ => ({a,a/p}:Finset ℕ)
  have hnX : N⊆X := filter_subset _ _
  have hnunit (a : ℕ) (ha : a∈N) : ¬(4*k+1).Coprime a := (mem_filter.mp ha).2
  have hq (a : ℕ) (ha : a∈N) : a/p∈X := hclosed a (hnX ha) (hnunit a ha)
  have hF (a : ℕ) (ha : a∈N) := square_nonunit_factor k p a hn hp (hX (hnX ha)) (hnunit a ha)
  have hDx : ∀ a∈N, D a⊆X := by
    intro a ha z hz
    simp only [D,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hnX ha
    · exact hq a ha
  have hdd : ∀ a∈N, ∀ b∈N, a≠b → Disjoint (D a) (D b) := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro z hz hz'
    simp only [D,mem_insert,mem_singleton] at hz hz'
    rcases hz with hz|hz <;> rcases hz' with hz'|hz'
    · exact hab (hz.symm.trans hz')
    · exact hnunit a ha ((hz.symm.trans hz') ▸ (hF b hb).2.2.2)
    · exact hnunit b hb ((hz'.symm.trans hz) ▸ (hF a ha).2.2.2)
    · apply hab
      rw [(hF a ha).1,(hF b hb).1,hz.symm.trans hz']
  have hY := keyed_biUnion N D key
    (fun a ha => (hDx a ha).trans hX) hdd
    (fun a ha => square_nonunit_pair k p a hk hn hp hp3 (hX (hnX ha))
      (hnunit a ha) (hX (hq a ha)) key)
  let Y := N.biUnion D
  have hYX : Y⊆X := by
    intro a ha
    obtain ⟨b,hb,ha⟩ := mem_biUnion.mp ha
    exact hDx b hb ha
  let Z := X\Y
  have hZunit (a : ℕ) (ha : a∈Z) : (4*k+1).Coprime a := by
    by_contra h
    obtain ⟨haX,haY⟩ := mem_sdiff.mp ha
    have haN : a∈N := mem_filter.mpr ⟨haX,h⟩
    exact haY (mem_biUnion.mpr ⟨a,haN,mem_insert_self _ _⟩)
  have hz := keyed_biUnion Z (fun a => {a}) key
    (fun a ha=>singleton_subset_iff.mpr (hX (mem_sdiff.mp ha).1))
    (fun a _ b _ hne=>by simp [hne])
    (fun a ha=>keyed_singleton key (hX (mem_sdiff.mp ha).1) (hZunit a ha))
  have hZcover : Z.biUnion (fun a => {a})=Z := by ext a; simp
  rw [hZcover] at hz
  have hdis : Disjoint Y Z := disjoint_sdiff
  have hU := keyed_union key (hYX.trans hX) (sdiff_subset.trans hX) hdis hY hz
  have hcover : Y∪Z=X := by rw [union_comm,show Z=X\Y from rfl,sdiff_union_of_subset hYX]
  rwa [hcover] at hU

#print axioms keyed_pair_from_decomposition
#print axioms square_nonunit_factor
#print axioms square_nonunit_pair
#print axioms keyed_layer_square_closed
end SquareKeyedLayer
