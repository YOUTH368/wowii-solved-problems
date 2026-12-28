/- SPDX-License-Identifier: MIT -/
import ThreeRectangleActual
import ThreeRectangleTransport
import ThreeRectangleNormalize

namespace ThreeRectangleGeneral
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeKeyedLayer
open ThreeRectangleTransport ThreeRectangleActual ThreeRectangleNormalize
abbrev V (k : ℕ) := ZMod (4*k+1)

theorem folded_keyed_triple (k B C : ℕ) (hgB : (4*k+1).gcd B=3)
    (hgC : (4*k+1).gcd C=3) (hC : 0<C) (hBC : C<B)
    (hfold : 2*B<4*k+1) (x y z : V k) :
    KeyedTriple k 1 (B:V k) (C:V k) x y z := by
  obtain ⟨q,b,hn,hB,hcopB⟩:=split_three (4*k+1) B hgB
  obtain ⟨r,c,hn',hC',hcopC⟩:=split_three (4*k+1) C hgC
  have hr : r=q := by omega
  subst r
  rw [hB,hC']
  exact normalized_rectangle_keyed k q b c hn (by omega) (by omega) (by omega) hcopB hcopC x y z

/-- The keyed triple theorem after arbitrary nonzero sign choices. -/
theorem unit_one_keyed_triple (k : ℕ) (hk : 1≤k) (b c : V k)
    (hgB : (4*k+1).gcd b.val=3) (hgC : (4*k+1).gcd c.val=3)
    (hne : b≠c) (hop : b≠-c) (x y z : V k) :
    KeyedTriple k 1 b c x y z := by
  obtain ⟨B,hB,hBf,hBg,hBs⟩:=folded_gcd_three k hk b hgB
  obtain ⟨C,hC,hCf,hCg,hCs⟩:=folded_gcd_three k hk c hgC
  have hne' : B≠C := by
    intro he
    subst C
    rcases hBs with h|h <;> rcases hCs with h'|h'
    · exact hne (h.symm.trans h')
    · exact hop (h.symm.trans h')
    · exact hop (by simpa using congrArg Neg.neg (h.symm.trans h'))
    · exact hne (neg_injective (h.symm.trans h'))
  have hf : ∀ p q r : V k, KeyedTriple k 1 (B:V k) (C:V k) p q r := by
    intro p q r
    by_cases hlt : C<B
    · exact folded_keyed_triple k B C hBg hCg hC hlt hBf p q r
    · exact triple_swap_last k 1 B C p q r
        (folded_keyed_triple k C B hCg hBg hB (by omega) hCf p r q)
  rcases hBs with hBs|hBs <;> rcases hCs with hCs|hCs
  · simpa only [hBs,hCs] using hf x y z
  · apply triple_neg_third
    simpa only [hBs,hCs] using hf x y (z+c)
  · apply triple_neg_second
    simpa only [hBs,hCs] using hf x (y+b) z
  · apply triple_neg_second
    apply triple_neg_third
    simpa only [hBs,hCs] using hf x (y+b) (z+c)

/-- Actual triple alignment for one arbitrary unit and two distinct
gcd-exactly-three directions. -/
theorem one_unit_two_threes (k : ℕ) (hk : 1≤k) (a b c x y z : V k)
    (ha : IsUnit a) (hgB : (4*k+1).gcd b.val=3) (hgC : (4*k+1).gcd c.val=3)
    (hne : b≠c) (hop : b≠-c) : KeyedTriple k a b c x y z := by
  obtain ⟨u,rfl⟩:=ha
  let v := u⁻¹
  have hB := (gcd_scale_unit k b v).trans hgB
  have hC := (gcd_scale_unit k c v).trans hgC
  have hne' : b*(v:V k)≠c*(v:V k) := fun hh=>hne (v.mul_left_inj.mp hh)
  have hop' : b*(v:V k)≠ -(c*(v:V k)) := by
    intro hh
    rw [←neg_mul] at hh
    exact hop (v.mul_left_inj.mp hh)
  have h := unit_one_keyed_triple k hk _ _ hB hC hne' hop'
      (x*(v:V k)) (y*(v:V k)) (z*(v:V k))
  have hh := triple_scale k u _ _ _ _ _ _ h
  simpa [v,mul_assoc] using hh

/-- A unit+two gcd-three directions is a genuine reusable keyed layer
block, alongside former coprime pairs and unit singletons. -/
theorem keyed_three_block (k a b c : ℕ) (hk : 1≤k)
    (ha : a∈Icc 1 (2*k)) (hb : b∈Icc 1 (2*k)) (hc : c∈Icc 1 (2*k))
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hu : (4*k+1).Coprime a) (hB : (4*k+1).gcd b=3) (hC : (4*k+1).gcd c=3)
    (key : ℕ→V k) : KeyedLayer k {a,b,c} key := by
  have hb' : b<4*k+1 := by have:= (mem_Icc.mp hb).2; omega
  have hc' : c<4*k+1 := by have:= (mem_Icc.mp hc).2; omega
  have hbc' : (b:V k)≠(c:V k) := fun hh=>hbc (cast_injOn (k:=k) hb hc hh)
  have hset : lengths k {a,b,c}⊆positiveLengths (4*k+1) :=
    lengths_subset (by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> assumption)
  have hbp : (b:V k)∈positiveLengths (4*k+1) := hset (mem_image.mpr ⟨b,by simp,rfl⟩)
  have hcp : (c:V k)∈positiveLengths (4*k+1) := hset (mem_image.mpr ⟨c,by simp,rfl⟩)
  have hop : (b:V k)≠ -(c:V k) := fun hh=>positiveLengths_noOpposite (c:V k) hcp (hh ▸ hbp)
  have hunit : IsUnit (a:V k) := (ZMod.isUnit_iff_coprime a _).mpr hu.symm
  have hB' : (4*k+1).gcd (b:V k).val=3 := by rwa [ZMod.val_natCast_of_lt hb']
  have hC' : (4*k+1).gcd (c:V k).val=3 := by rwa [ZMod.val_natCast_of_lt hc']
  obtain ⟨A,D,E,hA,hD,hE,hAD,hAE,hDE,hcov,hKa,hKb,hKc⟩ :=
    one_unit_two_threes k hk (a:V k) (b:V k) (c:V k) (key a) (key b) (key c) hunit hB' hC' hbc' hop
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

#print axioms folded_keyed_triple
#print axioms unit_one_keyed_triple
#print axioms one_unit_two_threes
#print axioms keyed_three_block
end ThreeRectangleGeneral
