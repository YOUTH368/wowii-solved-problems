/- SPDX-License-Identifier: MIT -/
import MultiQuartetActual

namespace MultiQuartetFamily
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open MultiQuartetMulticycle MultiQuartetActual SmallQuartet
abbrev V (h : ℕ) := ZMod (4*(2*h)+1)

/-- Recover one small quartet's selected two-length subset from the
global left set. Distinct blocks do not interfere. -/
theorem multiLayer_block_iff (h m : ℕ) (hmN : 1  ≤  m) (hhN : 3*m+1  ≤  h) (c : Fin m → Fin 6)
    (z : Fin m) (a : ℤ) (hs : a∈Set.Icc 2 5) :
    (((a+4*(z.val:ℤ)):ℤ):V h)∈multiLayer h m c ↔ a∈qLeft (c z) := by
  have hm : 1  ≤  (m:ℤ) := by exact_mod_cast hmN
  have hh : 3*(m:ℤ)+1  ≤  h := by exact_mod_cast hhN
  have hz : 0 ≤ (z.val:ℤ) := by positivity
  have hzm : (z.val:ℤ)<(m:ℤ) := by exact_mod_cast z.isLt
  have hs' : a+4*(z.val:ℤ)∈Set.Icc 1 (2*((2*h:ℕ):ℤ)) := by
    have hsa := hs.1
    have hsb := hs.2
    constructor
    · omega
    · push_cast
      omega
  have hblock := dLen_block_iff h m z.val (a+4*(z.val:ℤ)) (extendChoice c) false hm hh hz hzm
      (by have := hs.1; omega) (by have := hs.2;omega)
  have hlocal := MultiQuartetLocal.qLeft_shift (z.val:ℤ) (extendChoice c (z.val:ℤ)) (a+4*(z.val:ℤ))
  rw [extendChoice_val] at hblock
  rw [extendChoice_val,show a+4*(z.val:ℤ)-4*(z.val:ℤ)=a by ring] at hlocal
  constructor
  · intro hmem
    obtain ⟨i,_,he⟩:=mem_image.mp hmem
    have hi : (i.val:ℤ)<2*(h:ℤ) := by
      have hlt : (i.val:ℤ)<((2*h:ℕ):ℤ) := by exact_mod_cast i.isLt
      push_cast at hlt
      exact hlt
    have hb:=dLen_bounds h m i.val (extendChoice c) false hm hh (by positivity) hi
    have hb' : dLen h m (extendChoice c) false i.val∈Set.Icc 1 (2*((2*h:ℕ):ℤ)) :=
      ⟨hb.1,by push_cast;have := hb.2;omega⟩
    have he' : dLen h m (extendChoice c) false i.val=a+4*(z.val:ℤ) :=
      intLength_cast_inj hb' hs' he
    exact hlocal.mp (hblock.mp ⟨i.val,by positivity,hi,he'⟩)
  · intro hmem
    obtain ⟨j,hj,hjk,he⟩:=hblock.mpr (hlocal.mpr hmem)
    let i : Fin (2*h) := ⟨j.toNat,by omega⟩
    refine mem_image.mpr ⟨i,mem_univ _,?_⟩
    change ((dLen h m (extendChoice c) false (i.val:ℤ)):V h)=_
    have hi : (i.val:ℤ)=j := by dsimp [i];omega
    rw [hi,he]

theorem multiLayer_inj (h m : ℕ) (hmN : 1  ≤  m) (hhN : 3*m+1  ≤  h) :
    Function.Injective (multiLayer h m) := by
  intro c d he
  funext z
  apply qLeft_inj
  ext a
  constructor
  · intro hs
    obtain ⟨i,_,hi⟩:=mem_image.mp hs
    have ha' : a∈Set.Icc 2 5 := hi ▸ qLength_bound (c z) (qPos false i)
    exact (multiLayer_block_iff h m hmN hhN d z a ha').mp (he ▸ (multiLayer_block_iff h m hmN hhN c z a ha').mpr hs)
  · intro hs
    obtain ⟨i,_,hi⟩:=mem_image.mp hs
    have ha' : a∈Set.Icc 2 5 := hi ▸ qLength_bound (d z) (qPos false i)
    exact (multiLayer_block_iff h m hmN hhN c z a ha').mp (he.symm ▸ (multiLayer_block_iff h m hmN hhN d z a ha').mpr hs)

def multiFamily (h m : ℕ) : Finset (Finset (V h)) := univ.image (multiLayer h m)

/-- All independent six-way block choices yield distinct literal layers:
the number is exactly 6^m, not a count modulo graph isomorphism. -/
theorem multiFamily_card (h m : ℕ) (hmN : 1  ≤  m) (hhN : 3*m+1  ≤  h) :
    (multiFamily h m).card=6^m := by
  unfold multiFamily
  rw [card_image_of_injective _ (multiLayer_inj h m hmN hhN),card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem multiFamily_class1 (h m q : ℕ) (ha : Admissible h m) (hq : q.Prime) (hq7 : 7 ≤ q)
    (hn : 4*(2*h)+1=3*q) :
    ∀ R∈multiFamily h m,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  intro R hR
  obtain ⟨c,_,rfl⟩:=mem_image.mp hR
  exact multi_semiprime_class1 h m q ha hq hq7 hn c

#print axioms multiLayer_block_iff
#print axioms multiLayer_inj
#print axioms multiFamily_card
#print axioms multiFamily_class1
end MultiQuartetFamily
