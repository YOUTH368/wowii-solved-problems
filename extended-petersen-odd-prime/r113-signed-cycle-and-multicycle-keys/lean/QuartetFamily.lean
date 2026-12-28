/- SPDX-License-Identifier: MIT -/
import QuartetActual

namespace QuartetFamily
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open QuartetCore SmallQuartet QuartetMulticycle QuartetActual
abbrev V (h : ℕ) := ZMod (4*(2*h)+1)

theorem quartetLayer_small_iff (h : ℕ) (hh : 4≤h) (c : Fin 6) (a : ℤ)
    (ha : a∈Set.Icc 2 5) : (a:V h)∈quartetLayer h c ↔ a∈qLeft c := by
  have ha' : a∈Set.Icc 1 (2*((2*h:ℕ):ℤ)) := by
    have h := Set.mem_Icc.mp ha
    exact ⟨by omega,by omega⟩
  constructor
  · intro hm
    obtain ⟨i,_,he⟩ := mem_image.mp hm
    have hj : (i.val:ℤ)<2*(h:ℤ) := by exact_mod_cast i.isLt
    have hb := dLen_bounds h i.val c false (by omega) (by positivity) (by omega)
    have hb' : dLen h c false i.val∈Set.Icc 1 (2*((2*h:ℕ):ℤ)) :=
      ⟨hb.1,by have := hb.2; omega⟩
    have he' : dLen h c false i.val=a := intLength_cast_inj hb' ha' he
    by_cases hlt : (i.val:ℤ)<2*(h:ℤ)-2
    · have hB := (coreLength_bounds h i.val (by omega) (by positivity) hlt false).2
      unfold dLen at he'
      rw [if_pos hlt] at he'
      exact False.elim (hB (he'.symm ▸ ha))
    · unfold dLen at he'
      rw [if_neg hlt] at he'
      exact mem_image.mpr ⟨qIndex h i.val,mem_univ _,he'⟩
  · intro hm
    obtain ⟨i,_,he⟩ := mem_image.mp hm
    let j : Fin (2*h) := ⟨2*h-2+i.val,by have := i.isLt; omega⟩
    have hj : 2*(h:ℤ)-2≤j.val := by dsimp [j]; omega
    have hidx : qIndex h j.val=i := by
      fin_cases i <;> simp [qIndex,j] <;> omega
    refine mem_image.mpr ⟨j,mem_univ _,?_⟩
    change ((dLen h c false j.val:ℤ):V h)=_
    unfold dLen
    rw [if_neg (by omega),hidx,he]

theorem quartetLayer_inj (h : ℕ) (hh : 4≤h) : Function.Injective (quartetLayer h) := by
  intro c d he
  apply qLeft_inj
  ext a
  constructor
  · intro ha
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    have ha' : a∈Set.Icc 2 5 := hi ▸ qLength_bound c (qPos false i)
    exact (quartetLayer_small_iff h hh d a ha').mp (he ▸ (quartetLayer_small_iff h hh c a ha').mpr ha)
  · intro ha
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    have ha' : a∈Set.Icc 2 5 := hi ▸ qLength_bound d (qPos false i)
    exact (quartetLayer_small_iff h hh c a ha').mp (he.symm ▸ (quartetLayer_small_iff h hh d a ha').mpr ha)

def quartetFamily (h : ℕ) : Finset (Finset (V h)) := univ.image (quartetLayer h)

theorem quartetFamily_card (h : ℕ) (hh : 4≤h) : (quartetFamily h).card=6 := by
  unfold quartetFamily
  rw [card_image_of_injective _ (quartetLayer_inj h hh),card_univ,Fintype.card_fin]

theorem quartetFamily_class1 (h q : ℕ) (hh : 4≤h) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*(2*h)+1=3*q) :
    ∀ R∈quartetFamily h,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  intro R hR
  obtain ⟨c,_,rfl⟩ := mem_image.mp hR
  exact quartet_semiprime_class1 h q hh hq hq7 hn c

/-- The two last slots form an actual two-cycle of the endpoint
reindexing. Hence the selected matching union contains a separate C4,
in contrast to a centered signed-cycle construction. -/
theorem quartet_last_pair (h : ℕ) (hh : 4≤h) :
    ∃ i j : Fin (2*h),i≠j ∧ nextFin h hh i=j ∧ nextFin h hh j=i := by
  let i : Fin (2*h) := ⟨2*h-2,by omega⟩
  let j : Fin (2*h) := ⟨2*h-1,by omega⟩
  refine ⟨i,j,?_,?_,?_⟩
  · intro he
    have hv := congrArg Fin.val he
    dsimp [i,j] at hv
    omega
  · apply Fin.ext
    unfold nextFin next
    dsimp [i,j]
    rw [if_neg (by omega),if_neg (by omega)]
    omega
  · apply Fin.ext
    unfold nextFin next
    dsimp [i,j]
    rw [if_neg (by omega),if_pos (by omega)]
    omega

#print axioms quartet_last_pair
#print axioms quartetLayer_small_iff
#print axioms quartetLayer_inj
#print axioms quartetFamily_card
#print axioms quartetFamily_class1
end QuartetFamily
