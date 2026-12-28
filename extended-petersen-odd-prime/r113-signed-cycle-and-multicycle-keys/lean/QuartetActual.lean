/- SPDX-License-Identifier: MIT -/
import QuartetMulticycle
import EqualSupportMatching

namespace QuartetActual
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open QuartetCore SmallQuartet QuartetMulticycle EqualSupportMatching
abbrev V (h : ℕ) := ZMod (4*(2*h)+1)

def nextFin (h : ℕ) (hh : 4≤ h) (i : Fin (2*h)) : Fin (2*h) :=
  ⟨(next h i.val).toNat,by
    have hB := next_bounds h i.val (by omega) (by positivity) (by exact_mod_cast i.isLt)
    omega⟩

theorem nextFin_val (h : ℕ) (hh : 4≤ h) (i : Fin (2*h)) :
    ((nextFin h hh i).val:ℤ)=next h i.val := by
  unfold nextFin
  exact Int.toNat_of_nonneg (next_bounds h i.val (by omega) (by positivity) (by exact_mod_cast i.isLt)).1

theorem nextFin_bij (h : ℕ) (hh : 4≤ h) : Function.Bijective (nextFin h hh) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro i j he
  have h' : next h i.val=next h j.val := by
    rw [←nextFin_val h hh i,←nextFin_val h hh j,he]
  have hij := next_inj h i.val j.val (by omega) (by positivity) (by exact_mod_cast i.isLt)
      (by positivity) (by exact_mod_cast j.isLt) h'
  exact Fin.ext (by exact_mod_cast hij)

def quartetV (h : ℕ) (c : Fin 6) (p : Fin (2*h)×Bool) : V h :=
  vSlot h c p.1.val p.2

def quartetD (h : ℕ) (c : Fin 6) (b : Bool) (i : Fin (2*h)) : V h :=
  dLen h c b i.val

def quartetMatch (h : ℕ) (hh : 4≤ h) (c : Fin 6) (b : Bool) (p : Fin (2*h)×Bool) : V h :=
  if b then if p.2 then quartetV h c (nextFin h hh p.1,false) else quartetV h c (p.1,true)
  else quartetV h c p

theorem quartetV_inj (h : ℕ) (hh : 4≤ h) (c : Fin 6) : Function.Injective (quartetV h c) := by
  rintro ⟨i,b⟩ ⟨j,d⟩ he
  have hi := vSlot_bounds h i.val c b (by omega) (by positivity) (by exact_mod_cast i.isLt)
  have hj := vSlot_bounds h j.val c d (by omega) (by positivity) (by exact_mod_cast j.isLt)
  have heq : vSlot h c i.val b=vSlot h c j.val d := by
    change ((vSlot h c i.val b:ℤ):V h)=((vSlot h c j.val d:ℤ):V h) at he
    rw [ZMod.intCast_eq_intCast_iff',show ((4*(2*h)+1:ℕ):ℤ)=8*(h:ℤ)+1 by push_cast;ring,
      Int.emod_eq_of_lt hi.1 hi.2,Int.emod_eq_of_lt hj.1 hj.2] at he
    exact he
  obtain ⟨hi,hb⟩ := vSlot_inj h i.val j.val c b d (by omega) (by positivity)
    (by exact_mod_cast i.isLt) (by positivity) (by exact_mod_cast j.isLt) heq
  exact Prod.ext (Fin.ext (by exact_mod_cast hi)) hb

theorem quartetMatch_inj (h : ℕ) (hh : 4≤ h) (c : Fin 6) (b : Bool) :
    Function.Injective (quartetMatch h hh c b) := by
  cases b
  · exact quartetV_inj h hh c
  · rintro ⟨i,t⟩ ⟨j,u⟩ he
    cases t <;> cases u
    · have he' : quartetV h c (i,true)=quartetV h c (j,true) := he
      have hp : (i,true)=(j,true) := quartetV_inj h hh c he'
      have hv : i=j := congrArg Prod.fst hp
      exact Prod.ext hv rfl
    · have he' : quartetV h c (i,true)=quartetV h c (nextFin h hh j,false) := he
      exact False.elim ((by decide : true≠false) (congrArg Prod.snd (quartetV_inj h hh c he')))
    · have he' : quartetV h c (nextFin h hh i,false)=quartetV h c (j,true) := he
      exact False.elim (Bool.false_ne_true (congrArg Prod.snd (quartetV_inj h hh c he')))
    · have he' : quartetV h c (nextFin h hh i,false)=quartetV h c (nextFin h hh j,false) := he
      exact Prod.ext ((nextFin_bij h hh).injective (congrArg Prod.fst (quartetV_inj h hh c he'))) rfl

theorem quartetMatch_support (h : ℕ) (hh : 4≤ h) (c : Fin 6) :
    Set.range (quartetMatch h hh c false)=Set.range (quartetMatch h hh c true) := by
  ext z
  constructor
  · rintro ⟨⟨i,t⟩,rfl⟩
    cases t
    · obtain ⟨j,hj⟩ := (nextFin_bij h hh).surjective i
      exact ⟨(j,true),by simp [quartetMatch,hj]⟩
    · exact ⟨(i,false),rfl⟩
  · rintro ⟨⟨i,t⟩,rfl⟩
    cases t
    · exact ⟨(i,true),rfl⟩
    · exact ⟨(nextFin h hh i,false),rfl⟩

theorem quartetD_inj (h : ℕ) (hh : 4≤ h) (c : Fin 6) :
    Function.Injective (fun p : Bool×Fin (2*h)=>quartetD h c p.1 p.2) := by
  rintro ⟨b,i⟩ ⟨d,j⟩ he
  have hi := dLen_bounds h i.val c b (by omega) (by positivity) (by exact_mod_cast i.isLt)
  have hj := dLen_bounds h j.val c d (by omega) (by positivity) (by exact_mod_cast j.isLt)
  have hi' : dLen h c b i.val∈Set.Icc 1 (2*((2*h:ℕ):ℤ)) := ⟨hi.1,by push_cast; have := hi.2; omega⟩
  have hj' : dLen h c d j.val∈Set.Icc 1 (2*((2*h:ℕ):ℤ)) := ⟨hj.1,by push_cast; have := hj.2; omega⟩
  have he' := intLength_cast_inj hi' hj' he
  obtain ⟨hb,hij⟩ := dLen_inj h i.val j.val c b d (by omega) (by positivity)
    (by exact_mod_cast i.isLt) (by positivity) (by exact_mod_cast j.isLt) he'
  exact Prod.ext hb (Fin.ext (by exact_mod_cast hij))

theorem quartetD_pos (h : ℕ) (hh : 4≤ h) (c : Fin 6) (b : Bool) (i : Fin (2*h)) :
    quartetD h c b i∈positiveLengths (4*(2*h)+1) := by
  have h' := dLen_bounds h i.val c b (by omega) (by positivity) (by exact_mod_cast i.isLt)
  have h'' : dLen h c b i.val∈Set.Icc 1 (2*((2*h:ℕ):ℤ)) := ⟨h'.1,by push_cast; have := h'.2; omega⟩
  exact intLength_mem_pos h''

theorem quartetD_onto (h : ℕ) (hh : 4≤ h) (c : Fin 6)
    (a : V h) (ha : a∈positiveLengths (4*(2*h)+1)) :
    ∃ b i,quartetD h c b i=a := by
  have hval := (mem_positiveLengths_iff a).mp ha
  have hb : (a.val:ℤ)∈Set.Icc 1 (4*(h:ℤ)) := ⟨by omega,by omega⟩
  obtain ⟨b,j,hj,hjk,he⟩ := dLen_surj h a.val c (by omega) hb
  let i : Fin (2*h) := ⟨j.toNat,by omega⟩
  refine ⟨b,i,?_⟩
  change ((dLen h c b (i.val:ℤ)):V h)=a
  have hij : (i.val:ℤ)=j := by dsimp [i]; omega
  rw [hij,he,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem quartetMatch_key (h : ℕ) (hh : 4≤ h) (c : Fin 6) (b : Bool) (i : Fin (2*h)) :
    s(quartetMatch h hh c b (i,false),quartetMatch h hh c b (i,true))∈edgeOrbit (quartetD h c b i) := by
  cases b
  · exact cyclicDist_orbit (vLeft h i.val c (by omega) (by positivity) (by exact_mod_cast i.isLt))
  · change s(((vSlot h c i.val true:ℤ):V h),((vSlot h c (nextFin h hh i).val false:ℤ):V h))∈
      edgeOrbit ((dLen h c true i.val:ℤ):V h)
    rw [nextFin_val]
    exact cyclicDist_orbit (vRight h i.val c (by omega) (by positivity) (by exact_mod_cast i.isLt))

def quartetLayer (h : ℕ) (c : Fin 6) : Finset (V h) := slotLengthSet (quartetD h c false)

theorem quartet_semiprime_factors (h q : ℕ) (hh : 4≤ h) (hq : q.Prime) (hq7 : 7≤ q)
    (hn : 4*(2*h)+1=3*q) (c : Fin 6) :
    HasFactors (extendedPetersen (quartetLayer h c)) (2*(2*h)+1) :=
  semiprime_matching_factors (2*h) q hq hq7 hn (quartetD h c) (quartetD_inj h hh c)
    (quartetD_pos h hh c) (quartetD_onto h hh c)
    (quartetMatch h hh c) (quartetMatch_inj h hh c) (quartetMatch_support h hh c)
    (quartetMatch_key h hh c)

theorem quartet_semiprime_class1 (h q : ℕ) (hh : 4≤ h) (hq : q.Prime) (hq7 : 7≤ q)
    (hn : 4*(2*h)+1=3*q) (c : Fin 6) :
    HasChromaticIndex (extendedPetersen (quartetLayer h c)) (2*(2*h)+1) := by
  classical
  exact hasFactors_chromaticIndex _ (quartet_semiprime_factors h q hh hq hq7 hn c)

#print axioms nextFin_bij
#print axioms quartetV_inj
#print axioms quartetMatch_inj
#print axioms quartetMatch_support
#print axioms quartetD_inj
#print axioms quartetD_pos
#print axioms quartetD_onto
#print axioms quartetMatch_key
#print axioms quartet_semiprime_factors
#print axioms quartet_semiprime_class1
end QuartetActual
