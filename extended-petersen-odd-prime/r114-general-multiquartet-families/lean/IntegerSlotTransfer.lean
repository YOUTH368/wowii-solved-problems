/- SPDX-License-Identifier: MIT -/
import EqualSupportMatching

namespace IntegerSlotTransfer
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- A reusable integer model for several alternating cycles on a shared
support. The successor may have arbitrary cycle decomposition. -/
structure SlotCertificate (k : ℕ) (nxt : ℤ → ℤ) (v : ℤ → Bool → ℤ) (d : Bool → ℤ → ℤ) : Prop where
  next_bounds : ∀ j : ℤ, 0 ≤ j → j<(k:ℤ) → 0≤nxt j ∧ nxt j<(k:ℤ)
  next_inj : ∀ i j : ℤ, 0 ≤ i → i<(k:ℤ) → 0≤j → j<(k:ℤ) → nxt i=nxt j → i=j
  vertex_bounds : ∀ (i : ℤ) (t : Bool), 0 ≤ i → i<(k:ℤ) → 0≤v i t ∧ v i t<4*(k:ℤ)+1
  vertex_inj : ∀ (i j : ℤ) (b c : Bool), 0 ≤ i → i<(k:ℤ) → 0≤j → j<(k:ℤ) → v i b=v j c → i=j ∧ b=c
  length_bounds : ∀ (i : ℤ) (b : Bool), 0 ≤ i → i<(k:ℤ) → d b i∈Set.Icc 1 (2*(k:ℤ))
  length_inj : ∀ (i j : ℤ) (b c : Bool), 0 ≤ i → i<(k:ℤ) → 0≤j → j<(k:ℤ) → d b i=d c j → b=c ∧ i=j
  length_onto : ∀ a∈Set.Icc 1 (2*(k:ℤ)),∃ b j,0≤j ∧ j<(k:ℤ) ∧ d b j=a
  left_key : ∀ j : ℤ, 0 ≤ j → j<(k:ℤ) → cyclicDist k (v j false) (v j true)=d false j
  right_key : ∀ j : ℤ, 0 ≤ j → j<(k:ℤ) → cyclicDist k (v j true) (v (nxt j) false)=d true j

variable {k : ℕ} {nxt : ℤ → ℤ} {v : ℤ → Bool → ℤ} {d : Bool → ℤ → ℤ}

def nextFin (h : SlotCertificate k nxt v d) (i : Fin k) : Fin k :=
  ⟨(nxt i.val).toNat,by
    have hb:=h.next_bounds i.val (by positivity) (by exact_mod_cast i.isLt)
    omega⟩

theorem nextFin_val (h : SlotCertificate k nxt v d) (i : Fin k) :
    ((nextFin h i).val:ℤ)=nxt i.val :=
  Int.toNat_of_nonneg (h.next_bounds i.val (by positivity) (by exact_mod_cast i.isLt)).1

theorem nextFin_bij (h : SlotCertificate k nxt v d) : Function.Bijective (nextFin h) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro i j he
  have he' : nxt i.val=nxt j.val := by rw [←nextFin_val h i,←nextFin_val h j,he]
  have hij := h.next_inj i.val j.val (by positivity) (by exact_mod_cast i.isLt)
    (by positivity) (by exact_mod_cast j.isLt) he'
  exact Fin.ext (by exact_mod_cast hij)

def vertex (k : ℕ) (v : ℤ → Bool → ℤ) (p : Fin k×Bool) : V k := v p.1.val p.2

def direction (k : ℕ) (d : Bool → ℤ → ℤ) (b : Bool) (i : Fin k) : V k := d b i.val

def matching (h : SlotCertificate k nxt v d) (b : Bool) (p : Fin k×Bool) : V k :=
  if b then if p.2 then vertex k v (nextFin h p.1,false) else vertex k v (p.1,true)
  else vertex k v p

theorem vertex_inj (h : SlotCertificate k nxt v d) : Function.Injective (vertex k v) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have hi:=h.vertex_bounds i.val b (by positivity) (by exact_mod_cast i.isLt)
  have hj:=h.vertex_bounds j.val c (by positivity) (by exact_mod_cast j.isLt)
  have he' : v i.val b=v j.val c := by
    change ((v i.val b:ℤ):V k)=((v j.val c:ℤ):V k) at he
    rw [ZMod.intCast_eq_intCast_iff',show ((4*k+1:ℕ):ℤ)=4*(k:ℤ)+1 by push_cast;ring,
      Int.emod_eq_of_lt hi.1 hi.2,Int.emod_eq_of_lt hj.1 hj.2] at he
    exact he
  obtain ⟨hij,hbc⟩:=h.vertex_inj i.val j.val b c (by positivity) (by exact_mod_cast i.isLt)
      (by positivity) (by exact_mod_cast j.isLt) he'
  exact Prod.ext (Fin.ext (by exact_mod_cast hij)) hbc

theorem matching_inj (h : SlotCertificate k nxt v d) (b : Bool) :
    Function.Injective (matching h b) := by
  cases b
  · exact vertex_inj h
  · rintro ⟨i,t⟩ ⟨j,u⟩ he
    cases t <;> cases u
    · have he' : vertex k v (i,true)=vertex k v (j,true) := he
      have hp : (i,true)=(j,true) := vertex_inj h he'
      have hv : i=j := congrArg Prod.fst hp
      exact Prod.ext hv rfl
    · have he' : vertex k v (i,true)=vertex k v (nextFin h j,false) := he
      exact False.elim ((by decide : true≠false) (congrArg Prod.snd (vertex_inj h he')))
    · have he' : vertex k v (nextFin h i,false)=vertex k v (j,true) := he
      exact False.elim (Bool.false_ne_true (congrArg Prod.snd (vertex_inj h he')))
    · have he' : vertex k v (nextFin h i,false)=vertex k v (nextFin h j,false) := he
      exact Prod.ext ((nextFin_bij h).injective (congrArg Prod.fst (vertex_inj h he'))) rfl

theorem matching_support (h : SlotCertificate k nxt v d) :
    Set.range (matching h false)=Set.range (matching h true) := by
  ext z
  constructor
  · rintro ⟨⟨i,t⟩,rfl⟩
    cases t
    · obtain ⟨j,hj⟩ := (nextFin_bij h).surjective i
      exact ⟨(j,true),by simp [matching,hj]⟩
    · exact ⟨(i,false),rfl⟩
  · rintro ⟨⟨i,t⟩,rfl⟩
    cases t
    · exact ⟨(i,true),rfl⟩
    · exact ⟨(nextFin h i,false),rfl⟩

theorem direction_inj (h : SlotCertificate k nxt v d) :
    Function.Injective (fun p : Bool×Fin k=>direction k d p.1 p.2) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ he
  have hi:=h.length_bounds i.val b (by positivity) (by exact_mod_cast i.isLt)
  have hj:=h.length_bounds j.val c (by positivity) (by exact_mod_cast j.isLt)
  have he' := intLength_cast_inj hi hj he
  obtain ⟨hbc,hij⟩:=h.length_inj i.val j.val b c (by positivity) (by exact_mod_cast i.isLt)
    (by positivity) (by exact_mod_cast j.isLt) he'
  exact Prod.ext hbc (Fin.ext (by exact_mod_cast hij))

theorem direction_pos (h : SlotCertificate k nxt v d) (b : Bool) (i : Fin k) :
    direction k d b i∈positiveLengths (4*k+1) :=
  intLength_mem_pos (h.length_bounds i.val b (by positivity) (by exact_mod_cast i.isLt))

theorem direction_onto (h : SlotCertificate k nxt v d) (a : V k)
    (ha : a∈positiveLengths (4*k+1)) : ∃ b i,direction k d b i=a := by
  have hv := (mem_positiveLengths_iff a).mp ha
  have hb : (a.val:ℤ)∈Set.Icc 1 (2*(k:ℤ)) := ⟨by omega,by omega⟩
  obtain ⟨b,j,hj,hjk,he⟩ := h.length_onto a.val hb
  let i : Fin k := ⟨j.toNat,by omega⟩
  refine ⟨b,i,?_⟩
  change ((d b (i.val:ℤ)):V k)=a
  have hij : (i.val:ℤ)=j := by dsimp [i]; omega
  rw [hij,he,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem matching_key (h : SlotCertificate k nxt v d) (b : Bool) (i : Fin k) :
    s(matching h b (i,false),matching h b (i,true))∈edgeOrbit (direction k d b i) := by
  cases b
  · exact cyclicDist_orbit (h.left_key i.val (by positivity) (by exact_mod_cast i.isLt))
  · change s(((v i.val true:ℤ):V k),((v (nextFin h i).val false:ℤ):V k))∈edgeOrbit ((d true i.val:ℤ):V k)
    rw [nextFin_val]
    exact cyclicDist_orbit (h.right_key i.val (by positivity) (by exact_mod_cast i.isLt))

def layer (k : ℕ) (d : Bool → ℤ → ℤ) : Finset (V k) := slotLengthSet (direction k d false)

theorem integer_slot_factors (h : SlotCertificate k nxt v d) (q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) : HasFactors (extendedPetersen (layer k d)) (2*k+1) :=
  EqualSupportMatching.semiprime_matching_factors k q hq hq7 hn (direction k d)
    (direction_inj h) (direction_pos h) (direction_onto h)
    (matching h) (matching_inj h) (matching_support h) (matching_key h)

theorem integer_slot_class1 (h : SlotCertificate k nxt v d) (q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) : HasChromaticIndex (extendedPetersen (layer k d)) (2*k+1) := by
  classical
  exact hasFactors_chromaticIndex _ (integer_slot_factors h q hq hq7 hn)

#print axioms nextFin_bij
#print axioms vertex_inj
#print axioms matching_inj
#print axioms matching_support
#print axioms direction_inj
#print axioms direction_pos
#print axioms direction_onto
#print axioms matching_key
#print axioms integer_slot_factors
#print axioms integer_slot_class1
end IntegerSlotTransfer
