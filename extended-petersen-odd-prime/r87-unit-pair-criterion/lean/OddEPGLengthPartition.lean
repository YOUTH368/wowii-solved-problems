/- SPDX-License-Identifier: MIT -/
import OddEPGKeyMatching
import CyclicLengthCover
set_option warningAsError true
namespace OddEPG
open Set EPGOrbit

def lrLength (sw : ℤ → Bool) (b : Bool) (i : ℤ) : ℤ :=
  if b then rightLength sw i else leftLength sw i

theorem lrLength_bounds {k i : ℤ} (sw : ℤ → Bool) (b : Bool) (hi : i∈Icc 1 k) :
    lrLength sw b i∈Icc 1 (2*k) := by
  have h := left_right_lengths_int sw hi
  cases b
  · exact h.1
  · exact h.2.1

theorem lrLength_index (sw : ℤ → Bool) (b : Bool) (i : ℤ) :
    (lrLength sw b i+1)/2=i := by
  unfold lrLength leftLength rightLength
  cases b <;> cases sw i <;> simp <;> omega

theorem lrLength_inj (sw : ℤ → Bool) {b c : Bool} {i j : ℤ}
    (h : lrLength sw b i=lrLength sw c j) : b=c ∧ i=j := by
  have hi : i=j := by
    rw [←lrLength_index sw b i,←lrLength_index sw c j,h]
  subst j
  refine ⟨?_,rfl⟩
  have hne : leftLength sw i ≠ rightLength sw i := by
    unfold leftLength rightLength
    cases sw i
    · simp
    · simp only [if_true]
      omega
  cases b <;> cases c
  · rfl
  · exact False.elim (hne h)
  · exact False.elim (hne h.symm)
  · rfl

/-- Every positive length through 2k is one uniquely specified side of one
consecutive pair. -/
theorem lrLength_surj {k d : ℤ} (sw : ℤ → Bool) (hd : d∈Icc 1 (2*k)) :
    ∃ i∈Icc 1 k, ∃ b, lrLength sw b i=d := by
  let i := (d+1)/2
  have hi : i∈Icc 1 k := by
    rcases hd with ⟨h0,h1⟩
    exact ⟨by dsimp [i]; omega,by dsimp [i]; omega⟩
  have h : d=2*i ∨ d=2*i-1 := by dsimp [i]; omega
  refine ⟨i,hi,?_⟩
  cases hs : sw i
  · rcases h with he|he
    · exact ⟨true,by simpa [lrLength,rightLength,hs] using he.symm⟩
    · exact ⟨false,by simpa [lrLength,leftLength,hs] using he.symm⟩
  · rcases h with he|he
    · exact ⟨false,by simpa [lrLength,leftLength,hs] using he.symm⟩
    · exact ⟨true,by simpa [lrLength,rightLength,hs] using he.symm⟩

/-- Ordered pair index j in [1,k] corresponding to a finite zero-based slot. -/
def slot (i : Fin k) : ℤ := i.val+1

theorem slot_mem {k : ℕ} (i : Fin k) : slot i∈Icc 1 (k:ℤ) := by
  have hi := i.isLt
  exact ⟨by unfold slot;omega,by unfold slot;omega⟩

theorem slot_inj {k : ℕ} : Function.Injective (@slot k) := by
  intro i j h
  apply Fin.ext
  unfold slot at h
  omega

theorem slot_surj {k : ℕ} {j : ℤ} (hj : j∈Icc 1 (k:ℤ)) :
    ∃ i : Fin k, slot i=j := by
  rcases hj with ⟨hj0,hj1⟩
  refine ⟨⟨(j-1).toNat,by omega⟩,?_⟩
  change ((j-1).toNat:ℤ)+1=j
  omega

def slotDiff (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool) (b : Bool) (i : Fin k) :
    ZMod (4*k+1) := lrLength sw b (order (slot i))

theorem intLength_mem_pos {k : ℕ} {a : ℤ} (ha : a∈Icc 1 (2*(k:ℤ))) :
    (a:ZMod (4*k+1))∈positiveLengths (4*k+1) := by
  rcases ha with ⟨ha0,ha1⟩
  have : NeZero (4*k+1) := ⟨by omega⟩
  apply (mem_positiveLengths_iff _).mpr
  have hv : ((a:ZMod (4*k+1)).val:ℤ)=a := by
    rw [ZMod.val_intCast,Int.emod_eq_of_lt (by omega)]
    push_cast
    omega
  constructor <;> omega

theorem intLength_cast_inj {k : ℕ} {a b : ℤ}
    (ha : a∈Icc 1 (2*(k:ℤ))) (hb : b∈Icc 1 (2*(k:ℤ)))
    (h : (a:ZMod (4*k+1))=(b:ZMod (4*k+1))) : a=b := by
  rcases ha with ⟨ha0,ha1⟩
  rcases hb with ⟨hb0,hb1⟩
  rw [ZMod.intCast_eq_intCast_iff',
    show ((4*k+1:ℕ):ℤ)=4*(k:ℤ)+1 by push_cast;ring,
    Int.emod_eq_of_lt (by omega : 0 ≤ a) (by omega),
    Int.emod_eq_of_lt (by omega : 0 ≤ b) (by omega)] at h
  exact h

theorem slotDiff_mem {k : ℕ} {order : ℤ → ℤ} (sw : ℤ → Bool)
    (ord : BijOn order (Icc 1 (k:ℤ)) (Icc 1 (k:ℤ))) (b : Bool) (i : Fin k) :
    slotDiff k order sw b i ∈ positiveLengths (4*k+1) :=
  intLength_mem_pos (lrLength_bounds sw b (ord.mapsTo (slot_mem i)))

theorem slotDiff_inj {k : ℕ} {order : ℤ → ℤ} (sw : ℤ → Bool)
    (ord : BijOn order (Icc 1 (k:ℤ)) (Icc 1 (k:ℤ))) :
    Function.Injective (fun p : Bool × Fin k => slotDiff k order sw p.1 p.2) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ he
  have h := intLength_cast_inj
    (lrLength_bounds sw b (ord.mapsTo (slot_mem i)))
    (lrLength_bounds sw c (ord.mapsTo (slot_mem j))) he
  obtain ⟨hbc,hij⟩ := lrLength_inj sw h
  exact Prod.ext hbc (slot_inj (ord.injOn (slot_mem i) (slot_mem j) hij))

theorem slotDiff_surj {k : ℕ} {order : ℤ → ℤ} (sw : ℤ → Bool)
    (ord : BijOn order (Icc 1 (k:ℤ)) (Icc 1 (k:ℤ)))
    (d : ZMod (4*k+1)) (hd : d∈positiveLengths (4*k+1)) :
    ∃ (b : Bool) (i : Fin k), slotDiff k order sw b i=d := by
  have : NeZero (4*k+1) := ⟨by omega⟩
  have hv := (mem_positiveLengths_iff d).mp hd
  have hval : (d.val:ℤ)∈Icc 1 (2*(k:ℤ)) := ⟨by omega,by omega⟩
  obtain ⟨a,ha,b,he⟩ := lrLength_surj sw hval
  obtain ⟨j,hj,hje⟩ := ord.surjOn ha
  obtain ⟨i,hi⟩ := slot_surj hj
  refine ⟨b,i,?_⟩
  unfold slotDiff
  rw [hi,hje,he,Int.cast_natCast]
  exact ZMod.natCast_zmod_val d

def sideDiffs (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool) (b : Bool) :
    Finset (ZMod (4*k+1)) := Finset.univ.image (slotDiff k order sw b)

theorem sideDiffs_card {k : ℕ} {order : ℤ → ℤ} (sw : ℤ → Bool)
    (ord : BijOn order (Icc 1 (k:ℤ)) (Icc 1 (k:ℤ))) (b : Bool) :
    (sideDiffs k order sw b).card = k := by
  unfold sideDiffs
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact congrArg Prod.snd ((slotDiff_inj sw ord) (a₁:=(b,i)) (a₂:=(b,j)) h)

theorem sideDiffs_partition {k : ℕ} {order : ℤ → ℤ} (sw : ℤ → Bool)
    (ord : BijOn order (Icc 1 (k:ℤ)) (Icc 1 (k:ℤ))) :
    Disjoint (sideDiffs k order sw false) (sideDiffs k order sw true) ∧
    sideDiffs k order sw false ∪ sideDiffs k order sw true=positiveLengths (4*k+1) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro d hl hr
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hl
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hr
    have he := (slotDiff_inj sw ord) (a₁:=(false,i)) (a₂:=(true,j)) (hi.trans hj.symm)
    exact Bool.false_ne_true (congrArg Prod.fst he)
  · ext d
    rw [Finset.mem_union]
    constructor
    · rintro (hl|hr)
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
        exact slotDiff_mem sw ord false i
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
        exact slotDiff_mem sw ord true i
    · intro hd
      obtain ⟨b,i,rfl⟩ := slotDiff_surj sw ord d hd
      cases b
      · exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

/-- Every selected length is represented once by its actual key edge. -/
theorem a_key_slot_orbit (k : ℕ) (r : ℤ) (sw : ℤ → Bool)
    (hk : 3 ≤ (k:ℤ)) (hr : 4*r=3*((k:ℤ)+1)) (hW : WideA k r sw) (hsp : sw r=false)
    (b : Bool) (i : Fin k) :
    let f := zLabel k (aLabel k r sw)
    (if b then s(f (oddPos i),f (nextEvenPos i)) else s(f (evenPos i),f (oddPos i))) ∈
      edgeOrbit (slotDiff k (aPairIndex k r) sw b i) := by
  have h := a_key_edge_orbits k r sw hk hr hW hsp i
  cases b
  · exact h.1
  · exact h.2

theorem b_key_slot_orbit (k : ℕ) (r : ℤ) (sw : ℤ → Bool)
    (hk : 5 ≤ (k:ℤ)) (hr : 4*r=3*(k:ℤ)+1) (hW : WideB k r sw)
    (hsp1 : sw 1=false) (hsp : sw r=false) (b : Bool) (i : Fin k) :
    let f := zLabel k (bLabel k r sw)
    (if b then s(f (oddPos i),f (nextEvenPos i)) else s(f (evenPos i),f (oddPos i))) ∈
      edgeOrbit (slotDiff k (bPairIndex k r) sw b i) := by
  have h := b_key_edge_orbits k r sw hk hr hW hsp1 hsp i
  cases b
  · exact h.1
  · exact h.2

#print axioms lrLength_surj
#print axioms lrLength_inj
#print axioms slotDiff_inj
#print axioms slotDiff_surj
#print axioms sideDiffs_card
#print axioms sideDiffs_partition
#print axioms a_key_slot_orbit
#print axioms b_key_slot_orbit
end OddEPG
