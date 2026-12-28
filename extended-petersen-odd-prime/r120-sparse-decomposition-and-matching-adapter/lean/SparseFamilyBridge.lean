/- SPDX-License-Identifier: MIT -/
import SparseBlockFamily
import TranslationKey

namespace SparseFamilyBridge
open Finset TranslationDegrees EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG UnifiedBlockData
open SparseBlockFamily TranslationPacking KeyFromBlocks
abbrev V (k:ℕ) := ZMod (4*k+1)

theorem label_bijective {k:ℕ} {S:Finset (Fin (2*k))} {T:Type} {I:T→Type}
    (F:Data k S univ T I) :
    Function.Bijective (fun p:Bool×(Σ t,I t)=>F.label p.1 p.2) := by
  refine ⟨F.label_inj,?_⟩
  intro x
  obtain ⟨b,i,h⟩:=(F.label_cover x).mp (mem_univ x)
  exact ⟨(b,i),h⟩

theorem slots_card {k:ℕ} {S:Finset (Fin (2*k))} {T:Type} {I:T→Type}
    [Fintype (Σ t,I t)] (F:Data k S univ T I) :
    Fintype.card (Σ t,I t)=k := by
  have h := Fintype.card_congr (Equiv.ofBijective _ (label_bijective F))
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  omega

def len {k:ℕ} (i:Fin (2*k)) : V k := ((i.val+1:ℕ):V k)

theorem len_inj {k:ℕ} : Function.Injective (@len k) := by
  intro a b h
  have ha:=a.isLt
  have hb:=b.isLt
  have hv:=congrArg ZMod.val h
  unfold len at hv
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv
  exact Fin.ext (by omega)

theorem len_mem {k:ℕ} (i:Fin (2*k)) : len i∈positiveLengths (4*k+1) := by
  have hi:=i.isLt
  unfold len
  -- positiveLengths is the finite image of reduced natural labels.
  exact mem_image.mpr ⟨i.val+1,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩

theorem len_onto {k:ℕ} (z:V k) (hz:z∈positiveLengths (4*k+1)) : ∃ i,len i=z := by
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
  have hx':1≤x ∧ x≤2*k := by
    have h:=mem_Icc.mp hx
    omega
  exact ⟨⟨x-1,by omega⟩,by change ((x-1+1:ℕ):V k)=(x:V k); rw [show x-1+1=x by omega]⟩

theorem support_card {k:ℕ} {S D:Finset (Fin (2*k))} {T:Type} {I:T→Type}
    [∀ t,Fintype (I t)] (F:Data k S D T I) (t:T) :
    (F.U t).card=2*Fintype.card (I t) := by
  classical
  have he : F.U t=univ.image (F.m t false) := by
    ext x
    have h:=Set.ext_iff.mp (F.support_range t false) x
    simpa [Set.mem_range] using h
  rw [he,card_image_of_injective _ (F.m_inj t false),card_univ,Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]

theorem total_support {k:ℕ} {S:Finset (Fin (2*k))} {T:Type} {I:T→Type}
    [Fintype T] [∀ t,Fintype (I t)] (F:Data k S univ T I) :
    ∑ t,(F.U t).card=2*k := by
  simp only [support_card,←Finset.mul_sum]
  rw [←Fintype.card_sigma,slots_card F]

/-- Exact selected first-layer set, not just matching cardinality. -/
theorem layer_eq {k:ℕ} {S:Finset (Fin (2*k))} {T:Type} {I:T→Type}
    [Fintype (Σ t,I t)] (F:Data k S univ T I) :
    univ.image (fun i=>len (F.label false i))=S.image len := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    exact mem_image.mpr ⟨F.label false i,(F.color false i).mpr rfl,rfl⟩
  · intro hz
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
    obtain ⟨b,i,he⟩:=(F.label_cover x).mp (mem_univ x)
    have hb := (F.color b i).mp (by rw [he];exact hx)
    subst b
    exact mem_image.mpr ⟨i,mem_univ _,congrArg len he⟩

/-- Any actual A-perfect placement for the full sparse block data gives
the requested literal key. The global packing is still an input. -/
theorem full_key_of_aperfect {k:ℕ} {S:Finset (Fin (2*k))} {T:Type} {I:T→Type}
    [Fintype T] [DecidableEq T] [∀ t,Fintype (I t)] (F:Data k S univ T I)
    (P:Finset (T×V k)) (hP:APerfect F.U P) :
    Nonempty (ActualMatchingKey.Key k (S.image len)) := by
  classical
  let d : ∀ t:T,Bool→I t→V k := fun t b i=>len (F.label b ⟨t,i⟩)
  have hI : Function.Injective (fun p:Bool×(Σ t,I t)=>blockDirection d p.1 p.2) :=
    len_inj.comp F.label_inj
  have hM : ∀ b i,blockDirection d b i∈positiveLengths (4*k+1) := fun b i=>len_mem _
  have hO : ∀ x∈positiveLengths (4*k+1),∃ b i,blockDirection d b i=x := by
    intro x hx
    obtain ⟨j,hj⟩:=len_onto x hx
    obtain ⟨b,i,he⟩:=(F.label_cover j).mp (mem_univ j)
    exact ⟨b,i,(congrArg len he).trans hj⟩
  have hR : ∀ t,Set.range (F.m t false)=Set.range (F.m t true) := fun t=>
    (F.support_range t false).symm.trans (F.support_range t true)
  have hK:=TranslationKey.key_of_aperfect k T I (slots_card F) d hI hM hO F.m F.m_inj hR
    F.edge_ok F.U (fun t=>F.support_range t false) P hP
  rw [show univ.image (blockDirection d false)=S.image len from layer_eq F] at hK
  exact hK

#print axioms label_bijective
#print axioms slots_card
#print axioms len_inj
#print axioms len_mem
#print axioms len_onto
#print axioms support_card
#print axioms total_support
#print axioms layer_eq
#print axioms full_key_of_aperfect
end SparseFamilyBridge
