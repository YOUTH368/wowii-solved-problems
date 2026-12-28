/- SPDX-License-Identifier: MIT -/
import MixedPoolQuality
import MixedRepairCertificate

namespace MixedFamilyIndex
open Finset MixedPoolGrouping MixedPoolQuality MixedRepairInventory
variable {k : ℕ}

/-- Keep may be all false (small pool) or indicate exactly the valid C8
groups (large pool). Bad groups split into two actual repair tags. -/
def Good (M : Finset (Fin k)) (keep : Fin (M.card/4)→Bool) := {b : Fin (M.card/4) // keep b=true}
def Bad (M : Finset (Fin k)) (keep : Fin (M.card/4)→Bool) := {b : Fin (M.card/4) // keep b=false}
abbrev Tag (M : Finset (Fin k)) (keep : Fin (M.card/4)→Bool) :=
  Good M keep ⊕ ((Bad M keep × Fin 2) ⊕ Fin (M.card%4/2))

def Slot {M : Finset (Fin k)} {keep : Fin (M.card/4)→Bool} : Tag M keep→Type
| .inl _ => Fin 4
| .inr _ => Fin 2

instance {M : Finset (Fin k)} {keep : Fin (M.card/4)→Bool} (t : Tag M keep) : Fintype (Slot t) := by
  cases t <;> exact inferInstanceAs (Fintype (Fin _))

instance {M : Finset (Fin k)} {keep : Fin (M.card/4)→Bool} (t : Tag M keep) : DecidableEq (Slot t) := by
  cases t <;> exact inferInstanceAs (DecidableEq (Fin _))

instance (M : Finset (Fin k)) (keep : Fin (M.card/4)→Bool) : Fintype (Good M keep) := by unfold Good; infer_instance
instance (M : Finset (Fin k)) (keep : Fin (M.card/4)→Bool) : Fintype (Bad M keep) := by unfold Bad; infer_instance
instance (M : Finset (Fin k)) (keep : Fin (M.card/4)→Bool) : DecidableEq (Good M keep) := by unfold Good; infer_instance
instance (M : Finset (Fin k)) (keep : Fin (M.card/4)→Bool) : DecidableEq (Bad M keep) := by unfold Bad; infer_instance

def tailIndex {N : ℕ} (t : Fin (N%4/2)) (i : Fin 2) : Fin (N%4) :=
  ⟨2*t.val+i.val,by have :=t.isLt;have :=i.isLt;omega⟩

theorem tailIndex_inj (N : ℕ) : Function.Injective (fun p : Fin (N%4/2)×Fin 2=>tailIndex p.1 p.2) := by
  intro p q he
  have hh:=congrArg Fin.val he
  change 2*p.1.val+p.2.val=2*q.1.val+q.2.val at hh
  have :=p.2.isLt;have :=q.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem tailIndex_surj (N : ℕ) (he : Even N) :
    Function.Surjective (fun p : Fin (N%4/2)×Fin 2=>tailIndex p.1 p.2) := by
  intro i
  obtain h|h:=even_tail N he
  · have :=i.isLt;omega
  · let p : Fin (N%4/2)×Fin 2 := (⟨i.val/2,by have :=i.isLt;omega⟩,⟨i.val%2,by omega⟩)
    exact ⟨p,Fin.ext (by dsimp [p,tailIndex];omega)⟩

noncomputable def tailRaw (M : Finset (Fin k)) (σ : Equiv.Perm M)
    (t : Fin (M.card%4/2)) (i : Fin 2) : Fin k :=
  assignedTail M σ (tailIndex t i)

theorem tailRaw_inj (M : Finset (Fin k)) (σ : Equiv.Perm M) (t : Fin (M.card%4/2)) :
    Function.Injective (tailRaw M σ t) := by
  intro i j he
  have hh : tailIndex t i=tailIndex t j := tail_inj M σ he
  exact congrArg Prod.snd (tailIndex_inj M.card (a₁:=(t,i)) (a₂:=(t,j)) hh)

noncomputable def tailSwap (M : Finset (Fin k)) (σ : Equiv.Perm M) (t : Fin (M.card%4/2)) : Bool :=
  decide (tailRaw M σ t 1<tailRaw M σ t 0)

def swapBit (s : Bool) (i : Fin 2) : Fin 2 := if s then i+1 else i

theorem swapBit_bij : ∀ b : Bool,Function.Bijective (swapBit b) := by decide

noncomputable def tailSorted (M : Finset (Fin k)) (σ : Equiv.Perm M)
    (t : Fin (M.card%4/2)) (i : Fin 2) : Fin k :=
  tailRaw M σ t (swapBit (tailSwap M σ t) i)

theorem tailSorted_order (M : Finset (Fin k)) (σ : Equiv.Perm M) (t : Fin (M.card%4/2)) :
    tailSorted M σ t 0<tailSorted M σ t 1 := by
  have hn : tailRaw M σ t 1≠tailRaw M σ t 0 := fun h=>(by decide : (1:Fin 2)≠0) (tailRaw_inj M σ t h)
  unfold tailSorted tailSwap swapBit
  by_cases h : tailRaw M σ t 1<tailRaw M σ t 0
  · simp [h]
  · simp [h]
    exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hn)

theorem repairRole_bij : ∀ sw : Fin 2→Bool,Function.Bijective (fun p : Fin 2×Fin 2=>repairRole sw p.1 p.2) := by decide

/-- A slot index maps to exactly one original four-group role or tail
position, independently of its red/blue edge. -/
noncomputable def slotPosition (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool) :
    (Σ t : Tag M keep,Slot t)→(Fin (M.card/4)×Fin 4)⊕Fin (M.card%4)
| ⟨.inl g,i⟩ => .inl (g.val,i)
| ⟨.inr (.inl (g,z)),i⟩ => .inl (g.val,repairRole (sorting (groupLabel M σ g.val)) z i)
| ⟨.inr (.inr t),i⟩ => .inr (tailIndex t (swapBit (tailSwap M σ t) i))

theorem slotPosition_inj (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool) :
    Function.Injective (slotPosition M σ keep) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ he
  rcases p with p|p <;> rcases q with q|q
  · have h : (p.val,i)=(q.val,j) := Sum.inl.inj he
    have hP : p=q := Subtype.ext (congrArg Prod.fst h)
    subst q
    have hI : i=j := congrArg Prod.snd h
    subst j
    rfl
  · rcases q with ⟨q,z⟩|q
    · have h := Sum.inl.inj he
      have hG : p.val=q.val := congrArg Prod.fst h
      have hT:=p.property
      rw [hG,q.property] at hT
      contradiction
    · simp [slotPosition] at he
  · rcases p with ⟨p,z⟩|p
    · have h:=Sum.inl.inj he
      have hG : p.val=q.val := congrArg Prod.fst h
      have hF:=p.property
      rw [hG,q.property] at hF
      contradiction
    · simp [slotPosition] at he
  · rcases p with ⟨p,z⟩|p <;> rcases q with ⟨q,w⟩|q
    · have h := Sum.inl.inj he
      have hG : p=q := Subtype.ext (congrArg Prod.fst h)
      subst q
      have hR := congrArg Prod.snd h
      have hz : (z,i)=(w,j) := (repairRole_bij (sorting (groupLabel M σ p.val))).injective hR
      cases hz
      rfl
    · simp [slotPosition] at he
    · simp [slotPosition] at he
    · have h := Sum.inr.inj he
      have hp := tailIndex_inj M.card (a₁:=(p,swapBit (tailSwap M σ p) i)) (a₂:=(q,swapBit (tailSwap M σ q) j)) h
      have hP : p=q := congrArg Prod.fst hp
      subst q
      have hI : i=j := (swapBit_bij (tailSwap M σ p)).injective (congrArg Prod.snd hp)
      subst j
      rfl

theorem slotPosition_surj (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (he : Even M.card) : Function.Surjective (slotPosition M σ keep) := by
  intro p
  rcases p with ⟨g,i⟩|i
  · cases h : keep g
    · obtain ⟨⟨z,j⟩,hj⟩:=(repairRole_bij (sorting (groupLabel M σ g))).surjective i
      refine ⟨⟨.inr (.inl (⟨g,h⟩,z)),j⟩,?_⟩
      change Sum.inl (g,repairRole (sorting (groupLabel M σ g)) z j)=Sum.inl (g,i)
      change repairRole (sorting (groupLabel M σ g)) z j=i at hj
      rw [hj]
    · exact ⟨⟨.inl ⟨g,h⟩,i⟩,rfl⟩
  · obtain ⟨⟨t,j⟩,hj⟩:=tailIndex_surj M.card he i
    obtain ⟨l,hl⟩:=(swapBit_bij (tailSwap M σ t)).surjective j
    refine ⟨⟨.inr (.inr t),l⟩,?_⟩
    change Sum.inr (tailIndex t (swapBit (tailSwap M σ t) l))=Sum.inr i
    change tailIndex t j=i at hj
    rw [hl,hj]

noncomputable def pairOfSlot (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (p : Σ t : Tag M keep,Slot t) : Fin k :=
  match slotPosition M σ keep p with
  | .inl q => assignedGroup M σ q
  | .inr i => assignedTail M σ i

theorem pairOfSlot_inj (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool) :
    Function.Injective (pairOfSlot M σ keep) := by
  intro p q he
  apply slotPosition_inj M σ keep
  unfold pairOfSlot at he
  cases hp : slotPosition M σ keep p <;> cases hq : slotPosition M σ keep q <;> rw [hp,hq] at he
  · exact congrArg Sum.inl (group_inj M σ he)
  · exact False.elim (assigned_disjoint M σ _ _ he)
  · exact False.elim (assigned_disjoint M σ _ _ he.symm)
  · exact congrArg Sum.inr (tail_inj M σ he)

theorem pairOfSlot_onto (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (hm : Even M.card) (x : Fin k) : x∈M ↔ ∃ p,pairOfSlot M σ keep p=x := by
  constructor
  · intro hx
    obtain ⟨q,hq⟩|⟨i,hi⟩:=(assigned_partition M σ x).mp hx
    · obtain ⟨p,hp⟩:=slotPosition_surj M σ keep hm (.inl q)
      exact ⟨p,by unfold pairOfSlot;rw [hp];exact hq⟩
    · obtain ⟨p,hp⟩:=slotPosition_surj M σ keep hm (.inr i)
      exact ⟨p,by unfold pairOfSlot;rw [hp];exact hi⟩
  · rintro ⟨p,rfl⟩
    apply (assigned_partition M σ _).mpr
    unfold pairOfSlot
    cases slotPosition M σ keep p
    · left; exact ⟨_,rfl⟩
    · right; exact ⟨_,rfl⟩

#print axioms tailIndex_inj
#print axioms tailIndex_surj
#print axioms tailSorted_order
#print axioms repairRole_bij
#print axioms slotPosition_inj
#print axioms slotPosition_surj
#print axioms pairOfSlot_inj
#print axioms pairOfSlot_onto
end MixedFamilyIndex
