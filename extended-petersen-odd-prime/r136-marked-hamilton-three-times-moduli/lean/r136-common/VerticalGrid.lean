/- SPDX-License-Identifier: MIT -/
import CyclicCutSegments
namespace VerticalGrid
open Finset Relation CyclicCutSegments PortConnectivity

variable {L l d:ℕ}
structure Cuts (L l:ℕ) [NeZero l] where
  s0 : ZMod l→ZMod L
  s1 : ZMod l→ZMod L
  disjoint : Disjoint (univ.image s0) (univ.image s1)
  gap01 : ∀j,∃t:ℕ,s1 j=s0 j+((t+1:ℕ):ZMod L) ∧
    ∀u < t,s0 j+1+(u:ZMod L)∉univ.image s0 ∪ univ.image s1
  gap10 : ∀j,∃t:ℕ,s0 (j+1)=s1 j+((t+1:ℕ):ZMod L) ∧
    ∀u < t,s1 j+1+(u:ZMod L)∉univ.image s0 ∪ univ.image s1

variable [NeZero l]
def C0 (C:Cuts L l) : Finset (ZMod L) := univ.image C.s0
def C1 (C:Cuts L l) : Finset (ZMod L) := univ.image C.s1
def allCut (C:Cuts L l) := C0 C ∪ C1 C
abbrev V (d L:ℕ) := Fin d × ZMod L
def colCut (C:Cuts L l) (d i:ℕ) : Finset (ZMod L) :=
  if i=0 then C0 C else if i+1=d then C1 C else allCut C

def P0 (C:Cuts L l) (p:ZMod l×Bool) : ZMod L :=
  if p.2 then C.s0 p.1+1 else C.s0 p.1
def P1 (C:Cuts L l) (p:ZMod l×Bool) : ZMod L :=
  if p.2 then C.s1 p.1 else C.s1 (p.1-1)+1

def outgoing (C:Cuts L l) (i:ℕ) (p:ZMod l×Bool) := if i%2=0 then P0 C p else P1 C p

def Adj (C:Cuts L l) (x y:V d L) : Prop :=
  (x.1=y.1 ∧ Retained L (colCut C d x.1.val) x.2 y.2) ∨
  (y.1.val=x.1.val+1 ∧ x.2=y.2 ∧ ∃p,x.2=outgoing C x.1.val p)

theorem row_lift (C:Cuts L l) (i:Fin d) (x y:ZMod L) (A:Finset (ZMod L))
    (hsub:colCut C d i.val⊆A) (h:EqvGen (Retained L A) x y) :
    EqvGen (Adj C (d:=d)) (i,x) (i,y) := by
  induction h with
  | rel a b h => exact EqvGen.rel _ _ (Or.inl ⟨rfl,fun ha=>h.1 (hsub ha),h.2⟩)
  | refl a => exact EqvGen.refl _
  | symm a b _ ih => exact EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

theorem all_sub (C:Cuts L l) (d i:ℕ) : colCut C d i⊆allCut C := by
  unfold colCut
  split
  · exact subset_union_left
  · split
    · exact subset_union_right
    · exact Subset.rfl

theorem path01 (C:Cuts L l) (j:ZMod l) :
    EqvGen (Retained L (allCut C)) (C.s0 j+1) (C.s1 j) := by
  obtain ⟨t,he,hn⟩:=C.gap01 j
  rw [he]
  exact between_cuts L (allCut C) _ t hn

theorem path10 (C:Cuts L l) (j:ZMod l) :
    EqvGen (Retained L (allCut C)) (C.s1 j+1) (C.s0 (j+1)) := by
  obtain ⟨t,he,hn⟩:=C.gap10 j
  rw [he]
  exact between_cuts L (allCut C) _ t hn

theorem through (C:Cuts L l) (p:ZMod l×Bool) :
    EqvGen (Retained L (allCut C)) (P0 C p) (P1 C p) := by
  rcases p with ⟨j,b⟩
  cases b
  · have h:=path10 C (j-1)
    simp only [sub_add_cancel] at h
    simpa [P0,P1] using EqvGen.symm _ _ h
  · simpa [P0,P1] using path01 C j

theorem through_col (C:Cuts L l) (i:Fin d) (p:ZMod l×Bool) :
    EqvGen (Adj C (d:=d)) (i,P0 C p) (i,P1 C p) :=
  row_lift C i _ _ (allCut C) (all_sub C d i.val) (through C p)

theorem outgoing_step (C:Cuts L l) (i:Fin d) (p:ZMod l×Bool) :
    EqvGen (Adj C (d:=d)) (i,outgoing C i.val p) (i,outgoing C (i.val+1) p) := by
  by_cases h:i.val%2=0
  · have h' : (i.val+1)%2≠0:=by omega
    simpa [outgoing,h,h'] using through_col C i p
  · have h' : (i.val+1)%2=0:=by omega
    simpa [outgoing,h,h'] using EqvGen.symm _ _ (through_col C i p)

theorem boundary (C:Cuts L l) (i j:Fin d) (hj:j.val=i.val+1) (p:ZMod l×Bool) :
    EqvGen (Adj C (d:=d)) (i,outgoing C i.val p) (j,outgoing C i.val p) :=
  EqvGen.rel _ _ (Or.inr ⟨hj,rfl,p,rfl⟩)

def anchor (C:Cuts L l) (hd:0<d) (p:ZMod l×Bool) : V d L := (⟨0,hd⟩,P0 C p)

theorem to_exit (C:Cuts L l) (hd:0<d) (p:ZMod l×Bool) (i:ℕ) (hi:i<d) :
    EqvGen (Adj C (d:=d)) (anchor C hd p) (⟨i,hi⟩,outgoing C i p) := by
  induction i with
  | zero => simpa [anchor,outgoing] using EqvGen.refl (r:=Adj C (d:=d)) (anchor C hd p)
  | succ i ih =>
    have hprev:i<d:=by omega
    have hb:=boundary C (⟨i,hprev⟩:Fin d) ⟨i+1,hi⟩ rfl p
    -- At the receiving column, use the same port-0/port-1 pair, with parity reversed.
    have hthere : EqvGen (Adj C (d:=d)) (⟨i+1,hi⟩,outgoing C i p)
        (⟨i+1,hi⟩,outgoing C (i+1) p) := by
      by_cases he:i%2=0
      · have hne:(i+1)%2≠0:=by omega
        simpa [outgoing,he,hne] using through_col C (⟨i+1,hi⟩:Fin d) p
      · have he':(i+1)%2=0:=by omega
        simpa [outgoing,he,he'] using EqvGen.symm _ _ (through_col C (⟨i+1,hi⟩:Fin d) p)
    exact EqvGen.trans _ _ _ (ih hprev) (EqvGen.trans _ _ _ hb hthere)

theorem to_port (C:Cuts L l) (hd:0<d) (p:ZMod l×Bool) (i:Fin d) :
    EqvGen (Adj C (d:=d)) (anchor C hd p) (i,P0 C p) ∧
    EqvGen (Adj C (d:=d)) (anchor C hd p) (i,P1 C p) := by
  have h:=to_exit C hd p i.val i.isLt
  have ht:=through_col C i p
  by_cases he:i.val%2=0
  · have h0 : EqvGen (Adj C (d:=d)) (anchor C hd p) (i,P0 C p):=by simpa [outgoing,he] using h
    exact ⟨h0,EqvGen.trans _ _ _ h0 ht⟩
  · have h1 : EqvGen (Adj C (d:=d)) (anchor C hd p) (i,P1 C p) := by simpa [outgoing,he] using h
    exact ⟨EqvGen.trans _ _ _ h1 (EqvGen.symm _ _ ht),h1⟩

theorem cover_ports (C:Cuts L l) (hd:0<d) (hL:0<L) (v:V d L) :
    ∃p,EqvGen (Adj C (d:=d)) v (anchor C hd p) := by
  have h0 : (C0 C).Nonempty:=⟨C.s0 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  have h1 : (C1 C).Nonempty:=⟨C.s1 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  have hne : (colCut C d v.1.val).Nonempty := by
    unfold colCut
    split
    · exact h0
    · split
      · exact h1
      · exact h0.mono subset_union_left
  obtain ⟨w,hw,hp⟩:=reaches_cut L hL (colCut C d v.1.val) hne v.2
  have hpath:=row_lift C v.1 _ _ _ (Subset.rfl) hp
  rcases mem_union.mp (all_sub C d v.1.val hw) with h|h
  · obtain ⟨j,_,rfl⟩:=mem_image.mp h
    have hh: EqvGen (Adj C (d:=d)) (anchor C hd (j,false)) (v.1,C.s0 j) := by
      simpa [P0] using (to_port C hd (j,false) v.1).1
    exact ⟨_,EqvGen.trans _ _ _ hpath (EqvGen.symm _ _ hh)⟩
  · obtain ⟨j,_,rfl⟩:=mem_image.mp h
    have hh: EqvGen (Adj C (d:=d)) (anchor C hd (j,true)) (v.1,C.s1 j) := by
      simpa [P1] using (to_port C hd (j,true) v.1).2
    exact ⟨_,EqvGen.trans _ _ _ hpath (EqvGen.symm _ _ hh)⟩

/-- End columns keep the opposite cuts. This supplies the two pairings in
the contracted port cycle. -/
theorem end_pairings (C:Cuts L l) (hd:2≤d) :
    (∀j,EqvGen (Adj C (d:=d)) (anchor C (by omega) (j,false)) (anchor C (by omega) (j,true))) ∧
    (∀j,EqvGen (Adj C (d:=d)) (anchor C (by omega) (j,true)) (anchor C (by omega) (j+1,false))) := by
  constructor
  · intro j
    let i:Fin d:=⟨d-1,by omega⟩
    have hstay : Retained L (colCut C d i.val) (C.s0 j) (C.s0 j+1) := by
      simp only [Retained,colCut,i,if_neg (show d-1≠0 by omega),if_pos (show d-1+1=d by omega),and_true]
      intro h
      exact disjoint_left.mp C.disjoint (mem_image.mpr ⟨j,mem_univ _,rfl⟩) h
    have h0:EqvGen (Adj C (d:=d)) (anchor C (by omega) (j,false)) (i,C.s0 j) := by
      simpa [P0] using (to_port C (by omega) (j,false) i).1
    have h1:EqvGen (Adj C (d:=d)) (anchor C (by omega) (j,true)) (i,C.s0 j+1) := by
      simpa [P0] using (to_port C (by omega) (j,true) i).1
    have hmid : EqvGen (Adj C (d:=d)) (i,C.s0 j) (i,C.s0 j+1):=
      EqvGen.rel _ _ (Or.inl ⟨rfl,hstay⟩)
    exact EqvGen.trans _ _ _ h0 (EqvGen.trans _ _ _ hmid (EqvGen.symm _ _ h1))
  · intro j
    let i:Fin d:=⟨0,by omega⟩
    have hstay : Retained L (colCut C d i.val) (C.s1 j) (C.s1 j+1) := by
      simp only [Retained,colCut,i,and_true]
      intro h
      exact disjoint_left.mp C.disjoint h (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
    have h0:EqvGen (Adj C (d:=d)) (anchor C (by omega) (j,true)) (i,C.s1 j) := by
      simpa [P1] using (to_port C (by omega) (j,true) i).2
    have h1:EqvGen (Adj C (d:=d)) (anchor C (by omega) (j+1,false)) (i,C.s1 j+1) := by
      simpa [P1,add_sub_cancel_right] using (to_port C (by omega) (j+1,false) i).2
    have hmid : EqvGen (Adj C (d:=d)) (i,C.s1 j) (i,C.s1 j+1):=
      EqvGen.rel _ _ (Or.inl ⟨rfl,hstay⟩)
    exact EqvGen.trans _ _ _ h0 (EqvGen.trans _ _ _ hmid (EqvGen.symm _ _ h1))

theorem connected (C:Cuts L l) (hd:2≤d) (hL:0<L) (hl:0<l) :
    ∀v w:V d L,EqvGen (Adj C) v w :=
  vertical_connected l hl (Adj C) (anchor C (by omega)) (end_pairings C hd).1
    (end_pairings C hd).2 (cover_ports C (by omega) hL)

#print axioms through
#print axioms to_port
#print axioms cover_ports
#print axioms end_pairings
#print axioms connected
end VerticalGrid
