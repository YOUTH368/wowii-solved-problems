/- SPDX-License-Identifier: MIT -/
import SortedCutOrder
import ZeroShiftRowPath
namespace ZeroShiftBCuts
open Finset
open ZeroShiftRowPath SortedCutOrder
variable {L l t:ℕ}

def bList (L l t:ℕ) (h:L=2*l+3) (i:Fin (2*l)) : Fin L :=
  ⟨if i.val<t-1 then i.val+1 else i.val+2,by have:=i.isLt; split <;> omega⟩

theorem bList_strict (h:L=2*l+3) : StrictMono (bList L l t h) := by
  intro i j hij
  change i.val<j.val at hij
  change (if i.val<t-1 then i.val+1 else i.val+2) < (if j.val<t-1 then j.val+1 else j.val+2)
  split <;> split <;> omega

theorem bList_mem (h:L=2*l+3) (ht:3≤t) (_htL:t+1<L) (i:Fin (2*l)) :
    (bList L l t h i).val∈BCut L t := by
  simp only [BCut,mem_union,mem_Icc,bList]
  have hi:=i.isLt
  split <;> omega

theorem bList_surj (h:L=2*l+3) (ht:3≤t) (htL:t+1<L) {j:ℕ} (hj:j∈BCut L t) :
    ∃i:Fin (2*l),(bList L l t h i).val=j := by
  simp only [BCut,mem_union,mem_Icc] at hj
  rcases hj with hj|hj
  · let i:Fin (2*l):=⟨j-1,by omega⟩
    exact ⟨i,by simp [bList,i,show j-1<t-1 by omega];omega⟩
  · let i:Fin (2*l):=⟨j-2,by omega⟩
    exact ⟨i,by simp [bList,i,show ¬j-2<t-1 by omega];omega⟩

theorem bList_label (h:L=2*l+3) (ht:3≤t) (ho:t%2=1) (i:Fin (2*l)) :
    label t (bList L l t h i).val=i.val%2 := by
  by_cases hi:i.val<t-1
  · change label t (if i.val<t-1 then i.val+1 else i.val+2)=_
    rw [if_pos hi]
    unfold label
    rw [if_pos (by omega)]
    omega
  · change label t (if i.val<t-1 then i.val+1 else i.val+2)=_
    rw [if_neg hi]
    unfold label
    rw [if_neg (by omega)]
    omega

variable [NeZero l] [NeZero L]
omit [NeZero L] in
def cuts (h:L=2*l+3) : VerticalGrid.Cuts L l :=
  SortedCutOrder.cuts (bList L l t h) (bList_strict h)

omit [NeZero L] in
theorem cut0_label (h:L=2*l+3) (ht:3≤t) (ho:t%2=1) (j:ZMod l) :
    label t ((cuts (t:=t) h).s0 j).val=0 := by
  simp only [cuts,SortedCutOrder.cuts,SortedCutOrder.start0,SortedCutOrder.start_val]
  rw [bList_label h ht ho]
  change (2*j.val)%2=0
  omega

omit [NeZero L] in
theorem cut1_label (h:L=2*l+3) (ht:3≤t) (ho:t%2=1) (j:ZMod l) :
    label t ((cuts (t:=t) h).s1 j).val=1 := by
  simp only [cuts,SortedCutOrder.cuts,SortedCutOrder.start1,SortedCutOrder.start_val]
  rw [bList_label h ht ho]
  change (2*j.val+1)%2=1
  omega

theorem bcut_connected (h:L=2*l+3) (d:ℕ) (hd:2≤d) :
    ∀x y:VerticalGrid.V d L,Relation.EqvGen (VerticalGrid.Adj (cuts (t:=t) h)) x y :=
  VerticalGrid.connected _ hd (NeZero.pos _) (NeZero.pos _)

#print axioms bList_strict
#print axioms bList_mem
#print axioms bList_surj
#print axioms bList_label
#print axioms cut0_label
#print axioms cut1_label
#print axioms bcut_connected
end ZeroShiftBCuts
