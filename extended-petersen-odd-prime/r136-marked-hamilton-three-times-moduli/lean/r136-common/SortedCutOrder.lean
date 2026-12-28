/- SPDX-License-Identifier: MIT -/
import VerticalGrid
namespace SortedCutOrder
open Finset VerticalGrid
variable {l L:ℕ} [NeZero l] [NeZero L]

def evenIndex (j:ZMod l) : Fin (2*l) := ⟨2*j.val,by have := j.val_lt; omega⟩
def oddIndex (j:ZMod l) : Fin (2*l) := ⟨2*j.val+1,by have := j.val_lt; omega⟩

def start0 (v:Fin (2*l)→Fin L) (j:ZMod l) : ZMod L := (v (evenIndex j)).val
def start1 (v:Fin (2*l)→Fin L) (j:ZMod l) : ZMod L := (v (oddIndex j)).val

omit [NeZero l] [NeZero L] in
theorem start_val (v:Fin (2*l)→Fin L) (j:Fin (2*l)) :
    ((v j).val:ZMod L).val=(v j).val := ZMod.val_natCast_of_lt (v j).isLt

omit [NeZero L] in
theorem starts_disjoint (v:Fin (2*l)→Fin L) (hv:StrictMono v) :
    Disjoint (univ.image (start0 v)) (univ.image (start1 v)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,_,hj⟩:=mem_image.mp hx
  obtain ⟨k,_,hk⟩:=mem_image.mp hy
  have he:=congrArg ZMod.val (hj.trans hk.symm)
  simp only [start0,start1,start_val] at he
  have hidx := hv.injective (Fin.ext he)
  have hval:=congrArg Fin.val hidx
  change 2*j.val=2*k.val+1 at hval
  omega

omit [NeZero L] in
theorem cast_mem_range (v:Fin (2*l)→Fin L) {x:ZMod L}
    (hx:x∈univ.image (start0 v) ∪ univ.image (start1 v)) :
    ∃ i:Fin (2*l),x.val=(v i).val := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨j,_,rfl⟩:=mem_image.mp h
    exact ⟨evenIndex j,start_val v _⟩
  · obtain ⟨j,_,rfl⟩:=mem_image.mp h
    exact ⟨oddIndex j,start_val v _⟩

omit [NeZero L] in
theorem gap_linear (v:Fin (2*l)→Fin L) (hv:StrictMono v)
    (i j:Fin (2*l)) (hij:j.val=i.val+1) :
    ∃t:ℕ,((v j).val:ZMod L)=((v i).val:ZMod L)+((t+1:ℕ):ZMod L) ∧
    ∀u < t,((v i).val:ZMod L)+1+(u:ZMod L)∉univ.image (start0 v)∪univ.image (start1 v) := by
  have hlt : (v i).val<(v j).val:=hv (by change i.val<j.val; omega)
  let t:ℕ:=(v j).val-(v i).val-1
  refine ⟨t,?_,?_⟩
  · have he : (v i).val+(t+1)=(v j).val:=by dsimp [t]; omega
    rw [←Nat.cast_add,he]
  · intro u hu he
    have hbound : (v i).val+1+u<L:=by
      dsimp [t] at hu
      have := (v j).isLt
      omega
    obtain ⟨k,hk⟩:=cast_mem_range v he
    have hval : (v k).val=(v i).val+1+u := by
      rw [←hk,←Nat.cast_one,←Nat.cast_add,←Nat.cast_add,ZMod.val_natCast_of_lt hbound]
    have hl : i<k:=by
      by_contra! h
      have hh : (v k).val≤(v i).val:=hv.monotone h
      omega
    have hr : k<j:=by
      by_contra! h
      have hh : (v j).val≤(v k).val:=hv.monotone h
      dsimp [t] at hu
      omega
    change i.val<k.val at hl
    change k.val<j.val at hr
    omega

omit [NeZero L] in
theorem gap_wrap (v:Fin (2*l)→Fin L) (hv:StrictMono v)
    (i j:Fin (2*l)) (hi:i.val+1=2*l) (hj:j.val=0) :
    ∃t:ℕ,((v j).val:ZMod L)=((v i).val:ZMod L)+((t+1:ℕ):ZMod L) ∧
    ∀u < t,((v i).val:ZMod L)+1+(u:ZMod L)∉univ.image (start0 v)∪univ.image (start1 v) := by
  let t:ℕ:=L-(v i).val-1+(v j).val
  have hvi := (v i).isLt
  have hvj := (v j).isLt
  have he : (v i).val+(t+1)=L+(v j).val:=by dsimp [t]; omega
  refine ⟨t,?_,?_⟩
  · rw [←Nat.cast_add,he,Nat.cast_add,ZMod.natCast_self,zero_add]
  · intro u hu hmem
    obtain ⟨k,hk⟩:=cast_mem_range v hmem
    have hvk := (v k).isLt
    have hmin : (v j).val≤(v k).val := hv.monotone (by change j.val≤k.val; omega)
    have hmax : (v k).val≤(v i).val := hv.monotone (by change k.val ≤ i.val; have := k.isLt; omega)
    have hh : (((v i).val+1+u:ℕ):ZMod L).val=(v k).val := by
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
      exact hk
    rw [ZMod.val_natCast] at hh
    by_cases hsmall:(v i).val+1+u<L
    · rw [Nat.mod_eq_of_lt hsmall] at hh
      omega
    · have hless : (v i).val+1+u-L<L:=by dsimp [t] at hu; omega
      have hm : ((v i).val+1+u)%L=(v i).val+1+u-L:=by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt hless]
      rw [hm] at hh
      dsimp [t] at hu
      omega

omit [NeZero L] in
/-- Strictly ordered even-length list, alternating labels 0 and 1.
All inter-cut gap witnesses in the vertical grid are produced explicitly. -/
def cuts (v:Fin (2*l)→Fin L) (hv:StrictMono v) : Cuts L l := by
  refine ⟨start0 v,start1 v,starts_disjoint v hv,?_,?_⟩
  · intro j
    exact gap_linear v hv (evenIndex j) (oddIndex j) rfl
  · intro j
    have hj := j.val_lt
    by_cases h:j.val+1<l
    · have hval:(j+1).val=j.val+1 := by
        have hh : ((j.val+1:ℕ):ZMod l)=j+1:=by simp
        rw [←hh,ZMod.val_natCast_of_lt h]
      exact gap_linear v hv (oddIndex j) (evenIndex (j+1)) (by simp [evenIndex,oddIndex,hval];omega)
    · have hlast:j.val+1=l:=by omega
      have hzero : j+1=0 := by
        rw [←ZMod.natCast_zmod_val j,←Nat.cast_one,←Nat.cast_add,hlast,ZMod.natCast_self]
      apply gap_wrap v hv (oddIndex j) (evenIndex (j+1))
      · change 2*j.val+1+1=2*l
        omega
      · simp [evenIndex,hzero]

theorem sorted_connected (v:Fin (2*l)→Fin L) (hv:StrictMono v) (hd:2≤d) :
    ∀x y:V d L,Relation.EqvGen (Adj (cuts v hv)) x y :=
  VerticalGrid.connected _ hd (NeZero.pos L) (NeZero.pos l)

#print axioms starts_disjoint
#print axioms gap_linear
#print axioms gap_wrap
#print axioms cuts
#print axioms sorted_connected
end SortedCutOrder
