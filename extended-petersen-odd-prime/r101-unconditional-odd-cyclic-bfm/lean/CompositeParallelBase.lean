/- SPDX-License-Identifier: MIT -/
import CompositeColoredGrid

namespace CompositeParallelBase
open CompositeColoredGrid

theorem nextIndex_val {m : ℕ} (x : Fin m) : (nextIndex x).val=if x.val+1=m then 0 else x.val+1 := by
  change (x.val+1)%m=if x.val+1=m then 0 else x.val+1
  split
  · rename_i h; rw [h,Nat.mod_self]
  · rename_i h; exact Nat.mod_eq_of_lt (by have := x.isLt; omega)

theorem nextIndex_bijective (m : ℕ) : Function.Bijective (@nextIndex m) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  have he := congrArg Fin.val h
  rw [nextIndex_val,nextIndex_val] at he
  apply Fin.ext
  split at he <;> split at he <;> omega

def pcol {m : ℕ} (i : Fin (1*m)) : Fin m := ⟨i.val,by simpa only [one_mul] using i.isLt⟩

theorem pcol_bijective (m : ℕ) : Function.Bijective (@pcol m) := by
  constructor
  · intro x y h; exact Fin.ext (congrArg (fun z : Fin m => z.val) h)
  · intro j; exact ⟨⟨j.val,by simpa only [one_mul] using j.isLt⟩,Fin.ext rfl⟩

theorem pcol_next {m : ℕ} (i : Fin (1*m)) : pcol (nextIndex i)=nextIndex (pcol i) := by
  apply Fin.ext
  simp [pcol,nextIndex]

def pvert {m : ℕ} (i : Fin (1*m)) : Vertex 1 m := (0,pcol i)

theorem pvert_bijective (m : ℕ) : Function.Bijective (@pvert m) := by
  constructor
  · intro i j h
    exact (pcol_bijective m).injective (congrArg Prod.snd h)
  · rintro ⟨r,j⟩
    obtain ⟨i,hi⟩ := (pcol_bijective m).surjective j
    exact ⟨i,Prod.ext (Fin.ext (by have := r.isLt; omega)) hi⟩

def origin {m : ℕ} (back dir : Bool) (j : Fin m) : Fin m :=
  if back && dir then nextIndex j else j

theorem origin_bijective (m : ℕ) (back dir : Bool) : Function.Bijective (@origin m back dir) := by
  cases back <;> cases dir
  · exact Function.bijective_id
  · exact Function.bijective_id
  · exact Function.bijective_id
  · exact nextIndex_bijective m

def select {m : ℕ} (second : Bool) (i : Fin (1*m)) : Bool :=
  decide (i.val=0) != second

def ptag {m : ℕ} (back second : Bool) (i : Fin (1*m)) : Tag 1 m :=
  (select second i,(0,origin back (select second i) (pcol i)))

theorem ptag_injective (m : ℕ) (back second : Bool) : Function.Injective (@ptag m back second) := by
  intro i j h
  have hd := congrArg Prod.fst h
  change select second i=select second j at hd
  have hc := congrArg (fun x : Tag 1 m => x.2.2) h
  change origin back (select second i) (pcol i)=origin back (select second j) (pcol j) at hc
  rw [←hd] at hc
  exact (pcol_bijective m).injective ((origin_bijective m back _).injective hc)

theorem ptag_disjoint (m : ℕ) (back : Bool) (i j : Fin (1*m)) : ptag back false i ≠ ptag back true j := by
  intro he
  have hd := congrArg Prod.fst he
  change select false i=select true j at hd
  have hc := congrArg (fun x : Tag 1 m => x.2.2) he
  change origin back (select false i) (pcol i)=origin back (select true j) (pcol j) at hc
  rw [←hd] at hc
  have hij := (pcol_bijective m).injective ((origin_bijective m back _).injective hc)
  subst j
  unfold select at hd
  cases h : decide (i.val=0) <;> simp [h] at hd

theorem ptag_cover (m : ℕ) (back : Bool) (e : Tag 1 m) :
    (∃ i,ptag back false i=e) ∨ (∃ i,ptag back true i=e) := by
  rcases e with ⟨dir,r,j⟩
  obtain ⟨p,hp⟩ := (origin_bijective m back dir).surjective j
  obtain ⟨i,hi⟩ := (pcol_bijective m).surjective p
  have hr : (0:Fin 1)=r := Fin.ext (by have := r.isLt; omega)
  have htag (second : Bool) (h : select second i=dir) : ptag back second i=(dir,r,j) := by
    unfold ptag
    rw [h,hi,hp,hr]
  by_cases h : select false i=dir
  · exact Or.inl ⟨i,htag false h⟩
  · right
    refine ⟨i,htag true ?_⟩
    unfold select at h ⊢
    cases dir <;> cases hd : decide (i.val=0) <;> simp [hd] at h ⊢

theorem ptag_incidence {m : ℕ} (_hm : 3 ≤ m) (c : Fin m) (back second : Bool)
    (hc : if back then c.val+1=m else c.val=1) (i : Fin (1*m)) :
    edgeRep c (ptag back second i)=s(pvert i,pvert (nextIndex i)) := by
  let j:=pcol i
  have hn : pcol (nextIndex i)=nextIndex j := pcol_next i
  change edgeRep c (select second i,(0,origin back (select second i) j))=s((0,j),(0,pcol (nextIndex i)))
  rw [hn]
  cases hd : select second i
  · simp [edgeRep,origin,step_column]
  · cases back
    · simp only [Bool.false_eq_true,if_false] at hc
      rw [show origin false true j=j by rfl]
      unfold edgeRep
      rw [step_wrap c (0,j) (by rfl)]
      apply congrArg (fun v : Vertex 1 m => s((0,j),v))
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change (j.val+c.val)%m=(j.val+1)%m
        rw [hc]
    · simp only [if_true] at hc
      rw [show origin true true j=nextIndex j by rfl]
      unfold edgeRep
      rw [step_wrap c (0,nextIndex j) (by rfl),Sym2.eq_iff]
      right
      refine ⟨rfl,?_⟩
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change ((nextIndex j).val+c.val)%m=j.val
        rw [nextIndex_val]
        split
        · rename_i h
          simp only [zero_add]
          rw [Nat.mod_eq_of_lt c.isLt]
          omega
        · rename_i h
          rw [show j.val+1+c.val=j.val+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]

def parallelCycle (m : ℕ) (hm:3 ≤ m) (c : Fin m) (back second : Bool)
    (hc : if back then c.val+1=m else c.val=1) : GridCycle 1 m c :=
  ⟨pvert,ptag back second,pvert_bijective m,ptag_injective m back second,ptag_incidence hm c back second hc⟩

def parallelBase (m : ℕ) (hm:3 ≤ m) (c : Fin m) (back : Bool)
    (hc : if back then c.val+1=m else c.val=1) : ColoredPair 1 m c :=
  ⟨parallelCycle m hm c back false hc,parallelCycle m hm c back true hc,
    ptag_disjoint m back,ptag_cover m back⟩

theorem parallelBothSeams (m : ℕ) (hm:3 ≤ m) (c : Fin m) (back : Bool)
    (hc : if back then c.val+1=m else c.val=1) :
    HasHSeam (parallelBase m hm c back hc).first ∧ HasHSeam (parallelBase m hm c back hc).second := by
  constructor
  · refine ⟨⟨0,by omega⟩,?_⟩
    simp [parallelBase,parallelCycle,ptag,select]
  · refine ⟨⟨1,by omega⟩,?_⟩
    simp [parallelBase,parallelCycle,ptag,select]

#print axioms nextIndex_val
#print axioms nextIndex_bijective
#print axioms pcol_bijective
#print axioms pcol_next
#print axioms pvert_bijective
#print axioms origin_bijective
#print axioms ptag_injective
#print axioms ptag_disjoint
#print axioms ptag_cover
#print axioms ptag_incidence
#print axioms parallelBothSeams
end CompositeParallelBase
