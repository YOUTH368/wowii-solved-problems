/- SPDX-License-Identifier: MIT -/
import Std
namespace AssignmentPrices

variable {C E : Type} [DecidableEq C]

def incomingChoices (dst : E→C) (es : List E) (c : C) : List (Option E) :=
  none::(es.filter (fun e=>decide (dst e=c))).map some

theorem incomingChoices_length (dst : E→C) (es : List E) (c : C) :
    (incomingChoices dst es c).length=(es.filter (fun e=>decide (dst e=c))).length+1 := by
  simp [incomingChoices]

theorem incomingChoices_mem (dst : E→C) (es : List E) (c : C) (p : Option E) :
    p∈incomingChoices dst es c ↔ ∀ e,p=some e→e∈es ∧ dst e=c := by
  cases p with
  | none=>simp [incomingChoices]
  | some e=>simp [incomingChoices,List.mem_map,List.mem_filter]

def parentLists (dst : E→C) (es : List E) : List C→List (List (C×Option E))
  | []=>[[]]
  | c::cs=>(incomingChoices dst es c).flatMap (fun p=>
      (parentLists dst es cs).map (fun rest=>(c,p)::rest))

theorem parentLists_complete (dst : E→C) (es : List E) (cs : List C)
    (p : C→Option E) (hp : ∀ c∈cs,∀ e,p c=some e→e∈es ∧ dst e=c) :
    cs.map (fun c=>(c,p c))∈parentLists dst es cs := by
  induction cs with
  | nil=>simp [parentLists]
  | cons c cs ih=>
    exact List.mem_flatMap.mpr ⟨p c,(incomingChoices_mem dst es c _).mpr (hp c List.mem_cons_self),
      List.mem_map.mpr ⟨_,ih (fun c hc=>hp c (List.mem_cons_of_mem _ hc)),rfl⟩⟩

theorem parentLists_length_bound (dst : E→C) (es : List E) (cs : List C) (M : Nat)
    (hm : ∀ c∈cs,(es.filter (fun e=>decide (dst e=c))).length≤M) :
    (parentLists dst es cs).length≤(M+1)^cs.length := by
  induction cs with
  | nil=>simp [parentLists]
  | cons c cs ih=>
    have h₁ : (incomingChoices dst es c).length≤M+1 := by
      rw [incomingChoices_length]
      exact Nat.add_le_add_right (hm c List.mem_cons_self) 1
    have h₂ := ih (fun c hc=>hm c (List.mem_cons_of_mem _ hc))
    have he : ∀ (ps : List (Option E)),
      (ps.flatMap (fun p=>(parentLists dst es cs).map (fun rest=>(c,p)::rest))).length=
        ps.length*(parentLists dst es cs).length := by
      intro ps
      induction ps with
      | nil=>simp
      | cons p ps ihp=>simp [ihp,Nat.add_mul,Nat.add_comm]
    rw [parentLists,he,List.length_cons,Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul h₁ h₂) (by rw [Nat.mul_comm]; exact Nat.le_refl _)

def decodeParent (ps : List (C×Option E)) (c : C) : Option E :=
  match ps with
  | []=>none
  | (d,p)::rest=>if c=d then p else decodeParent rest c

theorem decodeParent_of_map (cs : List C) (p : C→Option E) (c : C) (hc : c∈cs) :
    decodeParent (cs.map (fun d=>(d,p d))) c=p c := by
  induction cs with
  | nil=>simp at hc
  | cons d ds ih=>
    by_cases h : c=d
    · subst d; simp [decodeParent]
    · have h' : c∈ds := by simpa [h] using hc
      simp [decodeParent,h,ih h']

/-- Fuelled evaluation is defined even for choices containing cycles:
these extra arbitrary prices are harmless for weak assignment duality. -/
def evalParent (src : E→C) (w : E→Int) (p : C→Option E) : Nat→C→Int
  | 0,_ =>0
  | n+1,c=>match p c with
    | none=>0
    | some e=>evalParent src w p n (src e)+w e

omit [DecidableEq C] in theorem evalParent_exact (src : E→C) (w : E→Int) (p : C→Option E)
    (price : C→Int) (rank : C→Nat)
    (he : ∀ c,price c=match p c with | none=>0 | some e=>price (src e)+w e)
    (hr : ∀ c e,p c=some e→rank (src e)<rank c)
    (fuel : Nat) (c : C) (hc : rank c<fuel) :
    evalParent src w p fuel c=price c := by
  induction fuel generalizing c with
  | zero=>omega
  | succ n ih=>
    cases hp : p c with
    | none=>
      have h:=he c
      rw [hp] at h
      simp [evalParent,hp,h]
    | some e=>
      have h:=he c
      rw [hp] at h
      have hlt:=hr c e hp
      have h' := ih (src e) (by omega)
      simp [evalParent,hp,h',h]

def parentPrices (src dst : E→C) (w : E→Int) (cs : List C) (es : List E) :
    List (C→Int) :=
  (parentLists dst es cs).map (fun ps=>evalParent src w (decodeParent ps) cs.length)

theorem parentPrices_bound (src dst : E→C) (w : E→Int) (cs : List C) (es : List E) (M : Nat)
    (hm : ∀ c∈cs,(es.filter (fun e=>decide (dst e=c))).length≤M) :
    (parentPrices src dst w cs es).length≤(M+1)^cs.length := by
  simpa [parentPrices] using parentLists_length_bound dst es cs M hm

/-- Any price potential satisfying tight predecessor equations with a
strictly decreasing finite rank is a member of the finite candidate set.
The candidates depend only on the universal edge list, not the assignment. -/
theorem parentPrices_complete (src dst : E→C) (w : E→Int) (cs : List C) (es : List E)
    (hall : ∀ c,c∈cs) (p : C→Option E) (price : C→Int) (rank : C→Nat)
    (hp : ∀ c e,p c=some e→e∈es ∧ dst e=c)
    (he : ∀ c,price c=match p c with | none=>0 | some e=>price (src e)+w e)
    (hr : ∀ c e,p c=some e→rank (src e)<rank c)
    (hbound : ∀ c,rank c<cs.length) :
    price∈parentPrices src dst w cs es := by
  let ps := cs.map (fun c=>(c,p c))
  have hm : ps∈parentLists dst es cs := parentLists_complete dst es cs p (fun c _=>hp c)
  have hd : decodeParent ps=p := funext (fun c=>decodeParent_of_map cs p c (hall c))
  refine List.mem_map.mpr ⟨ps,hm,?_⟩
  rw [hd]
  funext c
  exact evalParent_exact src w p price rank he hr _ c (hbound c)

#print axioms incomingChoices_mem
#print axioms parentLists_complete
#print axioms parentLists_length_bound
#print axioms evalParent_exact
#print axioms parentPrices_bound
#print axioms parentPrices_complete
end AssignmentPrices
