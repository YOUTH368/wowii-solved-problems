/- SPDX-License-Identifier: MIT -/
import TwinHomogeneity

namespace LinearTwinAnchors

def finReps {m : Nat} (E : Fin m → Fin m → Bool) : List (Fin m) :=
  repExec E (List.finRange m) (List.finRange m)

def repValue {m : Nat} (E : Fin m → Fin m → Bool) (u : Fin m) : Fin m :=
  (classOf E (List.finRange m) (finReps E) u).getD u

theorem repValue_mem {m : Nat} (E : Fin m→Fin m→Bool) (u : Fin m) :
    repValue E u∈finReps E := by
  obtain ⟨_,_,_,hc⟩ := repExec_correct E (List.finRange m) (List.finRange m) (List.nodup_finRange m)
  obtain ⟨r,hr,he,_⟩ := classOf_defined E (List.finRange m) (finReps E) hc u (List.mem_finRange _)
  simp [repValue,he,hr]

def finBase {m : Nat} (E : Fin m→Fin m→Bool) (u : Fin m) : Fin (finReps E).length :=
  ⟨(finReps E).idxOf (repValue E u),List.idxOf_lt_length_iff.mpr (repValue_mem E u)⟩

theorem base_eq_iff_rep {m : Nat} (E : Fin m→Fin m→Bool) (u v : Fin m) :
    finBase E u=finBase E v ↔ repValue E u=repValue E v := by
  constructor
  · intro he
    have hu := List.idxOf_lt_length_iff.mpr (repValue_mem E u)
    have hv := List.idxOf_lt_length_iff.mpr (repValue_mem E v)
    have h₁ := List.getElem_idxOf hu
    have h₂ := List.getElem_idxOf hv
    have hi := congrArg Fin.val he
    change (finReps E).idxOf (repValue E u)=(finReps E).idxOf (repValue E v) at hi
    exact h₁.symm.trans ((by congr : (finReps E)[(finReps E).idxOf (repValue E u)]'hu = (finReps E)[(finReps E).idxOf (repValue E v)]'hv).trans h₂)
  · intro h
    apply Fin.ext
    simp [finBase,h]

theorem finBase_eq_iff_twin {m : Nat} (E : Fin m→Fin m→Bool)
    (sym : ∀ u v,E u v=E v u) (u v : Fin m) :
    finBase E u=finBase E v ↔ Twin E (List.finRange m) u v := by
  obtain ⟨hsub,_,hsep,hcov⟩ := repExec_correct E (List.finRange m) (List.finRange m) (List.nodup_finRange m)
  obtain ⟨r,hr,he,_⟩ := classOf_defined E (List.finRange m) (finReps E) hcov u (List.mem_finRange _)
  obtain ⟨s,hs,hf,_⟩ := classOf_defined E (List.finRange m) (finReps E) hcov v (List.mem_finRange _)
  have hiff := classOf_same_iff_twin E sym (List.finRange m) (finReps E) hsub hcov hsep u v
    (List.mem_finRange _) (List.mem_finRange _)
  rw [he,hf,Option.some.injEq] at hiff
  rw [base_eq_iff_rep]
  simpa [repValue,he,hf] using hiff

/-- Encode the homogeneous type adjacency by testing whether any actual
distinct pair from the two classes is adjacent. Singleton diagonal is false. -/
def finTypeAdj {m : Nat} (E : Fin m→Fin m→Bool)
    (i j : Fin (finReps E).length) : Bool :=
  (List.finRange m).any (fun u => (finBase E u == i) &&
    (List.finRange m).any (fun v => (finBase E v == j) && (u != v) && E u v))

theorem finTypeAdj_iff {m : Nat} (E : Fin m→Fin m→Bool)
    (i j : Fin (finReps E).length) :
    finTypeAdj E i j=true ↔
      ∃ u v, finBase E u=i ∧ finBase E v=j ∧ u≠v ∧ E u v=true := by
  simp [finTypeAdj,List.any_eq_true,List.mem_finRange,Bool.and_eq_true,and_assoc]

/-- Homogeneity transports the actual graph, including the diagonal type
defined by distinct internal vertices; no guessed type graph is supplied. -/
theorem finTypeAdj_correct {m : Nat} (E : Fin m→Fin m→Bool)
    (sym : ∀ u v,E u v=E v u) (u v : Fin m) (hne : u≠v) :
    E u v=finTypeAdj E (finBase E u) (finBase E v) := by
  cases he : E u v with
  | true =>
    exact ((finTypeAdj_iff E _ _).mpr ⟨u,v,rfl,rfl,hne,he⟩).symm
  | false =>
    cases hd : finTypeAdj E (finBase E u) (finBase E v) with
    | false => rfl
    | true =>
      obtain ⟨x,y,hxu,hyv,hxy,hxyE⟩ := (finTypeAdj_iff E _ _).mp hd
      have hu := (finBase_eq_iff_twin E sym u x).mp hxu.symm
      have hv := (finBase_eq_iff_twin E sym v y).mp hyv.symm
      have hcross : E u v=E x y := by
        by_cases ht : Twin E (List.finRange m) u v
        · have huy := twin_trans E sym _ (List.mem_finRange _) (List.mem_finRange _) (List.mem_finRange _) ht hv
          exact internal_homogeneous E sym _ u v x y (List.mem_finRange _) (List.mem_finRange _)
            (List.mem_finRange _) (List.mem_finRange _) hne hxy ht hu huy
        · exact cross_homogeneous E sym _ u x v y (List.mem_finRange _) (List.mem_finRange _)
            (List.mem_finRange _) (List.mem_finRange _) hu hv ht
      rw [he,hxyE] at hcross
      contradiction

/-- The exact base type count is bounded by every finite twin cover. -/
theorem finReps_le_cover {m : Nat} (E : Fin m→Fin m→Bool)
    (sym : ∀ u v,E u v=E v u) (D : List (Fin m))
    (hc : RepCover E (List.finRange m) (List.finRange m) D) :
    (finReps E).length≤D.length :=
  repExec_minimal E sym _ (List.nodup_finRange m) D (fun _ _ => List.mem_finRange _) hc

#print axioms repValue_mem
#print axioms base_eq_iff_rep
#print axioms finBase_eq_iff_twin
#print axioms finTypeAdj_iff
#print axioms finTypeAdj_correct
#print axioms finReps_le_cover
end LinearTwinAnchors
