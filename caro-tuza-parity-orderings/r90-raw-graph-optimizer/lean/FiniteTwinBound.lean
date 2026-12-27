/- SPDX-License-Identifier: MIT -/
import FiniteTwinCode
import RawLayout

namespace GraphDeletionBridge
open LinearTwinAnchors
variable {V : Type}

def indexedAdj (G : V→V→Bool) (C : List V) (u v : Fin C.length) : Bool :=
  G C[u.val] C[v.val]

theorem indexedAdj_symm (G : V→V→Bool) (sym : ∀ u v,G u v=G v u) (C : List V) :
    ∀ u v,indexedAdj G C u v=indexedAdj G C v u := by
  intro u v
  exact sym _ _

theorem indexed_get_inj (C : List V) (hnd : C.Nodup) (u v : Fin C.length)
    (he : C[u.val]=C[v.val]) : u=v := Fin.ext ((List.getElem_inj hnd).mp he)

theorem indexed_twin_of_raw (G : V→V→Bool) (C : List V)
    (hnd : C.Nodup) (u v : Fin C.length) (h : Twin G C C[u.val] C[v.val]) :
    Twin (indexedAdj G C) (List.finRange C.length) u v := by
  intro w _ hwu hwv
  exact h _ (List.getElem_mem w.isLt) (fun he=>hwu (indexed_get_inj C hnd w u he))
    (fun he=>hwv (indexed_get_inj C hnd w v he))

/-- Exact number of computed finite classes is at most the graph component
diversity threshold, not just the component cardinality. -/
theorem finite_rep_bound (G : V→V→Bool) (C : List V) (hnd : C.Nodup) (t : Nat)
    (hgood : ∀ R : List V, R.Nodup → R⊆C → Separated G C R → R.length≤t) :
    (finReps (indexedAdj G C)).length≤t := by
  let E := indexedAdj G C
  let R := finReps E
  let f : Fin C.length→V := fun u => C[u.val]
  obtain ⟨_,hRn,hRsep,_⟩ := repExec_correct E (List.finRange C.length) (List.finRange C.length) (List.nodup_finRange _)
  have hn : (R.map f).Nodup :=
    mapped_nodup_of_inj f R hRn (fun u _ v _ he=>indexed_get_inj C hnd u v he)
  have hsub : R.map f⊆C := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact List.getElem_mem i.isLt
  have hsep : Separated G C (R.map f) := by
    intro x hx y hy hne ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    have huv : u≠v := fun h=>hne (congrArg f h)
    exact hRsep u hu v hv huv (indexed_twin_of_raw G C hnd u v ht)
  have hb := hgood _ hn hsub hsep
  simpa [R,E] using hb

theorem internalAdj_indexed (G : V→V→Bool) (S : List V) (CS : List (List V)) (j : Nat)
    (hj : j<CS.length) (u v : Fin (CS[j]?.getD []).length) :
    internalAdj G S CS j u.val v.val =
      indexedAdj G (CS[j]?.getD []) u v := by
  have he : CS[j]?=some (CS[j]?.getD []) := by
    rw [List.getElem?_eq_getElem hj,Option.getD_some]
  let C := CS[j]?.getD []
  have hC : CS[j]?=some C := he
  have hu : C[u.val]?=some C[u.val] := List.getElem?_eq_getElem u.isLt
  have hv : C[v.val]?=some C[v.val] := List.getElem?_eq_getElem v.isLt
  change optionAdj G (CS[j]?.bind (fun D=>D[u.val]?)) (CS[j]?.bind (fun D=>D[v.val]?)) = G C[u.val] C[v.val]
  have hb (i : Nat) : CS[j]?.bind (fun D=>D[i]?)=C[i]? := by rw [hC]; rfl
  rw [hb u.val,hb v.val,hu,hv]
  rfl

#print axioms indexedAdj_symm
#print axioms indexed_get_inj
#print axioms indexed_twin_of_raw
#print axioms finite_rep_bound
#print axioms internalAdj_indexed
end GraphDeletionBridge
