/- SPDX-License-Identifier: MIT -/
import ShortestPathExec
import ConnectedObstruction

namespace GraphDeletionBridge
open NeighborhoodObstruction
variable {V : Type} [BEq V] [LawfulBEq V]

/-- Return a literal prefix of a long shortest path, if any. -/
def longPrefix (A : V→V→Bool) (C : List V) (t : Nat) : Option (List V) :=
  C.findSome? (fun u=> C.findSome? (fun v=>
    (firstPath A C u v).bind (fun xs=>
      if t+2≤xs.length then some (u::xs.take (t+2)) else none)))

theorem longPrefix_some (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (C : List V) (t : Nat) (ht : 1≤t) (W : List V)
    (h : longPrefix A C t=some W) :
    W⊆C ∧ Connected A W ∧ W.Nodup ∧ LinearTwinAnchors.Separated A W W ∧ W.length=t+3 := by
  obtain ⟨u,_,hu⟩ := CertifiedDeletion.findSome_witness _ _ _ h
  obtain ⟨v,_,hv⟩ := CertifiedDeletion.findSome_witness _ _ _ hu
  cases he : firstPath A C u v with
  | none => simp [he] at hv
  | some xs =>
    simp only [he,Option.bind_some] at hv
    split at hv
    · rename_i hlen
      simp only [Option.some.injEq] at hv
      subst W
      have hshort := firstPath_shortest A C u v xs he
      obtain ⟨w,hpre⟩ := shortest_prefix hshort (t+2) hlen
      have hLen : (u::xs.take (t+2)).length=t+3 := by
        simp [List.length_take,Nat.min_eq_left hlen]
      have hInd := shortest_induced hpre
      have hN := induced_word_nodup _ _ hInd
      have hsep := induced_word_separated A sym _ hInd (by rw [hLen];omega)
      exact ⟨hpre.1.vertices_mem,path_vertices_connected A C u w _ sym hpre.1,
        hN,pairwise_separated A _ _ hsep,hLen⟩
    · contradiction

theorem longPrefix_none (A : V→V→Bool) (C : List V) (t : Nat)
    (hc : Connected A C) (h : longPrefix A C t=none) :
    ∀ u∈C,∀ v∈C,∃ xs,VPath A C u v xs ∧ xs.length≤t+1 := by
  intro u hu v hv
  obtain ⟨xs,hx⟩ := firstPath_exists A C u v (hc u hu v hv)
  have hp := (firstPath_shortest A C u v xs hx).1
  by_cases he : t+2≤xs.length
  · have hInner : ∃ y, C.findSome? (fun v=> (firstPath A C u v).bind (fun ys=>
        if t+2≤ys.length then some (u::ys.take (t+2)) else none))=some y :=
      CertifiedDeletion.findSome_exists _ _ ⟨v,hv,u::xs.take (t+2),by simp [hx,he]⟩
    obtain ⟨out,hout⟩ := hInner
    obtain ⟨out',hout'⟩ := CertifiedDeletion.findSome_exists (fun u => C.findSome? (fun v=>
      (firstPath A C u v).bind (fun ys=>if t+2≤ys.length then some (u::ys.take (t+2)) else none))) C
      ⟨u,hu,out,hout⟩
    change longPrefix A C t=some out' at hout'
    rw [h] at hout'
    contradiction
  · exact ⟨xs,hp,by omega⟩

/-- Actual union of root-to-anchor paths computed by bounded path search. -/
def connectExec (A : V→V→Bool) (C : List V) (s : V) (d : Nat) : List V→List V
  | [] => [s]
  | a::as => connectExec A C s d as ++ (pathExec A C a d s).getD []

theorem connectExec_correct (A : V→V→Bool) (C U : List V) (s : V) (d : Nat)
    (hs : s∈C) (hshort : ∀ v∈U,∃ xs,VPath A C s v xs ∧ xs.length≤d) :
    let W := connectExec A C s d U
    s∈W ∧ U⊆W ∧ W⊆C ∧ W.length≤1+U.length*d ∧
      ∀ v∈W,∃ xs,VPath A W s v xs := by
  induction U with
  | nil =>
    refine ⟨by simp [connectExec],by simp,?_,by simp [connectExec],?_⟩
    · intro v hv; simp [connectExec] at hv; subst v;exact hs
    · intro v hv
      simp [connectExec] at hv
      subst v
      exact ⟨[],.nil s (by simp [connectExec])⟩
  | cons a as ih =>
    obtain ⟨Wroot,hWAs,hWC,hWLen,hReach⟩ := ih
      (fun v hv=>hshort v (List.mem_cons_of_mem _ hv))
    obtain ⟨xs,hxs⟩ := (pathExec_iff A C a d s).mpr (hshort a List.mem_cons_self)
    obtain ⟨hp,hLen⟩ := pathExec_sound A C a d s xs hxs
    let W := connectExec A C s d as
    change s∈W at Wroot
    change as⊆W at hWAs
    change W⊆C at hWC
    change W.length≤1+as.length*d at hWLen
    change ∀ v∈W,∃ xs,VPath A W s v xs at hReach
    have hEq : connectExec A C s d (a::as)=W++xs := by simp [connectExec,W,hxs]
    dsimp only
    rw [hEq]
    refine ⟨List.mem_append_left _ Wroot,?_,?_,?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · rcases List.mem_cons.mp hp.target_in_vertices with h|hm
        · rw [h];exact List.mem_append_left _ Wroot
        · exact List.mem_append_right _ hm
      · exact List.mem_append_left _ (hWAs hv)
    · intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · exact hWC hv
      · exact hp.dest_mem v hv
    · simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · obtain ⟨ys,hy⟩ := hReach v hv
        exact ⟨ys,hy.mono (fun _ hm=>List.mem_append_left _ hm)⟩
      · obtain ⟨pre,post,hEq,_,hpre,_⟩ := hp.split_destination hv
        refine ⟨pre,hpre.restrict ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact List.mem_append_left _ Wroot
        · exact List.mem_append_right _ (hEq.symm ▸ List.mem_append_left _ hz)

#print axioms longPrefix_some
#print axioms longPrefix_none
#print axioms connectExec_correct
end GraphDeletionBridge
