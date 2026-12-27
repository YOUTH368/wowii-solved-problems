/- SPDX-License-Identifier: MIT -/
import RawObjectiveBridge
import HeterogeneousReference

namespace GraphDeletionBridge
open ComponentOrderCost SixSignatureDP
variable {V : Type}

def rawSignatureCost (A : V→V→Bool) (pen : V→Flag→Nat) (before : List V) : List V→Nat
  | []=>0
  | v::after=>
    pen v (summary (before.countP (A v)) (after.countP (A v))) +
      rawSignatureCost A pen (before++[v]) after

theorem mapped_rawSignatureCost (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (G : V→V→Bool) (f : Vertex→V) (pen : V→Flag→Nat)
    (verts before after : List Vertex)
    (hb : before⊆verts) (ha : after⊆verts)
    (hAdj : ∀ v∈verts,∀ w∈verts, adj B A C v w=G (f v) (f w)) :
    signatureMaskCost B A C (fun v => pen (f v)) (fun _=>true) before after =
      rawSignatureCost G pen (before.map f) (after.map f) := by
  induction after generalizing before with
  | nil=>rfl
  | cons v xs ih =>
    have hv := ha List.mem_cons_self
    have hxs : xs⊆verts := fun _ hm=>ha (List.mem_cons_of_mem _ hm)
    have hb' : before++[v]⊆verts := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hb hx
      · simp at hx;subst x;exact hv
    have count_eq (ys : List Vertex) (hy : ys⊆verts) :
        ys.countP (adj B A C v)=(ys.map f).countP (G (f v)) := by
      rw [List.countP_map]
      apply List.countP_congr
      intro y hy'
      rw [hAdj v hv y (hy hy')]
      rfl
    simp only [signatureMaskCost,ite_true,rawSignatureCost,List.map_cons,signatureCost,count_eq before hb,count_eq xs hxs]
    rw [ih (before++[v]) hb' hxs,List.map_append,List.map_cons,List.map_nil]

/-- Transport an actual globally optimal tagged order back into an actual
globally optimal raw vertex permutation. The premise is exactly the
R88 tagged optimizer correctness theorem, not a replacement objective. -/
theorem raw_signature_optimum_from_tags [BEq V] [LawfulBEq V]
    (default : V) (G : V→V→Bool) (sym : ∀ u v,G u v=G v u)
    (vs S : List V) (pen : V→Flag→Nat) (order : List Vertex)
    (hn : vs.Nodup) (hS : S.Nodup) (hsub : S⊆vs)
    (hp : (tags S (components G (CertifiedDeletion.survivors vs S))).Perm order)
    (ho : ∀ ys, (tags S (components G (CertifiedDeletion.survivors vs S))).Perm ys →
      signatureMaskCost (coverAdj G S) (crossAdj G S (components G (CertifiedDeletion.survivors vs S)))
        (internalAdj G S (components G (CertifiedDeletion.survivors vs S)))
        (fun v => pen (decodeDefault default S (components G (CertifiedDeletion.survivors vs S)) v)) (fun _=>true) [] order ≤
      signatureMaskCost (coverAdj G S) (crossAdj G S (components G (CertifiedDeletion.survivors vs S)))
        (internalAdj G S (components G (CertifiedDeletion.survivors vs S)))
        (fun v => pen (decodeDefault default S (components G (CertifiedDeletion.survivors vs S)) v)) (fun _=>true) [] ys) :
    let f:=decodeDefault default S (components G (CertifiedDeletion.survivors vs S))
    vs.Perm (order.map f) ∧ ∀ ys,vs.Perm ys →
      rawSignatureCost G pen [] (order.map f)≤rawSignatureCost G pen [] ys := by
  dsimp only
  let Svs := CertifiedDeletion.survivors vs S
  let CS := components G Svs
  let f := decodeDefault default S CS
  let verts := tags S CS
  have hRaw : vs.Perm (verts.map f) :=
    (rawLayout_perm G sym vs S hn hS hsub).trans
      (decodeTags_perm default S CS (rawLayout_nodup G sym vs S hn hS)).symm
  have hAdj := decoded_adjacency default G sym S Svs
  have hP : verts.Perm order := hp
  refine ⟨hRaw.trans (hP.map f),?_⟩
  intro ys hy
  obtain ⟨zs,hZ,hEq⟩ := GlobalTypedBridge.lift_map_perm f verts ys (hRaw.symm.trans hy)
  have hEqO := mapped_rawSignatureCost (coverAdj G S) (crossAdj G S CS) (internalAdj G S CS)
    G f pen verts [] order (by simp) (fun _ hv=>hP.mem_iff.mpr hv) (fun v hv w hw=>hAdj v w hv hw)
  have hEqZ := mapped_rawSignatureCost (coverAdj G S) (crossAdj G S CS) (internalAdj G S CS)
    G f pen verts [] zs (by simp) (fun _ hv=>hZ.mem_iff.mpr hv) (fun v hv w hw=>hAdj v w hv hw)
  have H := ho zs hZ
  rw [hEqO,hEqZ,hEq] at H
  exact H

#print axioms mapped_rawSignatureCost
#print axioms raw_signature_optimum_from_tags
end GraphDeletionBridge
