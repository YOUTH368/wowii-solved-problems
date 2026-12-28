/- SPDX-License-Identifier: MIT -/
import LooseLiftFamily
namespace LooseLiftAssembly
open Finset LooseGadgetLift LooseLiftFamily
variable {R Q:Type*} [DecidableEq R] [DecidableEq Q] [AddGroup R] [AddGroup Q]

def residuePaths (rho:R→+Q) (S:List (Q×R)) : List (G Q) :=
  S.map fun p=>path p.1 (rho p.2)
def actualPaths (S:List (R×R)) : List (G R) :=
  S.map fun p=>path p.1 p.2

omit [DecidableEq R] [DecidableEq Q] in
theorem map_actual (rho:R→+Q) (S:List (R×R)) :
    (actualPaths S).map (fun T=>rho∘T)=residuePaths rho (S.map fun p=>(rho p.1,p.2)) := by
  simp only [actualPaths,residuePaths,List.map_map]
  congr 1
  funext p i
  exact path_map rho p.1 p.2 i

omit [AddGroup Q] in
theorem growth_cons_inv {q:Q} {P:Finset Q} {T:G Q} {L:List (G Q)}
    (h:Growth q P (T::L)) :
    ∃ P0 j,Growth q P0 L ∧ T j∈P0 ∧ (∀i:Fin 3,i≠j→T i∉P0) ∧
      Function.Injective T ∧ P=P0∪rows T := by
  cases h with
  | cons T j prev old fresh inj => exact ⟨_,j,prev,old,fresh,inj,rfl⟩

/-- A loose residue tree with multiplicity at most three lifts to
vertex-disjoint row paths, without changing the prescribed direction steps. -/
theorem lift_paths (rho:R→+Q) (q:Q) (P:Finset Q) (S:List (Q×R))
    (fib:∀a:Q,∃F:Finset R,3≤F.card ∧ ∀x∈F,rho x=a)
    (hG:Growth q P (residuePaths rho S))
    (hM:∀a:Q,multiplicity a (residuePaths rho S)≤3) :
    ∃ L:List (R×R), L.map (fun p=>(rho p.1,p.2))=S ∧
      (actualPaths L).Pairwise (fun T U=>Disjoint (rows T) (rows U)) ∧
      ∀T∈actualPaths L,Function.Injective (rho∘T) := by
  induction S generalizing P with
  | nil => exact ⟨[],rfl,by simp [actualPaths]⟩
  | cons t S ih =>
    obtain ⟨P0,j,hprev,hold,hfresh,hinj,hP⟩:=growth_cons_inv hG
    have hM0:∀a:Q,multiplicity a (residuePaths rho S)≤3 := by
      intro a
      have h:=hM a
      change multiplicity a (path t.1 (rho t.2)::residuePaths rho S)≤3 at h
      simp only [multiplicity] at h
      omega
    obtain ⟨L,hL,hdis,hLO⟩:=ih P0 hprev hM0
    have he:(actualPaths L).map (fun T=>rho∘T)=residuePaths rho S := (map_actual rho L).trans (congrArg (residuePaths rho) hL)
    have hW:∀x∈occupied (actualPaths L),rho x∈P0 := by
      intro x hx
      obtain ⟨T,hT,hx⟩:=mem_biUnion.mp hx
      obtain ⟨i,_,rfl⟩:=mem_image.mp hx
      apply mem_growth hprev (rho∘T)
      · change rho ∘ T ∈ residuePaths rho S; rw [←he];exact List.mem_map.mpr ⟨T,by simpa using hT,rfl⟩
    have hsmall : ((occupied (actualPaths L)).filter fun x=>rho x=path t.1 (rho t.2) j).card≤2 := by
      have h:=fiber_bound rho (actualPaths L) hLO (path t.1 (rho t.2) j)
      rw [he] at h
      have hm:=hM (path t.1 (rho t.2) j)
      change multiplicity _ (path t.1 (rho t.2)::residuePaths rho S)≤3 at hm
      simp only [multiplicity,show path t.1 (rho t.2) j∈rows (path t.1 (rho t.2)) from mem_image.mpr ⟨j,mem_univ _,rfl⟩,if_true] at hm
      omega
    obtain ⟨F,hFcard,hF⟩:=fib t.1
    obtain ⟨x,hx,havoid⟩:=lift_one rho t.2 t.1 F (occupied (actualPaths L)) P0 j hF hFcard hW hfresh hsmall
    have hmap:rho∘path x t.2=path t.1 (rho t.2) := by
      funext i
      exact (path_map rho x t.2 i).trans (by rw [hF x hx])
    refine ⟨(x,t.2)::L,by simp [hF x hx,hL],?_,?_⟩
    · change (path x t.2::actualPaths L).Pairwise _
      refine List.pairwise_cons.mpr ⟨?_,hdis⟩
      intro U hU
      apply disjoint_left.mpr
      intro y hy hu
      obtain ⟨i,_,rfl⟩:=mem_image.mp hy
      exact havoid i (mem_biUnion.mpr ⟨U,by simpa using hU,hu⟩)
    · intro T hT
      change T∈path x t.2::actualPaths L at hT
      rcases List.mem_cons.mp hT with rfl|hT
      · rw [hmap]; exact hinj
      · exact hLO T hT

#print axioms lift_paths
end LooseLiftAssembly
