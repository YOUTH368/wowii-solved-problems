/- SPDX-License-Identifier: MIT -/
import LooseFullMultiplicity
import LooseLayoutInventory
import LooseCyclicCoordinates
import LooseLiftBridge
import LooseGridHorizontal
namespace LooseActualAllocation
open Finset LooseGadgetLift LooseLiftFamily LooseLiftAssembly LooseFullResidues LooseFullMultiplicity
open LooseLayoutInventory LooseCyclicCoordinates

theorem pairwise_good {R Q:Type*} [DecidableEq R] [DecidableEq Q] (rho:R→Q)
    (G:List (Fin 3→R)) (hP:G.Pairwise (fun T U=>Disjoint (rows T) (rows U)))
    (hi:∀T∈G,Function.Injective (rho∘T)) :
    LooseGridHorizontal.Good G := by
  refine ⟨fun T hT=>Function.Injective.of_comp (hi T hT),?_⟩
  intro T hT U hU hne
  induction G with
  | nil => simp at hT
  | cons a G ih =>
    obtain ⟨ha,hG⟩:=List.pairwise_cons.mp hP
    rcases List.mem_cons.mp hT with rfl|hT
    · rcases List.mem_cons.mp hU with rfl|hU
      · exact False.elim (hne rfl)
      · exact ha U hU
    · rcases List.mem_cons.mp hU with rfl|hU
      · exact (ha T (by simpa [hne] using hT)).symm
      · exact ih hG (fun Z hZ=>hi Z (by simp [hZ])) hT hU

theorem path_increments {R:Type*} [AddGroup R] (a b:R) :
    path a b 1=path a b 0+b ∧ path a b 2=path a b 1+b := by simp [path]

/-- Actual pure-step, vertex-disjoint lift of a loose tree of residue
triples for all odd g≥5 with at least three rows above every residue. -/
theorem actual_allocation {g L:ℕ} [NeZero g] [NeZero L] (h:g∣L)
    (hg:g%2=1) (h5:5≤g) (hlarge:3*g≤L)
    (b c:ZMod L) (hb:IsUnit (rho h b)) (hc:rho h c≠0)
    (hd:b≠c) (hd':b≠-c) :
    ∃cc:ZMod L,∃q0:ZMod g,∃P:Finset (ZMod g),∃tags:List (Bool×(Fin 3→ZMod L)),
      (cc=c∨cc=-c) ∧
      LooseGridHorizontal.Good (tags.map Prod.snd) ∧
      LooseTreeConnectivity.Growth (rho h) q0 P (tags.map Prod.snd) ∧
      (∀q:ZMod g,q∈P) ∧
      (∀x∈tags,x.2 1=x.2 0+(if x.1 then cc else b) ∧
        x.2 2=x.2 1+(if x.1 then cc else b)) ∧
      tags.map Prod.fst=List.replicate ((g-3)/2) false++[true] ∧
      2*tags.length=g-1 := by
  obtain ⟨e,v,cc,hcc,hv,hvb,hi,hsur,hstep,h0,h1⟩:=normalized_coordinates h hg b c hb hc
  have hbc:b≠cc:=by rcases hcc with rfl|rfl <;> assumption
  let S:=layout e b cc g v
  obtain ⟨P,hP,hall⟩:=full_growth (rho h) e b cc g v hi hsur hv hvb hg hstep h0 h1
  have hm : ∀q:ZMod g,multiplicity q (residuePaths (rho h) S)≤3 :=
    layout_mult (rho h) e b cc g v hi hsur hv hvb hg hstep h0 h1
  obtain ⟨A,hA,hdis,hAi⟩:=lift_paths (rho h) (e 0) P S (fibers h hlarge) hP hm
  have hsteps:A.map Prod.snd=List.replicate ((g-3)/2) b++[cc]:=by
    have hh:=congrArg (List.map Prod.snd) hA
    rw [List.map_map] at hh
    change A.map Prod.snd=S.map Prod.snd at hh
    exact hh.trans (layout_steps e b cc g v hg hv hvb)
  let tags:=A.map fun p=>(decide (p.2=cc),path p.1 p.2)
  have htags : tags.map Prod.snd=actualPaths A:=by simp [tags,actualPaths,List.map_map,Function.comp_def]
  have hGood:=pairwise_good (rho h) (actualPaths A) hdis hAi
  have he:(actualPaths A).map (fun T=>rho h∘T)=residuePaths (rho h) S :=
    (map_actual (rho h) A).trans (congrArg (residuePaths (rho h)) hA)
  have hGrowth:=LooseLiftBridge.growth_transfer (rho h) (e 0) P (actualPaths A) (he.symm ▸ hP)
  have hcolors : tags.map Prod.fst=List.replicate ((g-3)/2) false++[true] := by
    have hh:=congrArg (List.map fun r:ZMod L=>decide (r=cc)) hsteps
    simp only [List.map_map,List.map_append,List.map_replicate,List.map_cons,List.map_nil,hbc,decide_false,decide_true] at hh
    simpa [tags,List.map_map,Function.comp_def] using hh
  refine ⟨cc,e 0,P,tags,hcc,htags.symm ▸ hGood,htags.symm ▸ hGrowth,hall,?_,hcolors,?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hx
    have hp':p.2∈A.map Prod.snd:=List.mem_map.mpr ⟨p,hp,rfl⟩
    rw [hsteps] at hp'
    have hs:p.2=b∨p.2=cc:=by simp at hp';exact hp'.elim (fun h=>Or.inl h.2) Or.inr
    rcases hs with hs|hs <;> simp [hs,hbc,path]
  · have hh:=congrArg List.length hcolors
    simp at hh
    omega

#print axioms actual_allocation
end LooseActualAllocation
