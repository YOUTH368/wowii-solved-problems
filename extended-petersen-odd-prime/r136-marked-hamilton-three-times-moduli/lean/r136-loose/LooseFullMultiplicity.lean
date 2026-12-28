/- SPDX-License-Identifier: MIT -/
import LooseFullResidues
namespace LooseFullMultiplicity
open Finset LooseGadgetLift LooseLiftFamily LooseLiftAssembly LooseResidueChain LooseChainMultiplicity LooseResidueLayout LooseFullResidues
variable {R Q:Type*} [DecidableEq Q] [AddGroup R] [AddGroup Q]

theorem layout_mult (rho:R→+Q) (e:ℕ→Q) (b c:R) (g v:ℕ)
    (hinj:Set.InjOn e (Set.Iio g)) (hsur:∀q:Q,∃i<g,e i=q)
    (hv:0<v) (hb:2*v<g) (hg:g%2=1)
    (hstep:∀i,e (i+1)=e i+rho b)
    (h0:e 0+rho c=e v) (h1:e v+rho c=e (2*v)) (q:Q) :
    multiplicity q (residuePaths rho (layout e b c g v))≤3 := by
  obtain ⟨i,hi,rfl⟩:=hsur q
  let l:=2*((v-1)/2)
  let z:=offset v
  let m:=2*((g-1-2*v)/2)
  have hl:l+z+1=v:=by dsimp [l,z,offset];split <;> omega
  have hm:m+2*v+1=g:=by dsimp [m];omega
  have hL:=chain_mult rho e b hstep g hinj 0 ((v-1)/2) (by change 0+l<g;omega) (e i)
  have hM:=chain_mult rho e b hstep g hinj (v+z) ((v-1)/2) (by change v+z+l<g;omega) (e i)
  have hR:=chain_mult rho e b hstep g hinj (2*v) ((g-1-2*v)/2) (by change 2*v+m<g;omega) (e i)
  simp only [band_iff e g 0 (2*((v-1)/2)) i hinj (by omega) hi] at hL
  simp only [band_iff e g (v+z) (2*((v-1)/2)) i hinj (by omega) hi] at hM
  simp only [band_iff e g (2*v) (2*((g-1-2*v)/2)) i hinj (by omega) hi] at hR
  have hC : e i∈rows (path (e 0) (rho c)) ↔ i=0∨i=v∨i=2*v := by
    constructor
    · intro h
      obtain ⟨j,_,hj⟩:=mem_image.mp h
      rw [root_path rho e c v h0 h1] at hj
      have hj':v*j.val<g:=by fin_cases j <;> simp <;> omega
      have h:=hinj hj' hi hj
      fin_cases j <;> simp at h <;> omega
    · rintro (h|h|h)
      · rw [h]
        exact mem_image.mpr ⟨0,mem_univ _,by simp [root_path rho e c v h0 h1]⟩
      · rw [h]
        exact mem_image.mpr ⟨1,mem_univ _,by simp [root_path rho e c v h0 h1]⟩
      · rw [h]
        exact mem_image.mpr ⟨2,mem_univ _,by simp [root_path rho e c v h0 h1,Nat.mul_two,two_mul]⟩
  have hB : v%2=0→(e i∈rows (path (e (v-1)) (rho b))↔v-1≤i∧i≤v+1) := by
    intro hp
    constructor
    · intro h
      obtain ⟨j,_,hj⟩:=mem_image.mp h
      rw [path_eq rho e b hstep] at hj
      have hj':v-1+j.val<g:=by have:=j.isLt;omega
      have heq:=hinj hj' hi hj
      have:=j.isLt
      omega
    · intro h
      let j:Fin 3 :=⟨i-(v-1),by omega⟩
      exact mem_image.mpr ⟨j,mem_univ _,by rw [path_eq rho e b hstep];congr 1;dsimp [j];omega⟩
  have hseed : multiplicity (e i) (residuePaths rho (seed e b c v))≤if v%2=0∧i=v then 2 else 1 := by
    by_cases hp:v%2=0
    · simp only [seed,hp,if_true,residuePaths,List.map_cons,List.map_nil,multiplicity,hC,hB hp,true_and]
      split <;> split <;> split <;> omega
    · simp only [seed,hp,if_false,residuePaths,List.map_cons,List.map_nil,multiplicity,hC,false_and]
      split <;> omega
  simp only [layout,show offset v=z from rfl,residuePaths,List.map_append,mult_append]
  change multiplicity (e i) (residuePaths rho (chain e b (2*v) ((g-1-2*v)/2)))+
    (multiplicity (e i) (residuePaths rho (chain e b (v+z) ((v-1)/2)))+
      (multiplicity (e i) (residuePaths rho (chain e b 0 ((v-1)/2)))+
       multiplicity (e i) (residuePaths rho (seed e b c v))))≤3
  simp only [Nat.zero_le,true_and,zero_add] at hL
  have L : multiplicity (e i) (residuePaths rho (chain e b 0 ((v-1)/2)))≤if i≤l then 2 else 0 := by
    change _ ≤ if i≤2*((v-1)/2) then 2 else 0
    by_cases h:i≤2*((v-1)/2) <;> simp [h] at hL ⊢ <;> (try split at hL) <;> omega
  have M : multiplicity (e i) (residuePaths rho (chain e b (v+z) ((v-1)/2)))≤if v+z≤i∧i≤v+z+l then 2 else 0 := by
    change _ ≤ if v+z≤i∧i≤v+z+2*((v-1)/2) then 2 else 0
    by_cases h:v+z≤i∧i≤v+z+2*((v-1)/2) <;> simp [h] at hM ⊢ <;> (try split at hM) <;> omega
  have Rr : multiplicity (e i) (residuePaths rho (chain e b (2*v) ((g-1-2*v)/2)))≤if 2*v≤i∧i≤2*v+m then 2 else 0 := by
    change _ ≤ if 2*v≤i∧i≤2*v+2*((g-1-2*v)/2) then 2 else 0
    by_cases h:2*v≤i∧i≤2*v+2*((g-1-2*v)/2) <;> simp [h] at hR ⊢ <;> (try split at hR) <;> omega
  by_cases hp:v%2=0
  · have hz:z=1:=by simp [z,offset,hp]
    simp only [hp,true_and] at hseed
    split at hseed <;> split at L <;> split at M <;> split at Rr <;> omega
  · have hz:z=0:=by simp [z,offset,hp]
    simp [hp] at hseed
    split at L <;> split at M <;> split at Rr <;> omega

#print axioms layout_mult
end LooseFullMultiplicity
