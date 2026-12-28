/- SPDX-License-Identifier: MIT -/
import LooseResidueLayout
namespace LooseFullResidues
open Finset LooseGadgetLift LooseLiftFamily LooseLiftAssembly LooseResidueChain LooseChainMultiplicity LooseResidueLayout
variable {R Q:Type*} [DecidableEq Q] [AddGroup R] [AddGroup Q]

def offset (v:ℕ):ℕ := if v%2=0 then 1 else 0
def layout (e:ℕ→Q) (b c:R) (g v:ℕ) : List (Q×R) :=
  chain e b (2*v) ((g-1-2*v)/2) ++
  (chain e b (v+offset v) ((v-1)/2) ++
  (chain e b 0 ((v-1)/2) ++ seed e b c v))

theorem full_growth (rho:R→+Q) (e:ℕ→Q) (b c:R) (g v:ℕ)
    (hinj:Set.InjOn e (Set.Iio g)) (hsur:∀q:Q,∃i<g,e i=q)
    (hv:0<v) (hb:2*v<g) (hg:g%2=1)
    (hstep:∀i,e (i+1)=e i+rho b)
    (h0:e 0+rho c=e v) (h1:e v+rho c=e (2*v)) :
    ∃P, Growth (e 0) P (residuePaths rho (layout e b c g v)) ∧ ∀q:Q,q∈P := by
  let l:=2*((v-1)/2)
  let z:=offset v
  let m:=2*((g-1-2*v)/2)
  have hz : z=if v%2=0 then 1 else 0 := rfl
  have hz1:z≤1:=by rw [hz];split <;> omega
  have hl:l+z+1=v := by dsimp [l,z,offset];split <;> omega
  have hm:m+2*v+1=g:=by dsimp [m];omega
  have h0g:=seed_grows rho e b c g v hinj hv hb hstep h0 h1
  let P0:=seedSet e v
  let P1:=P0∪band e 0 l
  let P2:=P1∪band e (v+z) l
  let P3:=P2∪band e (2*v) m
  have hiP0 : ∀i<g,e i∈P0 ↔ i=0∨i=v∨i=2*v∨(v%2=0∧(i=v-1∨i=v+1)) :=
    fun i hi=>seed_iff e g v i hinj hv hb hi
  have hiP1 : ∀i<g,e i∈P1 ↔ e i∈P0∨i≤l := by
    intro i hi
    simp only [P1,mem_union,band_iff e g 0 l i hinj (by omega) hi,Nat.zero_le,true_and,zero_add]
  have hiP2 : ∀i<g,e i∈P2 ↔ e i∈P1∨(v+z≤i∧i≤v+z+l) := by
    intro i hi
    simp only [P2,mem_union,band_iff e g (v+z) l i hinj (by omega) hi]
  have hiP3 : ∀i<g,e i∈P3 ↔ e i∈P2∨(2*v≤i∧i≤2*v+m) := by
    intro i hi
    simp only [P3,mem_union,band_iff e g (2*v) m i hinj (by omega) hi]
  have hG1 : Growth (e 0) P1 (residuePaths rho (chain e b 0 ((v-1)/2)++seed e b c v)) :=
    chain_grows rho e b hstep g hinj (e 0) 0 ((v-1)/2) (by change 0+l<g;omega) P0 _
      h0g ((hiP0 0 (by omega)).mpr (Or.inl rfl)) (by
        intro i hi hj h
        change i≤0+l at hj
        have h':= (hiP0 i (by omega)).mp h
        by_cases hpar:v%2=0 <;> simp [hpar,z,offset] at hl h' hz1 <;> omega)
  have hG2 : Growth (e 0) P2 (residuePaths rho (chain e b (v+z) ((v-1)/2)++(chain e b 0 ((v-1)/2)++seed e b c v))) :=
    chain_grows rho e b hstep g hinj (e 0) (v+z) ((v-1)/2) (by change v+z+l<g;omega) P1 _
      hG1 ((hiP1 (v+z) (by omega)).mpr (Or.inl ((hiP0 (v+z) (by omega)).mpr (by
        by_cases hpar:v%2=0 <;> simp [z,offset,hpar])))) (by
        intro i hi hj h
        change i≤v+z+l at hj
        have h':= (hiP1 i (by omega)).mp h
        rw [hiP0 i (by omega)] at h'
        by_cases hpar:v%2=0 <;> simp [hpar,z,offset] at hl h' hi hj hz1 ⊢ <;> omega)
  have hG3 : Growth (e 0) P3 (residuePaths rho (layout e b c g v)) :=
    chain_grows rho e b hstep g hinj (e 0) (2*v) ((g-1-2*v)/2) (by change 2*v+m<g;omega) P2 _
      hG2 ((hiP2 (2*v) (by omega)).mpr (Or.inl ((hiP1 (2*v) (by omega)).mpr (Or.inl ((hiP0 (2*v) hb).mpr (Or.inr (Or.inr (Or.inl rfl)))))))) (by
        intro i hi hj h
        change i≤2*v+m at hj
        have h':= (hiP2 i (by omega)).mp h
        rw [hiP1 i (by omega),hiP0 i (by omega)] at h'
        by_cases hpar:v%2=0 <;> simp [hpar,z,offset] at hl h' hz1 <;> omega)
  refine ⟨P3,hG3,?_⟩
  intro q
  obtain ⟨i,hi,rfl⟩:=hsur q
  rw [hiP3 i hi,hiP2 i hi,hiP1 i hi,hiP0 i hi]
  by_cases hpar:v%2=0 <;> simp [hpar,z,offset] at hl ⊢ <;> omega

#print axioms full_growth
end LooseFullResidues
