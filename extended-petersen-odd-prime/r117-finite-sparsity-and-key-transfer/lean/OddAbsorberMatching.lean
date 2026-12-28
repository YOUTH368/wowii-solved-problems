/- SPDX-License-Identifier: MIT -/
import OddAbsorberActual

namespace OddAbsorberMatching
open Set Finset AdjPairPartition EPGOrbit SignedCycleKey OddAbsorberActual OddAbsorberCycle

def start6 (b : Bool) (i : Fin 3) : Fin 6 := label i b

def end6 (b : Bool) (p : Fin 3×Bool) : Fin 6 := start6 b p.1+(if p.2 then 1 else 0)

theorem end6_inj : ∀ b,Function.Injective (end6 b) := by decide

theorem end6_surj : ∀ b,Function.Surjective (end6 b) := by decide

def match6 {k : ℕ} (v : Fin 6→OddAbsorberCycle.V k) (b : Bool) (q : Fin 3×Bool) : OddAbsorberCycle.V k := v (end6 b q)

theorem match6_inj {k : ℕ} (v : Fin 6→OddAbsorberCycle.V k) (hv : Function.Injective v) (b : Bool) :
    Function.Injective (match6 v b) := hv.comp (end6_inj b)

theorem match6_range {k : ℕ} (v : Fin 6→OddAbsorberCycle.V k) (b : Bool) :
    Set.range (match6 v b)=Set.range v := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨end6 b q,rfl⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨q,hq⟩:=end6_surj b i
    exact ⟨q,by unfold match6; rw [hq]⟩

theorem match6_color : ∀ b i,((start6 b i).val%2=0 ↔ b=false) := by decide

theorem match6_edge {k : ℕ} (v : Fin 6→OddAbsorberCycle.V k) (d : Fin 6→OddAbsorberCycle.V k)
    (h : ∀ i,SameFold (v (i+1)-v i) (d i)) (b : Bool) (i : Fin 3) :
    s(match6 v b (i,false),match6 v b (i,true))∈edgeOrbit (d (start6 b i)) := by
  change s(v (start6 b i+0),v (start6 b i+1))∈edgeOrbit (d (start6 b i))
  rw [add_zero,edgeOrbit_mem_iff]
  rcases h (start6 b i) with he|he
  · exact Or.inl he
  · right
    calc v (start6 b i)-v (start6 b i+1)= -(v (start6 b i+1)-v (start6 b i)) := by abel
         _=d (start6 b i) := by rw [he,neg_neg]

/-- The selected odd absorber is already two actual rainbow matchings on
one six-vertex support; the remaining global translated packing is separate. -/
theorem selected_odd_absorber_matchings {k : ℕ} (hk : Odd k) (hk3 : 3≤k)
    (S : Finset (Fin (2*k))) (hS : S.card=k) :
    let top : Fin k := ⟨k-1,by omega⟩
    ∃ x y : Fin k, x < y ∧ y < top ∧
      ∃ (p : Fin 6→Fin 6) (m : Bool→Fin 3×Bool→OddAbsorberCycle.V k),
        Function.Bijective p ∧ (∀ b,Function.Injective (m b)) ∧
        Set.range (m false)=Set.range (m true) ∧
        (∀ b i,localLabel top x y (p (start6 b i))∈S ↔ b=false) ∧
        ∀ b i,s(m b (i,false),m b (i,true))∈edgeOrbit
          ((((localLabel top x y (p (start6 b i))).val+1:ℕ)):OddAbsorberCycle.V k) := by
  obtain ⟨x,y,hxy,hyt,p,v,hp,hv,hcolor,he⟩:=selected_odd_absorber hk hk3 S hS
  refine ⟨x,y,hxy,hyt,p,match6 v,hp,match6_inj v hv,?_,?_,?_⟩
  · rw [match6_range,match6_range]
  · intro b i
    exact (hcolor (start6 b i)).trans (match6_color b i)
  · intro b i
    exact match6_edge v (fun j=>(((localLabel _ x y (p j)).val+1:ℕ):OddAbsorberCycle.V k)) he b i

#print axioms end6_inj
#print axioms end6_surj
#print axioms match6_inj
#print axioms match6_range
#print axioms match6_edge
#print axioms selected_odd_absorber_matchings
end OddAbsorberMatching
