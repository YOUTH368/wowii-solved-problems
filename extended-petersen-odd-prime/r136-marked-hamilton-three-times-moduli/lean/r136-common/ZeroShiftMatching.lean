/- SPDX-License-Identifier: MIT -/
import ZeroShiftRowPath
import Mathlib.Data.Sym.Sym2
namespace ZeroShiftMatching
open Finset ZeroShiftRowPath

def edge (t i:ℕ) : Sym2 ℕ := s(row t i,row t (i+1))

theorem row_injective (t:ℕ) : Function.Injective (row t) := by
  intro i j h
  exact (row_invol t i).symm.trans ((congrArg (row t) h).trans (row_invol t j))

theorem edge_injective (t:ℕ) : Function.Injective (edge t) := by
  intro i j h
  rcases (Sym2.mk_eq_mk_iff (p:=(row t i,row t (i+1))) (q:=(row t j,row t (j+1)))).mp h with h|h
  · exact row_injective t (congrArg Prod.fst h)
  · have h1' : row t i=row t (j+1) := congrArg Prod.fst h
    have h2' : row t (i+1)=row t j := congrArg Prod.snd h
    have h1:=row_injective t h1'
    have h2:=row_injective t h2'
    omega

def pattern (L t p:ℕ) : Finset (Sym2 ℕ) :=
  ((range (L-1)).filter fun i=>i%2=p).image (edge t)

theorem pattern_matching (L t p:ℕ) (e f:Sym2 ℕ) (he:e∈pattern L t p) (hf:f∈pattern L t p)
    (z:ℕ) (hz:z∈e) (hz':z∈f) : e=f := by
  obtain ⟨i,hi,rfl⟩:=mem_image.mp he
  obtain ⟨j,hj,rfl⟩:=mem_image.mp hf
  have hp: i%2=j%2 := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  simp only [edge,Sym2.mem_iff] at hz hz'
  have hij:i=j := by
    rcases hz with h|h <;> rcases hz' with h'|h'
    · exact row_injective t (h.symm.trans h')
    · have hh:=row_injective t (h.symm.trans h')
      change i=j+1 at hh
      omega
    · have hh:=row_injective t (h.symm.trans h')
      change i+1=j at hh
      omega
    · have hh:=row_injective t (h.symm.trans h')
      change i+1=j+1 at hh
      omega
  rw [hij]

theorem patterns_disjoint (L t:ℕ) : Disjoint (pattern L t 0) (pattern L t 1) := by
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨i,hi,hie⟩:=mem_image.mp he
  obtain ⟨j,hj,hje⟩:=mem_image.mp hf
  have h:=edge_injective t (hie.trans hje.symm)
  rw [h] at hi
  have h0: j%2=0:=(mem_filter.mp hi).2
  have h1: j%2=1:=(mem_filter.mp hj).2
  omega

theorem pattern_union (L t:ℕ) : pattern L t 0 ∪ pattern L t 1=(range (L-1)).image (edge t) := by
  ext e
  simp only [mem_union,pattern,mem_image,mem_filter]
  constructor
  · rintro (⟨i,⟨hi,_⟩,rfl⟩|⟨i,⟨hi,_⟩,rfl⟩) <;> exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    by_cases hp:i%2=0
    · exact Or.inl ⟨i,⟨hi,hp⟩,rfl⟩
    · exact Or.inr ⟨i,⟨hi,by omega⟩,rfl⟩

theorem pattern_vertices (L t p:ℕ) (ht:t<L) (e:Sym2 ℕ) (he:e∈pattern L t p) :
    ∀v∈e,v<L := by
  obtain ⟨i,hi,rfl⟩:=mem_image.mp he
  have h:= mem_range.mp (mem_filter.mp hi).1
  intro v hv
  rcases Sym2.mem_iff.mp hv with hh|hh
  · rw [hh]; exact row_bound L t i ht (by omega)
  · rw [hh]; exact row_bound L t (i+1) ht (by omega)

#print axioms edge_injective
#print axioms pattern_matching
#print axioms patterns_disjoint
#print axioms pattern_union
#print axioms pattern_vertices
end ZeroShiftMatching
