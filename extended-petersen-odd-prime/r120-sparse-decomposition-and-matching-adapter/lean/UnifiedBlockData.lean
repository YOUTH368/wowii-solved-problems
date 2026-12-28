/- SPDX-License-Identifier: MIT -/
import DifferenceBudget
import KeyFromBlocks
import Mathlib.Data.Fintype.Sum

namespace UnifiedBlockData
open Finset EPGOrbit TranslationDegrees
abbrev V (k : ℕ) := ZMod (4*k+1)

structure Data (k:ℕ) (S D : Finset (Fin (2*k))) (T : Type) (I : T→Type) where
  label : Bool→(Σ t,I t)→Fin (2*k)
  m : ∀ t,Bool→I t×Bool→V k
  U : T→Finset (V k)
  label_inj : Function.Injective (fun p : Bool×(Σ t,I t)=>label p.1 p.2)
  label_cover : ∀ x,x∈D ↔ ∃ b i,label b i=x
  color : ∀ b i,label b i∈S ↔ b=false
  m_inj : ∀ t b,Function.Injective (m t b)
  support_range : ∀ t b,(U t:Set (V k))=Set.range (m t b)
  edge_ok : ∀ t b i,s(m t b (i,false),m t b (i,true))∈
    edgeOrbit (((label b ⟨t,i⟩).val+1:ℕ):V k)
  size : ∀ t,(U t).card≤8
  size_pos : ∀ t,0<(U t).card

variable {k : ℕ} {S D D' : Finset (Fin (2*k))} {T T' : Type} {I : T→Type} {I' : T'→Type}

def sumSlot (I : T→Type) (I' : T'→Type) : T⊕T'→Type
  | .inl t => I t
  | .inr t => I' t

def sumLeft (p : Σ t,I t) : Σ t,sumSlot I I' t := ⟨.inl p.1,p.2⟩
def sumRight (p : Σ t,I' t) : Σ t,sumSlot I I' t := ⟨.inr p.1,p.2⟩

def splitSlot : (Σ t,sumSlot I I' t)→(Σ t,I t)⊕(Σ t,I' t)
  | ⟨.inl t,i⟩ => .inl ⟨t,i⟩
  | ⟨.inr t,i⟩ => .inr ⟨t,i⟩

def joinLabel (A:Data k S D T I) (B:Data k S D' T' I') : Bool→(Σ t,sumSlot I I' t)→Fin (2*k)
  | b,⟨.inl t,i⟩ => A.label b ⟨t,i⟩
  | b,⟨.inr t,i⟩ => B.label b ⟨t,i⟩

def joinMatch (A:Data k S D T I) (B:Data k S D' T' I') : ∀ t,Bool→sumSlot I I' t×Bool→V k
  | .inl t => A.m t
  | .inr t => B.m t

def joinU (A:Data k S D T I) (B:Data k S D' T' I') : T⊕T'→Finset (V k)
  | .inl t => A.U t
  | .inr t => B.U t

def join (A:Data k S D T I) (B:Data k S D' T' I') (h:Disjoint D D') :
    Data k S (D∪D') (T⊕T') (sumSlot I I') where
  label := joinLabel A B
  m := joinMatch A B
  U := joinU A B
  label_inj := by
    rintro ⟨a,⟨t,i⟩⟩ ⟨b,⟨u,j⟩⟩ he
    cases t with
    | inl t =>
      cases u with
      | inl u =>
        have hc : (a,(⟨t,i⟩ : Σ t,I t))=(b,⟨u,j⟩) := A.label_inj he
        exact congrArg (fun p : Bool×(Σ t,I t)=> (p.1,sumLeft (I':=I') p.2)) hc
      | inr u =>
        have ha : A.label a ⟨t,i⟩ ∈ D := (A.label_cover _).2 ⟨a,_,rfl⟩
        have hb : B.label b ⟨u,j⟩ ∈ D' := (B.label_cover _).2 ⟨b,_,rfl⟩
        change A.label a ⟨t,i⟩=B.label b ⟨u,j⟩ at he
        exact (disjoint_left.mp h ha (he ▸ hb)).elim
    | inr t =>
      cases u with
      | inl u =>
        have ha : A.label b ⟨u,j⟩ ∈ D := (A.label_cover _).2 ⟨b,_,rfl⟩
        have hb : B.label a ⟨t,i⟩ ∈ D' := (B.label_cover _).2 ⟨a,_,rfl⟩
        change B.label a ⟨t,i⟩=A.label b ⟨u,j⟩ at he
        exact (disjoint_left.mp h ha (he ▸ hb)).elim
      | inr u =>
        have hc : (a,(⟨t,i⟩ : Σ t,I' t))=(b,⟨u,j⟩) := B.label_inj he
        exact congrArg (fun p : Bool×(Σ t,I' t)=> (p.1,sumRight (I:=I) p.2)) hc
  label_cover := by
    intro x
    rw [mem_union,A.label_cover,B.label_cover]
    constructor
    · rintro (⟨b,i,hi⟩|⟨b,i,hi⟩)
      · exact ⟨b,sumLeft i,hi⟩
      · exact ⟨b,sumRight i,hi⟩
    · rintro ⟨b,⟨t,i⟩,hi⟩
      cases t with
      | inl t => exact Or.inl ⟨b,⟨t,i⟩,hi⟩
      | inr t => exact Or.inr ⟨b,⟨t,i⟩,hi⟩
  color := by rintro b ⟨t,i⟩; cases t with
    | inl t => exact A.color b ⟨t,i⟩
    | inr t => exact B.color b ⟨t,i⟩
  m_inj := by intro t b; cases t with
    | inl t => exact A.m_inj t b
    | inr t => exact B.m_inj t b
  support_range := by intro t b; cases t with
    | inl t => exact A.support_range t b
    | inr t => exact B.support_range t b
  edge_ok := by intro t b i; cases t with
    | inl t => exact A.edge_ok t b i
    | inr t => exact B.edge_ok t b i
  size := by intro t; cases t with
    | inl t => exact A.size t
    | inr t => exact B.size t
  size_pos := by intro t; cases t with
    | inl t => exact A.size_pos t
    | inr t => exact B.size_pos t

theorem join_active [Fintype T] [Fintype T'] [DecidableEq T] [DecidableEq T']
    (A:Data k S D T I) (B:Data k S D' T' I') (h:Disjoint D D') (δ:V k) :
    (active (join A B h).U δ).card=(active A.U δ).card+(active B.U δ).card := by
  classical
  let L : Finset (T⊕T') := (active A.U δ).map (Function.Embedding.inl)
  let R : Finset (T⊕T') := (active B.U δ).map (Function.Embedding.inr)
  have he : active (join A B h).U δ=L∪R := by
    ext t
    cases t <;> simp only [active,mem_filter,mem_univ,true_and] <;> simp [L,R,active,join,joinU]
  have hd : Disjoint L R := by
    apply disjoint_left.mpr
    intro t ht ht'
    simp [L] at ht
    simp [R] at ht'
    obtain ⟨_,_,rfl⟩:=ht
    simp at ht'
  rw [he,card_union_of_disjoint hd]
  simp [L,R]

#print axioms join
#print axioms join_active
end UnifiedBlockData
