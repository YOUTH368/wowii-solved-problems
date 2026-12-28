/- SPDX-License-Identifier: MIT -/
import LooseTreeConnectivity
import Mathlib.Tactic.FinCases
namespace FiveRowConnectivity
open Finset Relation
variable {R:Type*} [DecidableEq R]

abbrev Path (R:Type*) := Fin 5 → R
def starts (T:Path R) : Finset R := univ.image T

def Adj (sigma:R → R) (T:Path R) (x y:R) : Prop :=
  (x∉starts T ∧ y=sigma x) ∨
  (x=T 0∧y=T 1) ∨ (x=T 2∧y=T 3) ∨
  (x=sigma (T 1)∧y=sigma (T 2)) ∨ (x=sigma (T 3)∧y=sigma (T 4)) ∨
  (x=T 4∧y=sigma (T 0))

theorem recon01 (sigma:R → R) (T:Path R) : EqvGen (Adj sigma T) (T 0) (T 1) :=
  EqvGen.rel _ _ (Or.inr (Or.inl ⟨rfl,rfl⟩))
theorem recon23 (sigma:R → R) (T:Path R) : EqvGen (Adj sigma T) (T 2) (T 3) :=
  EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
theorem recon12 (sigma:R → R) (T:Path R) : EqvGen (Adj sigma T) (sigma (T 1)) (sigma (T 2)) :=
  EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
theorem recon34 (sigma:R → R) (T:Path R) : EqvGen (Adj sigma T) (sigma (T 3)) (sigma (T 4)) :=
  EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
theorem recon40 (sigma:R → R) (T:Path R) : EqvGen (Adj sigma T) (T 4) (sigma (T 0)) :=
  EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))

theorem walk (sigma:R → R) (T:Path R) (x:R) (t:ℕ)
    (h:∀ j < t,sigma^[j] x∉starts T) :
    EqvGen (Adj sigma T) x (sigma^[t] x) := by
  induction t with
  | zero => exact EqvGen.refl _
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact EqvGen.trans _ _ _ (ih (fun j hj=>h j (by omega)))
      (EqvGen.rel _ _ (Or.inl ⟨h t (by omega),rfl⟩))

theorem every_row_reaches_cut (sigma:R → R) (T:Path R) (x:R)
    (h:∃ i:Fin 5,∃ t:ℕ,sigma^[t] x=T i) :
    ∃ i:Fin 5,EqvGen (Adj sigma T) x (T i) := by
  classical
  have hex:∃ t:ℕ,sigma^[t] x∈starts T := by
    obtain ⟨i,t,ht⟩:=h
    exact ⟨t,mem_image.mpr ⟨i,mem_univ _,ht.symm⟩⟩
  let t:=Nat.find hex
  have ht:sigma^[t] x∈starts T:=Nat.find_spec hex
  obtain ⟨i,_,hi⟩:=mem_image.mp ht
  have hw:=walk sigma T x t (fun j hj=>Nat.find_min hex hj)
  exact ⟨i,hi.symm ▸ hw⟩

def nextOne (i:Fin 5) : Fin 5 :=
  if i=0 then 2 else if i=1 then 0 else if i=2 then 4 else if i=3 then 1 else 3
def nextThree (i:Fin 5) : Fin 5 :=
  if i=0 then 2 else if i=1 then 1 else if i=2 then 4 else if i=3 then 3 else 0

theorem cut_connected_one (sigma:R → R) (T:Path R)
    (hseg:∀ i:Fin 5,EqvGen (Adj sigma T) (sigma (T i)) (T (nextOne i))) :
    ∀ i:Fin 5,EqvGen (Adj sigma T) (T 0) (T i) := by
  have h1:=recon01 sigma T
  have s3:EqvGen (Adj sigma T) (sigma (T 3)) (T 1):=hseg 3
  have s4:EqvGen (Adj sigma T) (sigma (T 4)) (T 3):=hseg 4
  have s0:EqvGen (Adj sigma T) (sigma (T 0)) (T 2):=hseg 0
  have h3:=EqvGen.trans _ _ _ h1
    (EqvGen.trans _ _ _ (EqvGen.symm _ _ s3)
      (EqvGen.trans _ _ _ (recon34 sigma T) s4))
  have h2:=EqvGen.trans _ _ _ h3 (EqvGen.symm _ _ (recon23 sigma T))
  have h4:=EqvGen.trans _ _ _ h2
    (EqvGen.trans _ _ _ (EqvGen.symm _ _ s0) (EqvGen.symm _ _ (recon40 sigma T)))
  intro i
  fin_cases i
  · exact EqvGen.refl _
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem cut_connected_three (sigma:R → R) (T:Path R)
    (hseg:∀ i:Fin 5,EqvGen (Adj sigma T) (sigma (T i)) (T (nextThree i))) :
    ∀ i:Fin 5,EqvGen (Adj sigma T) (T 0) (T i) := by
  have h1:=recon01 sigma T
  have s1:EqvGen (Adj sigma T) (sigma (T 1)) (T 1):=hseg 1
  have s2:EqvGen (Adj sigma T) (sigma (T 2)) (T 4):=hseg 2
  have s0:EqvGen (Adj sigma T) (sigma (T 0)) (T 2):=hseg 0
  have h4:=EqvGen.trans _ _ _ h1
    (EqvGen.trans _ _ _ (EqvGen.symm _ _ s1)
      (EqvGen.trans _ _ _ (recon12 sigma T) s2))
  have h2:=EqvGen.trans _ _ _ h4 (EqvGen.trans _ _ _ (recon40 sigma T) s0)
  have h3:=EqvGen.trans _ _ _ h2 (recon23 sigma T)
  intro i
  fin_cases i
  · exact EqvGen.refl _
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem connected (sigma:R → R) (T:Path R)
    (hcover:∀ x,∃ i:Fin 5,∃ t:ℕ,sigma^[t] x=T i)
    (hcut:∀ i:Fin 5,EqvGen (Adj sigma T) (T 0) (T i)) :
    ∀x y,EqvGen (Adj sigma T) x y := by
  intro x y
  obtain ⟨i,hi⟩:=every_row_reaches_cut sigma T x (hcover x)
  obtain ⟨j,hj⟩:=every_row_reaches_cut sigma T y (hcover y)
  exact EqvGen.trans _ _ _ hi
    (EqvGen.trans _ _ _ (EqvGen.symm _ _ (hcut i))
      (EqvGen.trans _ _ _ (hcut j) (EqvGen.symm _ _ hj)))

theorem segment (sigma:R → R) (T:Path R) (i j:Fin 5) (t:ℕ)
    (ht:sigma^[t] (sigma (T i))=T j)
    (h:∀ s < t,sigma^[s] (sigma (T i))∉starts T) :
    EqvGen (Adj sigma T) (sigma (T i)) (T j) := ht ▸ walk sigma T _ t h

#print axioms walk
#print axioms every_row_reaches_cut
#print axioms segment
#print axioms cut_connected_one
#print axioms cut_connected_three
#print axioms connected
end FiveRowConnectivity
