/- SPDX-License-Identifier: MIT -/
import PortConnectivity
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
namespace LooseTreeConnectivity
open Relation Finset
variable {R Q:Type*} [DecidableEq R] [DecidableEq Q]

abbrev Gadget (R:Type*) := Fin 3 → R

def starts (T:Gadget R) : Finset R := univ.image T
def residues (rho:R → Q) (T:Gadget R) : Finset Q := (starts T).image rho

def used (G:List (Gadget R)) : Finset R := G.toFinset.biUnion starts

def recon (sigma:R → R) (T:Gadget R) (x y:R) : Prop :=
  (x=T 0∧y=T 1) ∨ (x=sigma (T 1)∧y=sigma (T 2)) ∨ (x=T 2∧y=sigma (T 0))

def activeAdj (sigma:R → R) (rho:R → Q) (P:Finset Q) (G:List (Gadget R)) (x y:R) : Prop :=
  rho x∈P ∧ rho y∈P ∧
  ((x∉used G ∧ y=sigma x) ∨ ∃T∈G,recon sigma T x y)

def cutRel (sigma:R → R) (r:R) (x y:R) : Prop := x≠r ∧ y=sigma x

omit [DecidableEq R] in
theorem eqv_lift {A B:R → R → Prop} (h:∀x y,A x y → EqvGen B x y) {x y:R} (p:EqvGen A x y) :
    EqvGen B x y := by
  induction p with
  | rel a b hp => exact h a b hp
  | refl a => exact EqvGen.refl _
  | symm a b _ ih => exact EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

theorem cut_reach (sigma:R → R) (x r:R) (h:∃t:ℕ,sigma^[t] x=r) :
    EqvGen (cutRel sigma r) x r := by
  classical
  let t:=Nat.find h
  have ht:sigma^[t] x=r:=Nat.find_spec h
  have hw : ∀j≤t,EqvGen (cutRel sigma r) x (sigma^[j] x) := by
    intro j hj
    induction j with
    | zero => exact EqvGen.refl _
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hn:sigma^[j] x≠r:=Nat.find_min h (by dsimp [t] at hj;omega)
      exact EqvGen.trans _ _ _ (ih (by omega)) (EqvGen.rel _ _ ⟨hn,rfl⟩)
  exact ht ▸ hw t le_rfl

omit [DecidableEq R] [DecidableEq Q] in
theorem cut_residue (sigma:R → R) (rho:R → Q) (hs:∀x,rho (sigma x)=rho x) {r x y:R}
    (hp:EqvGen (cutRel sigma r) x y) : rho x=rho y := by
  induction hp with
  | rel a b hab => rw [hab.2,hs]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- Lift a single-cut path in a residue untouched by previous gadgets.
The new gadget has only one row start in that residue. -/
theorem fresh_cut_path (sigma:R → R) (rho:R → Q) (hs:∀x,rho (sigma x)=rho x)
    (P:Finset Q) (G:List (Gadget R)) (T:Gadget R) (j:Fin 3)
    (hused:∀x∈used G,rho x∈P) (hnew:rho (T j)∉P)
    (hdis:Function.Injective (rho∘T))
    (x:R) (hx:rho x=rho (T j))
    (horbit:∀x y,rho x=rho y → ∃t:ℕ,sigma^[t] x=y) :
    EqvGen (activeAdj sigma rho (P∪residues rho T) (T::G)) x (T j) := by
  have hc:=cut_reach sigma x (T j) (horbit x _ hx)
  have hrho : rho (T j)∈P∪residues rho T := mem_union_right _ (mem_image.mpr ⟨T j,mem_image.mpr ⟨j,mem_univ _,rfl⟩,rfl⟩)
  -- Retain the residue as an explicit invariant while lifting the path.
  have hlift : ∀a b,EqvGen (cutRel sigma (T j)) a b → rho a=rho (T j) → 
      EqvGen (activeAdj sigma rho (P∪residues rho T) (T::G)) a b := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      intro hr
      have hrb:rho b=rho (T j):=by rw [hab.2,hs,hr]
      refine EqvGen.rel _ _ ⟨hr ▸ hrho,hrb ▸ hrho,Or.inl ⟨?_,hab.2⟩⟩
      intro hu
      have hu':a∈starts T∨a∈used G:=by simpa [used,List.toFinset_cons,biUnion_insert,mem_union] using hu
      rcases hu' with hu'|hu'
      · obtain ⟨i,_,he⟩:=mem_image.mp hu'
        have heq:i=j:=hdis (by change rho (T i)=rho (T j);rw [he,hr])
        exact hab.1 (heq ▸ he.symm)
      · exact hnew (hr ▸ hused a hu')
    | refl a => intro _;exact EqvGen.refl _
    | symm a b hab ih =>
      intro hr
      have hr':rho a=rho (T j):=(cut_residue sigma rho hs hab).trans hr
      exact EqvGen.symm _ _ (ih hr')
    | trans a b c hab hbc ih1 ih2 =>
      intro hr
      have hr':rho b=rho (T j):=(cut_residue sigma rho hs hab).symm.trans hr
      exact EqvGen.trans _ _ _ (ih1 hr) (ih2 hr')
  exact hlift _ _ hc hx

theorem recon_left (sigma:R → R) (rho:R → Q) (P:Finset Q) (G:List (Gadget R)) (T:Gadget R) :
    EqvGen (activeAdj sigma rho (P∪residues rho T) (T::G)) (T 0) (T 1) := by
  apply EqvGen.rel
  refine ⟨?_,?_,Or.inr ⟨T,by simp,Or.inl ⟨rfl,rfl⟩⟩⟩ <;>
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_image.mpr ⟨_,mem_univ _,rfl⟩,rfl⟩)

theorem recon_middle (sigma:R → R) (rho:R → Q) (hs:∀x,rho (sigma x)=rho x)
    (P:Finset Q) (G:List (Gadget R)) (T:Gadget R) :
    EqvGen (activeAdj sigma rho (P∪residues rho T) (T::G)) (sigma (T 1)) (sigma (T 2)) := by
  apply EqvGen.rel
  refine ⟨?_,?_,Or.inr ⟨T,by simp,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩⟩ <;>
    rw [hs] <;> exact mem_union_right _ (mem_image.mpr ⟨_,mem_image.mpr ⟨_,mem_univ _,rfl⟩,rfl⟩)

theorem recon_right (sigma:R → R) (rho:R → Q) (hs:∀x,rho (sigma x)=rho x)
    (P:Finset Q) (G:List (Gadget R)) (T:Gadget R) :
    EqvGen (activeAdj sigma rho (P∪residues rho T) (T::G)) (T 2) (sigma (T 0)) := by
  apply EqvGen.rel
  refine ⟨?_,?_,Or.inr ⟨T,by simp,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩⟩
  · exact mem_union_right _ (mem_image.mpr ⟨_,mem_image.mpr ⟨2,mem_univ _,rfl⟩,rfl⟩)
  · rw [hs]
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_image.mpr ⟨0,mem_univ _,rfl⟩,rfl⟩)

theorem merge_gadget (sigma:R → R) (rho:R → Q) (hs:∀x,rho (sigma x)=rho x)
    (P:Finset Q) (G:List (Gadget R)) (T:Gadget R) (j:Fin 3)
    (hused:∀x∈used G,rho x∈P) (hj:rho (T j)∈P)
    (hnew:∀i:Fin 3,i≠j → rho (T i)∉P)
    (hdis:Function.Injective (rho∘T))
    (horbit:∀x y,rho x=rho y → ∃t:ℕ,sigma^[t] x=y)
    (hconn:∀x y,rho x∈P → rho y∈P → EqvGen (activeAdj sigma rho P G) x y) :
    ∀x y,rho x∈P∪residues rho T → rho y∈P∪residues rho T → 
      EqvGen (activeAdj sigma rho (P∪residues rho T) (T::G)) x y := by
  let A:=activeAdj sigma rho (P∪residues rho T) (T::G)
  have hL:=recon_left sigma rho P G T
  have hM:=recon_middle sigma rho hs P G T
  have hR:=recon_right sigma rho hs P G T
  have hf : ∀i:Fin 3,i≠j → EqvGen A (sigma (T i)) (T i) :=
    fun i hi=>fresh_cut_path sigma rho hs P G T i hused (hnew i hi) hdis _ (hs _) horbit
  have bridge : EqvGen A (T j) (sigma (T j)) := by
    fin_cases j
    · exact EqvGen.trans _ _ _ hL (EqvGen.trans _ _ _ (EqvGen.symm _ _ (hf 1 (by decide)))
        (EqvGen.trans _ _ _ hM (EqvGen.trans _ _ _ (hf 2 (by decide)) hR)))
    · exact EqvGen.trans _ _ _ (EqvGen.symm _ _ hL)
        (EqvGen.trans _ _ _ (EqvGen.symm _ _ (hf 0 (by decide)))
        (EqvGen.trans _ _ _ (EqvGen.symm _ _ hR)
        (EqvGen.trans _ _ _ (EqvGen.symm _ _ (hf 2 (by decide))) (EqvGen.symm _ _ hM))))
    · exact EqvGen.trans _ _ _ hR
        (EqvGen.trans _ _ _ (hf 0 (by decide))
        (EqvGen.trans _ _ _ hL (EqvGen.trans _ _ _ (EqvGen.symm _ _ (hf 1 (by decide))) hM)))
  have old_lift : ∀x y,activeAdj sigma rho P G x y → EqvGen A x y := by
    intro x y ⟨hx,hy,h⟩
    rcases h with h|h
    · obtain ⟨hnot,rfl⟩:=h
      by_cases hm:x∈starts T
      · obtain ⟨i,_,hi⟩:=mem_image.mp hm
        have he:i=j:=by by_contra hn; exact hnew i hn (hi ▸ hx)
        rw [he] at hi
        rw [←hi]
        exact bridge
      · refine EqvGen.rel _ _ ⟨mem_union_left _ hx,mem_union_left _ hy,Or.inl ⟨?_,rfl⟩⟩
        intro hh
        have : x∈starts T∨x∈used G := by simpa [used,List.toFinset_cons,biUnion_insert,mem_union] using hh
        exact this.elim hm hnot
    · obtain ⟨U,hU,hxy⟩:=h
      exact EqvGen.rel _ _ ⟨mem_union_left _ hx,mem_union_left _ hy,Or.inr ⟨U,by simp [hU],hxy⟩⟩
  have allcut : ∀i:Fin 3,EqvGen A (sigma (T i)) (T i) := by
    intro i
    by_cases h:i=j
    · subst i;exact EqvGen.symm _ _ bridge
    · exact hf i h
  have to0 : ∀i:Fin 3,EqvGen A (T i) (T 0) := by
    intro i
    fin_cases i
    · exact EqvGen.refl _
    · exact EqvGen.symm _ _ hL
    · exact EqvGen.trans _ _ _ hR (allcut 0)
  have reachRoot : ∀x,rho x∈P∪residues rho T → EqvGen A x (T j) := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact eqv_lift old_lift (hconn x (T j) hx hj)
    · obtain ⟨r,hr,he⟩:=mem_image.mp hx
      obtain ⟨i,_,rfl⟩:=mem_image.mp hr
      by_cases hi:i=j
      · subst i;exact eqv_lift old_lift (hconn x _ (he ▸ hj) hj)
      · have hpath:=fresh_cut_path sigma rho hs P G T i hused (hnew i hi) hdis x he.symm horbit
        exact EqvGen.trans _ _ _ hpath (EqvGen.trans _ _ _ (to0 i) (EqvGen.symm _ _ (to0 j)))
  intro x y hx hy
  exact EqvGen.trans _ _ _ (reachRoot x hx) (EqvGen.symm _ _ (reachRoot y hy))

/-- Newest-first loose-tree construction, beginning with one residue. -/
inductive Growth (rho:R → Q) (q0:Q) : Finset Q → List (Gadget R) → Prop
  | nil : Growth rho q0 {q0} []
  | cons {P G} (T:Gadget R) (j:Fin 3) (prev:Growth rho q0 P G)
      (hj:rho (T j)∈P) (hnew:∀ i:Fin 3,i≠j → rho (T i)∉P)
      (hinj:Function.Injective (rho∘T)) :
      Growth rho q0 (P∪residues rho T) (T::G)

theorem growth_used (rho:R → Q) (q0:Q) {P:Finset Q} {G:List (Gadget R)}
    (h:Growth rho q0 P G) : ∀x∈used G,rho x∈P := by
  induction h with
  | nil => simp [used]
  | @cons P G T j prev hj hnew hinj ih =>
    intro x hx
    have hx':x∈starts T∨x∈used G:=by
      simpa [used,List.toFinset_cons,biUnion_insert,mem_union] using hx
    rcases hx' with hx'|hx'
    · exact mem_union_right _ (mem_image.mpr ⟨x,hx',rfl⟩)
    · exact mem_union_left _ (ih x hx')

omit [DecidableEq Q] in
theorem base_connected (sigma:R → R) (rho:R → Q) (q0:Q)
    (hs:∀x,rho (sigma x)=rho x)
    (horbit:∀x y,rho x=rho y → ∃t:ℕ,sigma^[t] x=y)
    (x y:R) (hx:rho x∈({q0}:Finset Q)) (hy:rho y∈({q0}:Finset Q)) :
    EqvGen (activeAdj sigma rho {q0} []) x y := by
  have hiter:∀t:ℕ,rho (sigma^[t] x)=rho x:=by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply',hs,ih]
  have hreach:∀t:ℕ,EqvGen (activeAdj sigma rho {q0} []) x (sigma^[t] x) := by
    intro t
    induction t with
    | zero => exact EqvGen.refl _
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact EqvGen.trans _ _ _ ih (EqvGen.rel _ _
        ⟨(hiter t).symm ▸ hx,by rw [hs,hiter];exact hx,
         Or.inl ⟨by simp [used],rfl⟩⟩)
  obtain ⟨t,ht⟩:=horbit x y ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
  exact ht ▸ hreach t

theorem connected_of_growth (sigma:R → R) (rho:R → Q) (q0:Q)
    (hs:∀x,rho (sigma x)=rho x)
    (horbit:∀x y,rho x=rho y → ∃t:ℕ,sigma^[t] x=y)
    {P:Finset Q} {G:List (Gadget R)} (h:Growth rho q0 P G) :
    ∀x y,rho x∈P → rho y∈P → EqvGen (activeAdj sigma rho P G) x y := by
  induction h with
  | nil => exact base_connected sigma rho q0 hs horbit
  | @cons P G T j prev hj hnew hinj ih =>
    exact merge_gadget sigma rho hs P G T j (growth_used rho q0 prev) hj hnew hinj horbit ih

theorem connected_full (sigma:R → R) (rho:R → Q) (q0:Q)
    (hs:∀x,rho (sigma x)=rho x)
    (horbit:∀x y,rho x=rho y → ∃t:ℕ,sigma^[t] x=y)
    {P:Finset Q} {G:List (Gadget R)} (h:Growth rho q0 P G) (hall:∀x,rho x∈P) :
    ∀x y, EqvGen (activeAdj sigma rho P G) x y :=
  fun x y=>connected_of_growth sigma rho q0 hs horbit h x y (hall x) (hall y)

#print axioms growth_used
#print axioms base_connected
#print axioms connected_of_growth
#print axioms connected_full
#print axioms cut_reach
#print axioms fresh_cut_path
#print axioms merge_gadget
end LooseTreeConnectivity
