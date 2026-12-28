/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union

namespace ReserveRepair
open Finset

variable {G T : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq T]

def shifted (a : G) (Q : Finset G) : Finset G := Q.image (a+·)
def forbidden (U Q : Finset G) : Finset G := (U ×ˢ Q).image (fun p=>p.1-p.2)

theorem shifted_card (a : G) (Q : Finset G) : (shifted a Q).card=Q.card :=
  card_image_of_injective _ (fun _ _ h=>add_left_cancel h)

theorem forbidden_card (U Q : Finset G) : (forbidden U Q).card≤U.card*Q.card := by
  unfold forbidden
  exact card_image_le.trans (by rw [card_product])

theorem shifted_disjoint (U Q : Finset G) (a : G) (ha : a∉forbidden U Q) :
    Disjoint U (shifted a Q) := by
  rw [disjoint_left]
  intro x hxU hxQ
  obtain ⟨v,hv,rfl⟩:=mem_image.mp hxQ
  apply ha
  exact mem_image.mpr ⟨(a+v,v),mem_product.mpr ⟨hxU,hv⟩,by simp⟩

theorem one_shift (U Q R : Finset G) (i : ℕ) (hU : U.card≤8*i) (hQ : Q.card≤8)
    (hR : 64*i<R.card) : ∃ a∈R,Disjoint U (shifted a Q) := by
  have hF : (forbidden U Q).card≤64*i := by
    calc
      _ ≤ U.card*Q.card := forbidden_card U Q
      _ ≤ (8*i)*8 := Nat.mul_le_mul hU hQ
      _ = 64*i := by omega
  obtain ⟨a,ha,hna⟩ : ∃ a∈R,a∉forbidden U Q := by
    by_contra hn
    push Not at hn
    have hc:=card_le_card hn
    omega
  exact ⟨a,ha,shifted_disjoint U Q a hna⟩

/-- Deterministic greedy completion for bounded supports. Each residual
tag has its own allowed translates, all disjoint from the fixed main
placement U. Every earlier repair rules out at most 8·8 translations. -/
theorem reserve_pack (I : Finset T) (Q R : T→Finset G) (U : Finset G)
    (hQ : ∀ i∈I,(Q i).card≤8)
    (hR : ∀ i∈I,64*(I.card-1)<(R i).card)
    (hU : ∀ i∈I,∀ a∈R i,Disjoint U (shifted a (Q i))) :
    ∃ f : T→G,(∀ i∈I,f i∈R i) ∧
      (∀ i∈I,Disjoint U (shifted (f i) (Q i))) ∧
      ∀ i∈I,∀ j∈I,i≠j→Disjoint (shifted (f i) (Q i)) (shifted (f j) (Q j)) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _=>0,by simp,by simp,by simp⟩
  | @insert a I ha ih =>
    have hI : I⊆insert a I := subset_insert _ _
    have hQ' : ∀ i∈I,(Q i).card≤8 := fun i hi=>hQ i (hI hi)
    have hR' : ∀ i∈I,64*(I.card-1)<(R i).card := by
      intro i hi
      have h:=hR i (hI hi)
      rw [card_insert_of_notMem ha] at h
      omega
    have hU' : ∀ i∈I,∀ b∈R i,Disjoint U (shifted b (Q i)) :=
      fun i hi b hb=>hU i (hI hi) b hb
    obtain ⟨f,hf,hfU,hfd⟩:=ih hQ' hR' hU'
    let W := I.biUnion (fun i=>shifted (f i) (Q i))
    have hW : W.card≤8*I.card := by
      have hC : ∀ i∈I,(shifted (f i) (Q i)).card≤8 := by
        intro i hi
        rw [shifted_card]
        exact hQ' i hi
      calc
        W.card ≤ I.card*8 := card_biUnion_le_card_mul _ _ _ hC
        _ = 8*I.card := by omega
    have hRa : 64*I.card<(R a).card := by
      have h:=hR a (mem_insert_self _ _)
      rw [card_insert_of_notMem ha] at h
      omega
    obtain ⟨t,ht,htd⟩:=one_shift W (Q a) (R a) I.card hW (hQ a (mem_insert_self _ _)) hRa
    let f' := Function.update f a t
    have hsub (j : T) (hj : j∈I) : shifted (f j) (Q j)⊆W := by
      intro x hx
      exact mem_biUnion.mpr ⟨j,hj,hx⟩
    refine ⟨f',?_,?_,?_⟩
    · intro i hi
      by_cases he : i=a
      · subst i
        simpa [f'] using ht
      · have hi' : i∈I := (mem_insert.mp hi).resolve_left he
        simpa [f',Function.update_of_ne he] using hf i hi'
    · intro i hi
      by_cases he : i=a
      · subst i
        simpa [f'] using hU a (mem_insert_self _ _) t ht
      · have hi' : i∈I := (mem_insert.mp hi).resolve_left he
        simpa [f',Function.update_of_ne he] using hfU i hi'
    · intro i hi j hj hne
      by_cases hia : i=a
      · subst i
        have hja : j≠a := Ne.symm hne
        have hj' : j∈I := (mem_insert.mp hj).resolve_left hja
        simpa [f',Function.update_of_ne hja] using htd.symm.mono_right (hsub j hj')
      · by_cases hja : j=a
        · subst j
          have hi' : i∈I := (mem_insert.mp hi).resolve_left hia
          simpa [f',Function.update_of_ne hia] using htd.mono_left (hsub i hi')
        · have hi' : i∈I := (mem_insert.mp hi).resolve_left hia
          have hj' : j∈I := (mem_insert.mp hj).resolve_left hja
          simpa [f',Function.update_of_ne hia,Function.update_of_ne hja] using hfd i hi' j hj' hne

/-- A stronger readily applicable numeric form: at least 64 times the
number of residual tags are available for each tag. -/
theorem reserve_pack_card (I : Finset T) (Q R : T→Finset G) (U : Finset G)
    (hQ : ∀ i∈I,(Q i).card≤8)
    (hR : ∀ i∈I,64*I.card≤(R i).card)
    (hU : ∀ i∈I,∀ a∈R i,Disjoint U (shifted a (Q i))) :
    ∃ f : T→G,(∀ i∈I,f i∈R i) ∧
      (∀ i∈I,Disjoint U (shifted (f i) (Q i))) ∧
      ∀ i∈I,∀ j∈I,i≠j→Disjoint (shifted (f i) (Q i)) (shifted (f j) (Q j)) := by
  apply reserve_pack I Q R U hQ _ hU
  intro i hi
  have hI:=card_pos.mpr ⟨i,hi⟩
  have := hR i hi
  omega

/-- A family of main translations already placed outside R is preserved
when the remaining tags are repaired with R-only candidate translates. -/
theorem reserve_finish (A B : Finset T) (hAB : Disjoint A B)
    (Q : T→Finset G) (f : T→G) (C : T→Finset G) (R : Finset G)
    (hMain : ∀ i∈A,Disjoint R (shifted (f i) (Q i)))
    (hf : ∀ i∈A,∀ j∈A,i≠j→Disjoint (shifted (f i) (Q i)) (shifted (f j) (Q j)))
    (hq : ∀ i∈B,(Q i).card≤8) (hc : ∀ i∈B,64*(B.card-1)<(C i).card)
    (hr : ∀ i∈B,∀ t∈C i,shifted t (Q i)⊆R) :
    ∃ g : T→G, (∀ i∈A,g i=f i) ∧ (∀ i∈B,g i∈C i) ∧
      ∀ i∈A∪B,∀ j∈A∪B,i≠j→Disjoint (shifted (g i) (Q i)) (shifted (g j) (Q j)) := by
  let U:=A.biUnion (fun i=>shifted (f i) (Q i))
  have hUR : Disjoint U R := by
    rw [disjoint_left]
    intro z hz hR
    obtain ⟨i,hi,hzi⟩:=mem_biUnion.mp hz
    exact (disjoint_left.mp (hMain i hi)) hR hzi
  have hU : ∀ i∈B,∀ t∈C i,Disjoint U (shifted t (Q i)) :=
    fun i hi t ht=>hUR.mono_right (hr i hi t ht)
  obtain ⟨g,hg,hgU,hgd⟩:=reserve_pack B Q C U hq hc hU
  let g' := fun i=>if i∈A then f i else g i
  have ha (i : T) (hi : i∈A) : g' i=f i := by simp [g',hi]
  have hb (i : T) (hi : i∈B) : g' i=g i := by
    have hn : i∉A:=fun h=>(disjoint_left.mp hAB) h hi
    simp [g',hn]
  have hsub (i : T) (hi : i∈A) : shifted (f i) (Q i)⊆U :=
    fun z hz=>mem_biUnion.mpr ⟨i,hi,hz⟩
  refine ⟨g',ha,fun i hi=>hb i hi ▸ hg i hi,?_⟩
  intro i hi j hj hne
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · rw [ha i hi,ha j hj]; exact hf i hi j hj hne
  · rw [ha i hi,hb j hj]; exact (hgU j hj).mono_left (hsub i hi)
  · rw [hb i hi,ha j hj]; exact (hgU i hi).symm.mono_right (hsub j hj)
  · rw [hb i hi,hb j hj]; exact hgd i hi j hj hne

/-- For one nonempty support, there is a disjoint translate collection
within any candidate set A of cardinal at least ceil(|A|/64).
The greedy result is indexed and then converted to distinct translations. -/
theorem disjoint_translates (Q A : Finset G) (hQ : Q.card≤8) (hN : Q.Nonempty) (m : ℕ)
    (hm : 64*(m-1)<A.card) :
    ∃ B⊆A,B.card=m ∧ ∀ a∈B,∀ b∈B,a≠b→Disjoint (shifted a Q) (shifted b Q) := by
  classical
  obtain ⟨f,hf,_,hd⟩:=reserve_pack (univ : Finset (Fin m)) (fun _=>Q) (fun _=>A) ∅
    (fun _ _=>hQ) (by intro i _;simpa using hm) (by simp)
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    have h:=hd i (mem_univ _) j (mem_univ _) hn
    rw [he] at h
    obtain ⟨x,hx⟩:=hN
    exact (disjoint_left.mp h) (mem_image.mpr ⟨x,hx,rfl⟩) (mem_image.mpr ⟨x,hx,rfl⟩)
  let B:=univ.image f
  refine ⟨B,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
    exact hf i hi
  · dsimp [B]
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  · intro a ha b hb hne
    obtain ⟨i,hi',rfl⟩:=mem_image.mp ha
    obtain ⟨j,hj',rfl⟩:=mem_image.mp hb
    exact hd i hi' j hj' (fun he=>hne (congrArg f he))

theorem disjoint_translates_density (Q A : Finset G) (hQ : Q.card≤8) :
    ∃ B⊆A,A.card≤64*B.card ∧ ∀ a∈B,∀ b∈B,a≠b→Disjoint (shifted a Q) (shifted b Q) := by
  by_cases hN : Q.Nonempty
  · by_cases hA : A.Nonempty
    · let m:=(A.card+63)/64
      have ha:=card_pos.mpr hA
      obtain ⟨B,hB,hc,hd⟩:=disjoint_translates Q A hQ hN m (by dsimp [m];omega)
      exact ⟨B,hB,by dsimp [m] at hc;omega,hd⟩
    · have hA' : A=∅ := not_nonempty_iff_eq_empty.mp hA
      subst A
      exact ⟨∅,by simp,by simp,by simp⟩
  · have hQ' : Q=∅ := not_nonempty_iff_eq_empty.mp hN
    subst Q
    exact ⟨A,Subset.rfl,by omega,by simp [shifted]⟩

#print axioms shifted_card
#print axioms forbidden_card
#print axioms shifted_disjoint
#print axioms one_shift
#print axioms reserve_pack
#print axioms reserve_pack_card
#print axioms reserve_finish
#print axioms disjoint_translates
#print axioms disjoint_translates_density
end ReserveRepair
