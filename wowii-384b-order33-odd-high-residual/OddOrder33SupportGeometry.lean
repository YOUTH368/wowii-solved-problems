import OddAOnlyFinal
import OddOrder33RepeatedBReduction
import OddTripleCanonicalExclusion

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A maximum cut with fifteen high vertices on its large side cannot have
a degree-two low whose two support vertices both lie on that large side. -/
theorem odd_order33_t31_h29_no_wholly_large_support
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    {a s t : V} (ha : a∈lowTwo G) (hs : s∈highSide G c q) (hT : t∈highSide G c q)
    (hN : cutNbrs G a={s,t}) : False := by
  classical
  have hInd := odd_order33_t31_h29_lowTwo_independent G hc hShape hn hh ht hF c hMax q hA
  obtain ⟨x,y,l,hl,hIm,hx,hy,hxy,hL,hTri⟩ :=
    odd_order33_t31_h29_independent_support_trichotomy G hc hShape hn hh ht hF c hMax q hA hInd
  let T := (univ:Finset (Fin 3)).filter (fun i=>y i∈highSide G c (!q))
  obtain ⟨hInj,hCases⟩ := hTri
  have haI : a∈(univ:Finset (Fin 3)).image l := hIm.symm ▸ ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp haI
  have hi : i∉T := by
    intro hi
    have hyB := (mem_filter.mp hi).2
    have hyp : y i∈({s,t}:Finset V) := (hL i).symm.trans hN ▸ mem_insert_of_mem (mem_singleton_self _)
    rw [mem_insert,mem_singleton] at hyp
    have hyA := hyp.elim (fun e=> e.symm ▸ hs) (fun e=>e.symm ▸ hT)
    have he : q=(!q) := (highSide_mem.mp hyA).2.symm.trans (highSide_mem.mp hyB).2
    cases q <;> cases he
  have hNot : T≠univ := fun e=>hi (e.symm ▸ mem_univ i)
  rcases hCases with ⟨hu,_,_⟩|⟨hu,_,_⟩|⟨hsize,him⟩
  · exact hNot hu
  · exact hNot hu
  · exact odd_order33_t31_h29_Aonly_impossible G hc hShape hn hh ht hF c hMax q hA
      x y l hl (fun j=>hIm ▸ mem_image_of_mem l (mem_univ j)) hx hy hxy hL ⟨hInj,hsize,him⟩

/-- For the actual order-33, count-31, high-29 canonical candidate, every
maximum cut with a size-fifteen high side has three pairwise-disjoint split
triangle supports. The terminal degree-four branch bound applies to the same cut. -/
theorem odd_order33_t31_h29_disjoint_split_supports
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15) :
    ∃ x y l : Fin 3→V, Function.Injective l ∧ univ.image l=lowTwo G ∧
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i,x i∈highSide G c q) ∧ (∀ i,y i∈highSide G c (!q)) ∧
      (∀ i,G.Adj (x i) (y i)) ∧ (∀ i,cutNbrs G (l i)={x i,y i}) ∧
      (Finset.filter (fun v=>(cutNbrs G v).card=4) (oddEffectiveFragile G c q)).card≤2 := by
  classical
  have hInd := odd_order33_t31_h29_lowTwo_independent G hc hShape hn hh ht hF c hMax q hA
  obtain ⟨x,y,l,hl,hIm,hx,hy,hxy,hL,hTri⟩ :=
    odd_order33_t31_h29_independent_support_trichotomy G hc hShape hn hh ht hF c hMax q hA hInd
  let T := (univ:Finset (Fin 3)).filter (fun i=>y i∈highSide G c (!q))
  obtain ⟨hInj,hCases⟩ := hTri
  have hLow (i : Fin 3) : l i∈lowTwo G := hIm ▸ mem_image_of_mem l (mem_univ i)
  have hSide (hu : T=univ) (i : Fin 3) : y i∈highSide G c (!q) := by
    have hm : i∈T := hu.symm ▸ mem_univ i
    exact (mem_filter.mp hm).2
  rcases hCases with ⟨hu,hxi,hyi⟩|⟨hu,hxi,hy2⟩|⟨hsize,him⟩
  · exact ⟨x,y,l,hl,hIm,hxi,hyi,hx,hSide hu,hxy,hL,
      odd_order33_t31_h29_split_degree_four_fragiles_le_two G hF hShape hn ht hh c hMax q hA
        x y l hxi hyi hl hx (hSide hu) hL⟩
  · exfalso
    change (T.image y).card=2 at hy2
    have hNo : ¬Function.Injective y := by
      intro hh
      rw [show T=univ from hu,card_image_of_injective _ hh] at hy2
      have hThree : (univ:Finset (Fin 3)).card=3 := by decide
      omega
    unfold Function.Injective at hNo
    push Not at hNo
    obtain ⟨i,j,he,hij⟩ := hNo
    have hSome : ∃ k : Fin 3,y k≠y i := by
      by_contra hh
      push Not at hh
      have hSub : T.image y⊆{y i} := by
        intro w hw
        obtain ⟨k,_,rfl⟩ := mem_image.mp hw
        exact mem_singleton.mpr (hh k)
      have hOne := card_le_card hSub
      rw [card_singleton] at hOne
      omega
    obtain ⟨k,hki⟩ := hSome
    have hik : i≠k := fun e=>hki (congrArg y e).symm
    have hjk : j≠k := fun e=>hki ((congrArg y e).symm.trans he.symm)
    obtain ⟨d,hd,hda,a,ha,s,t,hs,hT,hN⟩ :=
      odd_order33_t31_h29_repeated_B_reduces_to_Aonly G hShape hn hh ht hF c hMax q hA
        (hLow i) (hLow j) (hLow k) (fun e=>hij (hl e)) (fun e=>hik (hl e)) (fun e=>hjk (hl e))
        (hInd (l i) (hLow i) (l j) (hLow j)) (hx i) (hx j) (hx k)
        (fun e=>hij (hxi e)) (fun e=>hik (hxi e)) (fun e=>hjk (hxi e))
        (hSide hu i) (hSide hu k) hki.symm (hL i) (by rw [hL,←he]) (hL k)
    exact odd_order33_t31_h29_no_wholly_large_support G hc hShape hn hh ht hF d hd (!q) hda ha hs hT hN
  · exact (odd_order33_t31_h29_Aonly_impossible G hc hShape hn hh ht hF c hMax q hA
      x y l hl hLow hx hy hxy hL ⟨hInj,hsize,him⟩).elim

#print axioms odd_order33_t31_h29_no_wholly_large_support
#print axioms odd_order33_t31_h29_disjoint_split_supports
end Wowii384b.Kernel
