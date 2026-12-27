/- SPDX-License-Identifier: MIT -/
import ExtendedPetersen
import Mathlib.Tactic

set_option warningAsError true
namespace EPGGraph
open Finset EPGOrbit
variable {n : ℕ} [NeZero n]

/-- Horizontal neighbors of a cyclic-layer vertex, indexed in the two
orientations of the chosen length representatives. -/
def horizontalNeighbors (S : Finset (ZMod n)) (b : Bool) (x : ZMod n) :
    Finset (Bool×ZMod n) :=
  S.image (fun d => (b,x+d)) ∪ S.image (fun d => (b,x-d))

omit [NeZero n] in
/-- In a horizontal neighbor set, the layer agrees and the residue difference
or its negative lies in the chosen representative set. -/
theorem horizontalNeighbors_mem_iff (S : Finset (ZMod n)) (b c : Bool)
    (x y : ZMod n) :
    (c,y) ∈ horizontalNeighbors S b x ↔
      b=c ∧ (y-x ∈ S ∨ x-y ∈ S) := by
  unfold horizontalNeighbors
  simp only [mem_union,mem_image,Prod.mk.injEq]
  constructor
  · rintro (⟨d,hd,hbc,hxy⟩ | ⟨d,hd,hbc,hxy⟩)
    · exact ⟨hbc,Or.inl (by rw [←hxy,add_sub_cancel_left]; exact hd)⟩
    · exact ⟨hbc,Or.inr (by rw [←hxy,sub_sub_cancel]; exact hd)⟩
  · rintro ⟨hbc,h|h⟩
    · exact Or.inl ⟨y-x,h,hbc,by abel⟩
    · exact Or.inr ⟨x-y,h,hbc,by abel⟩

omit [NeZero n] in
/-- Each positive length contributes precisely two different horizontal
neighbors, and distinct representative lengths contribute disjoint neighbors. -/
theorem horizontalNeighbors_card (S : Finset (ZMod n)) (hS : NoOpposite S)
    (b : Bool) (x : ZMod n) : (horizontalNeighbors S b x).card = 2*S.card := by
  have hiA : Function.Injective (fun d : ZMod n => (b,x+d)) := by
    intro a c h
    exact add_left_cancel (congrArg Prod.snd h)
  have hiB : Function.Injective (fun d : ZMod n => (b,x-d)) := by
    intro a c h
    have hh : x-a=x-c := congrArg Prod.snd h
    have he := congrArg (fun z => x-z) hh
    simpa only [sub_sub_cancel] using he
  have hdis : Disjoint (S.image (fun d => (b,x+d))) (S.image (fun d => (b,x-d))) := by
    rw [Finset.disjoint_left]
    intro z hz hzn
    obtain ⟨a,ha,hae⟩ := mem_image.mp hz
    obtain ⟨c,hc,hce⟩ := mem_image.mp hzn
    have hh : x+a=x-c := congrArg Prod.snd (hae.trans hce.symm)
    have hneg : a= -c := add_left_cancel (by simpa only [sub_eq_add_neg] using hh)
    exact hS c hc (hneg ▸ ha)
  unfold horizontalNeighbors
  rw [card_union_of_disjoint hdis,card_image_of_injective _ hiA,
    card_image_of_injective _ hiB]
  omega

omit [NeZero n] in
/-- The unique vertical neighbor lies in the opposite layer, outside the
horizontal vertex set. -/
theorem horizontal_spoke_disjoint (S : Finset (ZMod n)) (b : Bool) (x : ZMod n) :
    Disjoint (horizontalNeighbors S b x) {(!b,x)} := by
  rw [Finset.disjoint_left]
  rintro ⟨c,y⟩ hh hs
  have hbc := (horizontalNeighbors_mem_iff S b c x y).mp hh
  have hsp := (mem_singleton.mp hs)
  have hc : c= !b := congrArg Prod.fst hsp
  have hbad : b = !b := hbc.1.trans hc
  cases b <;> simp at hbad

instance extendedPetersen_decidableAdj (R : Finset (ZMod n)) :
    DecidableRel (extendedPetersen R).Adj := by
  intro v w
  change Decidable (s(v,w) ∈ epgEdges R ∧ v ≠ w)
  infer_instance

/-- Exact neighbor Finset of the actual SimpleGraph. -/
theorem extendedPetersen_neighborFinset {R : Finset (ZMod n)}
    (hR : R ⊆ positiveLengths n) (b : Bool) (x : ZMod n) :
    (extendedPetersen R).neighborFinset (b,x) =
      horizontalNeighbors (sideLengths R b) b x ∪ {(!b,x)} := by
  classical
  ext ⟨c,y⟩
  rw [SimpleGraph.mem_neighborFinset,extendedPetersen_adj_iff hR,
    mem_union,horizontalNeighbors_mem_iff,mem_singleton]
  cases b <;> cases c <;> simp [Prod.mk.injEq]
  all_goals exact eq_comm

/-- Literal degree of the actual extended Petersen graph at a vertex:
twice the number of assigned positive lengths, plus its one spoke. -/
theorem extendedPetersen_degree {R : Finset (ZMod n)} (hR : R ⊆ positiveLengths n)
    (b : Bool) (x : ZMod n) :
    (extendedPetersen R).degree (b,x) = 2*(sideLengths R b).card+1 := by
  classical
  rw [←SimpleGraph.card_neighborFinset_eq_degree,extendedPetersen_neighborFinset hR,
    card_union_of_disjoint (horizontal_spoke_disjoint _ _ _),
    horizontalNeighbors_card _ (sideLengths_noOpposite hR b),
    card_singleton]

/-- For n=4k+1 and a selected set of k positive lengths, the actual extended
Petersen graph is (2k+1)-regular at every vertex. -/
theorem extendedPetersen_regular (k : ℕ) {R : Finset (ZMod (4*k+1))}
    (hR : R ⊆ positiveLengths (4*k+1)) (hcard : R.card=k)
    (v : Bool×ZMod (4*k+1)) : (extendedPetersen R).degree v=2*k+1 := by
  rcases v with ⟨b,x⟩
  rw [extendedPetersen_degree hR]
  cases b
  · simp [sideLengths,hcard]
  · simp only [sideLengths,otherLengths,Finset.card_sdiff_of_subset hR,card_positiveLengths,hcard]
    omega

#print axioms horizontalNeighbors_mem_iff
#print axioms horizontalNeighbors_card
#print axioms horizontal_spoke_disjoint
#print axioms extendedPetersen_neighborFinset
#print axioms extendedPetersen_degree
#print axioms extendedPetersen_regular
end EPGGraph
