/- SPDX-License-Identifier: MIT -/
import OrbitListCover
import Mathlib.Data.Finset.Dedup
import Mathlib.Tactic

set_option warningAsError true
namespace EPGLayer
open Finset
variable {V : Type*}

def layerEdge (b : Bool) : Sym2 V → Sym2 (Bool × V) :=
  Sym2.map (fun x => (b,x))

def spokeEdge (x : V) : Sym2 (Bool × V) := s((false,x),(true,x))

theorem layerEdge_injective (b : Bool) : Function.Injective (layerEdge (V:=V) b) := by
  apply Sym2.map.injective
  intro x y h
  exact congrArg Prod.snd h

theorem spokeEdge_injective : Function.Injective (spokeEdge (V:=V)) := by
  intro x y h
  unfold spokeEdge at h
  rw [Sym2.eq_iff] at h
  simpa using h

/-- Unordered edges from opposite horizontal layers never coincide. -/
theorem layerEdge_ne_of_bool_ne {b c : Bool} (hbc : b ≠ c) (e f : Sym2 V) :
    layerEdge b e ≠ layerEdge c f := by
  refine Sym2.ind ?_ e
  intro x y
  refine Sym2.ind ?_ f
  intro z w h
  simp only [layerEdge,Sym2.map_mk,Sym2.eq_iff] at h
  rcases h with ⟨h,_⟩|⟨h,_⟩
  · exact hbc (congrArg Prod.fst h)
  · exact hbc (congrArg Prod.fst h)

/-- A horizontal layer edge cannot coincide with a vertical spoke. -/
theorem layerEdge_ne_spoke (b : Bool) (e : Sym2 V) (x : V) :
    layerEdge b e ≠ spokeEdge x := by
  refine Sym2.ind ?_ e
  intro a c h
  simp only [layerEdge,spokeEdge,Sym2.map_mk,Sym2.eq_iff] at h
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have hf : b=false := congrArg Prod.fst h1
    have ht : b=true := congrArg Prod.fst h2
    simp [hf] at ht
  · have ht : b=true := congrArg Prod.fst h1
    have hf : b=false := congrArg Prod.fst h2
    simp [hf] at ht

variable [DecidableEq V]

/-- Finite actual unordered prism edge set for specified horizontal edge sets
and spoke labels. -/
def prismCover (L R : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 (Bool×V)) :=
  (L.image (layerEdge false)) ∪ (R.image (layerEdge true)) ∪ S.image spokeEdge

theorem opposite_layer_disjoint (L R : Finset (Sym2 V)) :
    Disjoint (L.image (layerEdge false)) (R.image (layerEdge true)) := by
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨a,_,ha⟩ := mem_image.mp he
  obtain ⟨b,_,hb⟩ := mem_image.mp hf
  exact layerEdge_ne_of_bool_ne (by decide) a b (ha.trans hb.symm)

theorem layer_spoke_disjoint (b : Bool) (L : Finset (Sym2 V)) (S : Finset V) :
    Disjoint (L.image (layerEdge b)) (S.image spokeEdge) := by
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨a,_,ha⟩ := mem_image.mp he
  obtain ⟨b,_,hb⟩ := mem_image.mp hf
  exact layerEdge_ne_spoke _ a b (ha.trans hb.symm)

theorem prismCover_card (L R : Finset (Sym2 V)) (S : Finset V) :
    (prismCover L R S).card = L.card + R.card + S.card := by
  unfold prismCover
  have h : Disjoint ((L.image (layerEdge false)) ∪ (R.image (layerEdge true)))
      (S.image spokeEdge) := by
    rw [Finset.disjoint_left]
    intro e he hs
    rcases mem_union.mp he with he|he
    · exact Finset.disjoint_left.mp (layer_spoke_disjoint false L S) he hs
    · exact Finset.disjoint_left.mp (layer_spoke_disjoint true R S) he hs
  rw [Finset.card_union_of_disjoint h,
    Finset.card_union_of_disjoint (opposite_layer_disjoint L R),
    card_image_of_injective _ (layerEdge_injective false),
    card_image_of_injective _ (layerEdge_injective true),
    card_image_of_injective _ spokeEdge_injective]

/-- Directed representative lists, with exactly the same layer/spoke construction
as HolePairing.joined. -/
def liftDir (b : Bool) (xs : List (V×V)) : List ((Bool×V)×(Bool×V)) :=
  xs.map (fun e => ((b,e.1),(b,e.2)))

def spokeDir (xs : List V) : List ((Bool×V)×(Bool×V)) :=
  xs.map (fun x => ((false,x),(true,x)))

def joinedDir (xs ys : List (V×V)) (ss : List V) : List ((Bool×V)×(Bool×V)) :=
  liftDir false xs ++ liftDir true ys ++ spokeDir ss

omit [DecidableEq V] in
/-- Mapping joined directed edge lists to actual unordered edges commutes
with the two horizontal embeddings and vertical spoke embedding. -/
theorem joined_unordered (xs ys : List (V×V)) (ss : List V) :
    EPGOrbit.unorderedList (joinedDir xs ys ss) =
      (EPGOrbit.unorderedList xs).map (layerEdge false) ++
      (EPGOrbit.unorderedList ys).map (layerEdge true) ++ ss.map spokeEdge := by
  simp [joinedDir,liftDir,spokeDir,EPGOrbit.unorderedList,layerEdge,spokeEdge,
    List.map_append,List.map_map,Function.comp_def,Sym2.map_mk]

/-- A joined directed list yields exactly the actual unordered prism union. -/
theorem joined_unordered_cover (xs ys : List (V×V)) (ss : List V) :
    (EPGOrbit.unorderedList (joinedDir xs ys ss)).toFinset =
      prismCover (EPGOrbit.unorderedList xs).toFinset
        (EPGOrbit.unorderedList ys).toFinset ss.toFinset := by
  rw [joined_unordered]
  ext e
  simp [prismCover,List.mem_map,Finset.mem_image]

omit [DecidableEq V] in
/-- If each component itself has no repeated unordered edge, the joined list
cannot create one, because the three embeddings are injective and disjoint. -/
theorem joined_unordered_nodup (xs ys : List (V×V)) (ss : List V)
    (hx : (EPGOrbit.unorderedList xs).Nodup) (hy : (EPGOrbit.unorderedList ys).Nodup)
    (hs : ss.Nodup) : (EPGOrbit.unorderedList (joinedDir xs ys ss)).Nodup := by
  rw [joined_unordered,List.nodup_append,List.nodup_append]
  refine ⟨⟨hx.map (layerEdge_injective false),hy.map (layerEdge_injective true),?_⟩,
    hs.map spokeEdge_injective,?_⟩
  · intro a ha b hb
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hb
    exact layerEdge_ne_of_bool_ne (by decide) e f
  · intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
      exact layerEdge_ne_spoke false e x
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
      exact layerEdge_ne_spoke true e x

#print axioms layerEdge_injective
#print axioms spokeEdge_injective
#print axioms layerEdge_ne_of_bool_ne
#print axioms layerEdge_ne_spoke
#print axioms opposite_layer_disjoint
#print axioms layer_spoke_disjoint
#print axioms prismCover_card
#print axioms joined_unordered
#print axioms joined_unordered_cover
#print axioms joined_unordered_nodup
end EPGLayer
