/- SPDX-License-Identifier: MIT -/
import JoinedPartition
import GraphFactors
set_option warningAsError true
namespace EPGHole
variable {V : Type*} [DecidableEq V]

def holeBlock (N : Bool → V → List (Edge V)) (x : V) : Block V :=
  (N false x, N true x, [x])

def assemblyBlocks (K : Bool → List (Edge V)) (N : Bool → V → List (Edge V))
    (H C : List V) : List (Block V) :=
  (K false, K true, C) :: H.map (holeBlock N)

omit [DecidableEq V] in
theorem assemblyBlocks_left (K : Bool → List (Edge V)) (N : Bool → V → List (Edge V))
    (H C : List V) :
    leftAggregate (assemblyBlocks K N H C) = K false ++ H.flatMap (N false) := by
  simp [leftAggregate,assemblyBlocks,holeBlock,List.flatMap_map]

omit [DecidableEq V] in
theorem assemblyBlocks_right (K : Bool → List (Edge V)) (N : Bool → V → List (Edge V))
    (H C : List V) :
    rightAggregate (assemblyBlocks K N H C) = K true ++ H.flatMap (N true) := by
  simp [rightAggregate,assemblyBlocks,holeBlock,List.flatMap_map]

omit [DecidableEq V] in
theorem assemblyBlocks_spokes (K : Bool → List (Edge V)) (N : Bool → V → List (Edge V))
    (H C : List V) :
    spokeAggregate (assemblyBlocks K N H C) = C ++ H := by
  simp [spokeAggregate,assemblyBlocks,holeBlock,List.flatMap_map]

theorem assemblyBlocks_perfect (K : Bool → List (Edge V)) (N : Bool → V → List (Edge V))
    (H C : List V)
    (hk : ∀ b v, deg (K b) v+C.count v=1)
    (hn : ∀ b x, x∈H → Near (N b x) x) :
    ∀ block∈assemblyBlocks K N H C, Perfect (joinedBlock block) := by
  intro b hb
  simp only [assemblyBlocks,List.mem_cons,List.mem_map] at hb
  rcases hb with rfl | ⟨x,hx,rfl⟩
  · exact key_perfect _ _ _ (hk false) (hk true)
  · exact paired_hole_perfect _ _ x (hn false x hx) (hn true x hx)

/-- A key factor and one near-perfect pair for every common hole give
a factorization of the actual graph once the layer orbit list permutations
and actual target edge cover have been proved. -/
theorem concrete_hole_assembly (G : SimpleGraph (Bool × V))
    (K : Bool → List (Edge V)) (N : Bool → V → List (Edge V))
    (H C S : List V) (L R : List (Edge V))
    (hk : ∀ b v, deg (K b) v+C.count v=1)
    (hn : ∀ b x, x∈H → Near (N b x) x)
    (hl : (K false ++ H.flatMap (N false)).Perm L)
    (hr : (K true ++ H.flatMap (N true)).Perm R)
    (hs : (C++H).Perm S)
    (hnd : (unord (joined L R S)).Nodup)
    (hcover : ∀ e : Sym2 (Bool × V), e∈unord (joined L R S) ↔ e∈G.edgeSet) :
    HasFactors G (H.length+1) := by
  let bs := assemblyBlocks K N H C
  let ls := bs.map joinedBlock
  have hP : ∀ b∈bs, Perfect (joinedBlock b) := assemblyBlocks_perfect K N H C hk hn
  have hp := joined_target_perm bs L R S
    (by rw [assemblyBlocks_left]; exact hl)
    (by rw [assemblyBlocks_right]; exact hr)
    (by rw [assemblyBlocks_spokes]; exact hs)
  have he : ls.flatMap unord = unord (bs.flatMap joinedBlock) := by
    simp [ls,unord,List.flatMap_map,List.map_flatMap]
  have hu := hp.map (fun e=>s(e.1,e.2))
  have hlen : ls.length = H.length+1 := by simp [ls,bs,assemblyBlocks]
  rw [←hlen]
  apply graph_factors_of_lists G ls
  · intro xs hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact hP b hb
  · rw [he]
    exact hu.nodup_iff.mpr hnd
  · intro e
    rw [he]
    exact hu.mem_iff.trans (hcover e)

#print axioms assemblyBlocks_left
#print axioms assemblyBlocks_right
#print axioms assemblyBlocks_spokes
#print axioms assemblyBlocks_perfect
#print axioms concrete_hole_assembly
end EPGHole
