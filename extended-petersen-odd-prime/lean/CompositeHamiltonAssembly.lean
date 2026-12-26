/- SPDX-License-Identifier: MIT -/
import CompositeHamiltonPaths
import GraphFactorColor
set_option warningAsError true
namespace EPGGeneral
open Set EPGHole EPGOrbit EPGGraph OddEPG

/-- Reindexing all near pieces by common key-support labels gives the exact
directed edge list of the selected spanning cycles in each layer. -/
theorem c_key_near_perm (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) :
    (g_orientedKey k d f b ++
      (List.ofFn f).flatMap (c_nearOnLabel k d f hf tail b)).Perm
      (cutHamiltonAll k d f tail b) := by
  have hNear := c_support_near_flatten_perm k d f hf tail b
  rw [← c_nearOnLabel_flatMap k d f hf tail b] at hNear
  unfold cutHamiltonAll g_orientedKey
  rw [List.ofFn_eq_map]
  exact key_near_reindex (List.finRange k)
    (fun i => orientPair (d b i) (pairForSide f b i))
    (fun i => c_nearAtSlot k d f tail b (i,false))
    (fun i => c_nearAtSlot k d f tail b (i,true))
    (cutHamiltonCycle k d f tail b) _ hNear
    (fun i _ => c_cycleBlock_perm k d f tail b i)

/-- A cut Hamilton decomposition of each actual layer, with one designated
key edge per cycle and matching common support, gives a complete
one-factorization of the literal extended Petersen graph.
No assumption of primality is made. The spanning cycle decomposition,
its exact unordered edge cover, and its edge-disjointness are hypotheses. -/
theorem composite_cutHamilton_factors (k : ℕ) (R : Finset (ZMod (4*k+1)))
    (hR : R ⊆ positiveLengths (4*k+1))
    (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (hpath : CutHamiltonPaths k d f tail)
    (hnd : ∀ b, (unorderedList (cutHamiltonAll k d f tail b)).Nodup)
    (hcover : ∀ b, (unorderedList (cutHamiltonAll k d f tail b)).toFinset =
      edgeCover (sideLengths R b)) :
    HasFactors (extendedPetersen R) (2*k+1) := by
  classical
  let H := List.ofFn f
  let K := g_orientedKey k d f
  let N := c_nearOnLabel k d f hf tail
  let L := cutHamiltonAll k d f tail
  let S := allSpokes (ZMod (4*k+1))
  have hH : H.Nodup := List.nodup_ofFn.mpr hf
  have hlen : H.length=2*k := by simp [H]
  have hkey : ∀ b v, deg (K b) v=if v∈H then 1 else 0 := by
    intro b v
    simpa only [K,H,List.mem_ofFn,Set.mem_range] using g_orientedKey_degree k d f hf b v
  have hnear : ∀ b v, v∈H → Near (N b v) v := by
    intro b v hv
    have hv' : v∈range f := List.mem_ofFn.mp hv
    simpa [N,c_nearOnLabel,hv'] using c_nearAtHole_near k d f hf tail b hpath ⟨v,hv'⟩
  have hperm : ∀ b, (K b ++ H.flatMap (N b)).Perm (L b) :=
    fun b => c_key_near_perm k d f hf tail b
  have hS : S.toFinset = Finset.univ := by simp [S,allSpokes]
  have hnodup : (unord (joined (L false) (L true) S)).Nodup :=
    EPGLayer.joined_unordered_nodup _ _ _ (hnd false) (hnd true) allSpokes_nodup
  have hcov := joined_cover_is_edgeSet hR (L false) (L true) S
    (hcover false) (hcover true) hS
  have hcov' : ∀ e : Sym2 (Bool×ZMod (4*k+1)), e∈unord (joined (L false) (L true) S)
      ↔ e∈(extendedPetersen R).edgeSet := by
    intro e
    change e∈unorderedList (EPGLayer.joinedDir _ _ S) ↔ _
    rw [← List.mem_toFinset]
    exact Set.ext_iff.mp hcov e
  rw [← hlen]
  exact concrete_hole_assembly _ K N H (complementSpokes H) S _ _
    (fun b => key_with_complement_degree (K b) H (hkey b)) hnear (hperm false) (hperm true)
    (spoke_complement_perm H hH) hnodup hcov'

/-- Literal exact chromatic index under the same explicit Hamilton
decomposition and selected-edge hypotheses. -/
theorem composite_cutHamilton_chromaticIndex (k : ℕ) (R : Finset (ZMod (4*k+1)))
    (hR : R ⊆ positiveLengths (4*k+1))
    (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (hpath : CutHamiltonPaths k d f tail)
    (hnd : ∀ b, (unorderedList (cutHamiltonAll k d f tail b)).Nodup)
    (hcover : ∀ b, (unorderedList (cutHamiltonAll k d f tail b)).toFinset =
      edgeCover (sideLengths R b)) :
    HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  classical
  exact hasFactors_chromaticIndex _ (composite_cutHamilton_factors k R hR d f hf tail hpath hnd hcover)

#print axioms c_key_near_perm
#print axioms composite_cutHamilton_factors
#print axioms composite_cutHamilton_chromaticIndex
end EPGGeneral
