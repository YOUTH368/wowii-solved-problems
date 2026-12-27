/- SPDX-License-Identifier: MIT -/
import GenericRainbowKey
set_option warningAsError true
namespace EPGGeneral
open Set EPGHole EPGOrbit EPGGraph OddEPG

/-- The chosen directed key edge cuts an odd spanning Hamilton cycle
into a path from its second endpoint back to its first. -/
def cutHamiltonPath (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1))
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) (i : Fin k) :
    List (ZMod (4*k+1)) :=
  (orientPair (d b i) (pairForSide f b i)).2 :: tail b i

/-- The complete directed representation of each chosen Hamilton cycle,
with its selected key edge first. -/
def cutHamiltonCycle (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1))
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) (i : Fin k) :
    List (Edge (ZMod (4*k+1))) :=
  [orientPair (d b i) (pairForSide f b i)] ++ pathEdges (cutHamiltonPath k d f tail b i)

def cutHamiltonAll (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1))
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) :
    List (Edge (ZMod (4*k+1))) :=
  (List.finRange k).flatMap (cutHamiltonCycle k d f tail b)

/-- Vertex order of the cut Hamilton paths. Every path is spanning with
no repeated labels, and the last vertex is the selected edge's first endpoint. -/
def CutHamiltonPaths (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1))
    (tail : Bool → Fin k → List (ZMod (4*k+1))) : Prop :=
  ∀ b i, (cutHamiltonPath k d f tail b i).Nodup ∧
    (tail b i).length % 2 = 0 ∧
    (∀ v, (cutHamiltonPath k d f tail b i).count v=1) ∧
    ((orientPair (d b i) (pairForSide f b i)).2 :: tail b i).getLast
      (List.cons_ne_nil _ _) = (orientPair (d b i) (pairForSide f b i)).1

def c_nearAtSlot (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1))
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) (p : Fin k × Bool) :
    List (Edge (ZMod (4*k+1))) :=
  if p.2 then pairedEdges (tail b p.1) else pairedEdges (cutHamiltonPath k d f tail b p.1)

theorem c_nearAtSlot_near (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (hpath : CutHamiltonPaths k d f tail)
    (b : Bool) (p : Fin k × Bool) :
    Near (c_nearAtSlot k d f tail b p) (((g_holeEquiv k d f hf b) p).val) := by
  change Near _ ((g_keyHoleMap k d f b p).val)
  rw [g_keyHoleMap_endpoint_raw]
  rcases p with ⟨i,t⟩
  obtain ⟨hn,he,hc,hl⟩ := hpath b i
  have hp := odd_path_near_split (orientPair (d b i) (pairForSide f b i)).2
    (tail b i) hn he hc
  cases t
  · simp only [Bool.false_eq_true,if_false,c_nearAtSlot]
    rw [hl] at hp
    exact hp.1
  · exact hp.2.1

/-- Slotwise partition by the selected edge and the two alternating pieces
requires no primality and no external Hamilton decomposition theorem. -/
theorem c_cycleBlock_perm (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1))
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) (i : Fin k) :
    ([orientPair (d b i) (pairForSide f b i)] ++ c_nearAtSlot k d f tail b (i,false) ++
      c_nearAtSlot k d f tail b (i,true)).Perm (cutHamiltonCycle k d f tail b i) := by
  unfold cutHamiltonCycle c_nearAtSlot
  simp only [Bool.false_eq_true,if_false,if_true,List.append_assoc]
  exact (path_split (cutHamiltonPath k d f tail b i)).symm.append_left _

noncomputable def c_nearAtHole (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool)
    (v : { v : ZMod (4*k+1) // v∈range f }) : List (Edge (ZMod (4*k+1))) :=
  c_nearAtSlot k d f tail b ((g_holeEquiv k d f hf b).symm v)

theorem c_nearAtHole_near (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool)
    (hpath : CutHamiltonPaths k d f tail)
    (v : { v : ZMod (4*k+1) // v∈range f }) :
    Near (c_nearAtHole k d f hf tail b v) v.val := by
  unfold c_nearAtHole
  have hn := c_nearAtSlot_near k d f hf tail hpath b ((g_holeEquiv k d f hf b).symm v)
  simpa only [Equiv.apply_symm_apply] using hn
/-- This list enumerates near-perfect matchings by the same support labels in
both layers. -/
noncomputable def c_supportNearList (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) :
    List (List (Edge (ZMod (4*k+1)))) :=
  List.ofFn (fun q => c_nearAtHole k d f hf tail b (supportAt f q))

/-- The support-index enumeration is a permutation of any enumeration of all
Hamilton-cycle slot/endpoint pairs. -/
theorem c_support_near_perm_slots (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool)
    (e : Fin (2*k) ≃ Fin k × Bool) :
    (c_supportNearList k d f hf tail b).Perm
      (List.ofFn (fun q => c_nearAtSlot k d f tail b (e q))) := by
  let σ : Equiv.Perm (Fin (2*k)) :=
    (e.trans (g_holeEquiv k d f hf b)).trans (supportEquiv f hf).symm
  let fn := fun q : Fin (2*k) => c_nearAtHole k d f hf tail b (supportAt f q)
  have hperm := (σ.ofFn_comp_perm fn).symm
  have heq : fn ∘ σ = fun q => c_nearAtSlot k d f tail b (e q) := by
    funext q
    unfold fn σ
    simp only [Function.comp_apply]
    change c_nearAtHole k d f hf tail b
      ((supportEquiv f hf) ((supportEquiv f hf).symm ((g_holeEquiv k d f hf b) (e q)))) = _
    rw [Equiv.apply_symm_apply]
    simp only [c_nearAtHole,Equiv.symm_apply_apply]
  rw [heq] at hperm
  exact hperm

/-- Actual support-indexed near edge aggregate can be regrouped into both
near pieces of each canonically selected Hamilton cycle. -/
theorem c_support_near_flatten_perm (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) :
    (c_supportNearList k d f hf tail b).flatten.Perm
      ((List.finRange k).flatMap (fun i =>
        c_nearAtSlot k d f tail b (i,false) ++ c_nearAtSlot k d f tail b (i,true))) := by
  let e := (sidePosEquiv k false).symm
  have h₁ := c_support_near_perm_slots k d f hf tail b e
  have h₂ := (slot_pair_enum_perm k e).map (c_nearAtSlot k d f tail b)
  have he : List.map (c_nearAtSlot k d f tail b) (List.ofFn e) =
      List.ofFn (fun q => c_nearAtSlot k d f tail b (e q)) := by
    rw [List.map_ofFn]
    rfl
  rw [he] at h₂
  have h₃ := (h₁.trans h₂).flatten
  apply h₃.trans
  have heq : ((List.finRange k ×ˢ [false,true]).map (c_nearAtSlot k d f tail b)).flatten =
      (List.finRange k).flatMap (fun i =>
        c_nearAtSlot k d f tail b (i,false) ++ c_nearAtSlot k d f tail b (i,true)) := by
    change ((List.finRange k).flatMap (fun i => [(i,false),(i,true)])).flatMap _ = _
    rw [List.flatMap_assoc]
    congr 1
    funext i
    simp
  rw [heq]
noncomputable def c_nearOnLabel (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool)
    (v : ZMod (4*k+1)) : List (Edge (ZMod (4*k+1))) := by
  classical
  exact if hv : v∈range f then c_nearAtHole k d f hf tail b ⟨v,hv⟩ else []

theorem c_nearOnLabel_flatMap (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) :
    (List.ofFn f).flatMap (c_nearOnLabel k d f hf tail b) =
      (c_supportNearList k d f hf tail b).flatten := by
  classical
  rw [List.flatMap_def,List.map_ofFn]
  unfold c_supportNearList
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext q
  have hq : f q ∈ range f := ⟨q,rfl⟩
  change c_nearOnLabel k d f hf tail b (f q) = c_nearAtHole k d f hf tail b (supportAt f q)
  simp [c_nearOnLabel,hq,supportAt]


#print axioms c_nearAtSlot_near
#print axioms c_cycleBlock_perm
#print axioms c_nearAtHole_near
#print axioms c_support_near_perm_slots
#print axioms c_support_near_flatten_perm
#print axioms c_nearOnLabel_flatMap
end EPGGeneral
