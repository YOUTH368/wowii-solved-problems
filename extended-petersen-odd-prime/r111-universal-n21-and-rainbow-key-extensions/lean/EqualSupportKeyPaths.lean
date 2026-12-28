/- SPDX-License-Identifier: MIT -/
import SemiprimeKeyedGraph
set_option warningAsError true
namespace EqualSupportKeyPaths
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral

abbrev V (k : ℕ) := ZMod (4*k+1)

def keyPair (k : ℕ) (f : Fin (2*k) → V k)
    (e : Bool → Fin k × Bool ≃ Fin (2*k)) (b : Bool) (i : Fin k) : Edge (V k) :=
  (f (e b (i,false)),f (e b (i,true)))

def keyList (k : ℕ) (f : Fin (2*k) → V k)
    (e : Bool → Fin k × Bool ≃ Fin (2*k)) (b : Bool) : List (Edge (V k)) :=
  List.ofFn (keyPair k f e b)

theorem keyList_degree (k : ℕ) (f : Fin (2*k) → V k) (hf : Function.Injective f)
    (e : Bool → Fin k × Bool ≃ Fin (2*k)) (b : Bool) (v : V k) :
    deg (keyList k f e b) v = if v∈range f then 1 else 0 := by
  classical
  apply pairEdges_degree f hf v (fun i => e b (i,false)) (fun i => e b (i,true))
    (fun p => ((e b).symm p).1)
  intro p i
  constructor
  · rintro (h|h)
    · have hh : (e b).symm p=(i,false) := by rw [←h,Equiv.symm_apply_apply]
      exact (congrArg Prod.fst hh).symm
    · have hh : (e b).symm p=(i,true) := by rw [←h,Equiv.symm_apply_apply]
      exact (congrArg Prod.fst hh).symm
  · intro h
    have hp : e b ((e b).symm p)=p := (e b).apply_symm_apply p
    cases he : ((e b).symm p).2
    · left
      have hq : (i,false)=(e b).symm p := Prod.ext h he.symm
      rw [hq,hp]
    · right
      have hq : (i,true)=(e b).symm p := Prod.ext h he.symm
      rw [hq,hp]

noncomputable def keyHoleEquiv (k : ℕ) (f : Fin (2*k) → V k)
    (hf : Function.Injective f) (e : Bool → Fin k × Bool ≃ Fin (2*k)) (b : Bool) :
    Fin k × Bool ≃ {v : V k // v∈range f} :=
  (e b).trans (supportEquiv f hf)

theorem keyHoleEquiv_endpoint (k : ℕ) (f : Fin (2*k) → V k)
    (hf : Function.Injective f) (e : Bool → Fin k × Bool ≃ Fin (2*k)) (b : Bool)
    (p : Fin k × Bool) : ((keyHoleEquiv k f hf e b) p).val =
      if p.2 then (keyPair k f e b p.1).2 else (keyPair k f e b p.1).1 := by
  rcases p with ⟨i,t⟩
  cases t <;> rfl

/-- The chosen directed key edge cuts an odd spanning Hamilton cycle
into a path from its second endpoint back to its first. -/
def cutHamiltonPath (k : ℕ) (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (f : Fin (2*k) → ZMod (4*k+1))
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) (i : Fin k) :
    List (ZMod (4*k+1)) :=
  (keyPair k f e b i).2 :: tail b i

/-- The complete directed representation of each chosen Hamilton cycle,
with its selected key edge first. -/
def cutHamiltonCycle (k : ℕ) (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (f : Fin (2*k) → ZMod (4*k+1))
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) (i : Fin k) :
    List (Edge (ZMod (4*k+1))) :=
  [keyPair k f e b i] ++ pathEdges (cutHamiltonPath k e f tail b i)

def cutHamiltonAll (k : ℕ) (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (f : Fin (2*k) → ZMod (4*k+1))
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) :
    List (Edge (ZMod (4*k+1))) :=
  (List.finRange k).flatMap (cutHamiltonCycle k e f tail b)

/-- Vertex order of the cut Hamilton paths. Every path is spanning with
no repeated labels, and the last vertex is the selected edge's first endpoint. -/
def CutHamiltonPaths (k : ℕ) (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (f : Fin (2*k) → ZMod (4*k+1))
    (tail : Bool → Fin k → List (ZMod (4*k+1))) : Prop :=
  ∀ b i, (cutHamiltonPath k e f tail b i).Nodup ∧
    (tail b i).length % 2 = 0 ∧
    (∀ v, (cutHamiltonPath k e f tail b i).count v=1) ∧
    ((keyPair k f e b i).2 :: tail b i).getLast
      (List.cons_ne_nil _ _) = (keyPair k f e b i).1

def c_nearAtSlot (k : ℕ) (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (f : Fin (2*k) → ZMod (4*k+1))
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) (p : Fin k × Bool) :
    List (Edge (ZMod (4*k+1))) :=
  if p.2 then pairedEdges (tail b p.1) else pairedEdges (cutHamiltonPath k e f tail b p.1)

theorem c_nearAtSlot_near (k : ℕ) (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (hpath : CutHamiltonPaths k e f tail)
    (b : Bool) (p : Fin k × Bool) :
    Near (c_nearAtSlot k e f tail b p) (((keyHoleEquiv k f hf e b) p).val) := by
  change Near _ ((keyHoleEquiv k f hf e b p).val)
  rw [keyHoleEquiv_endpoint]
  rcases p with ⟨i,t⟩
  obtain ⟨hn,he,hc,hl⟩ := hpath b i
  have hp := odd_path_near_split (keyPair k f e b i).2
    (tail b i) hn he hc
  cases t
  · simp only [Bool.false_eq_true,if_false,c_nearAtSlot]
    rw [hl] at hp
    exact hp.1
  · exact hp.2.1

/-- Slotwise partition by the selected edge and the two alternating pieces
requires no primality and no external Hamilton decomposition theorem. -/
theorem c_cycleBlock_perm (k : ℕ) (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (f : Fin (2*k) → ZMod (4*k+1))
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) (i : Fin k) :
    ([keyPair k f e b i] ++ c_nearAtSlot k e f tail b (i,false) ++
      c_nearAtSlot k e f tail b (i,true)).Perm (cutHamiltonCycle k e f tail b i) := by
  unfold cutHamiltonCycle c_nearAtSlot
  simp only [Bool.false_eq_true,if_false,if_true,List.append_assoc]
  exact (path_split (cutHamiltonPath k e f tail b i)).symm.append_left _

noncomputable def c_nearAtHole (k : ℕ) (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool)
    (v : { v : ZMod (4*k+1) // v∈range f }) : List (Edge (ZMod (4*k+1))) :=
  c_nearAtSlot k e f tail b ((keyHoleEquiv k f hf e b).symm v)

theorem c_nearAtHole_near (k : ℕ) (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool)
    (hpath : CutHamiltonPaths k e f tail)
    (v : { v : ZMod (4*k+1) // v∈range f }) :
    Near (c_nearAtHole k e f hf tail b v) v.val := by
  unfold c_nearAtHole
  have hn := c_nearAtSlot_near k e f hf tail hpath b ((keyHoleEquiv k f hf e b).symm v)
  simpa only [Equiv.apply_symm_apply] using hn
/-- This list enumerates near-perfect matchings by the same support labels in
both layers. -/
noncomputable def c_supportNearList (k : ℕ) (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) :
    List (List (Edge (ZMod (4*k+1)))) :=
  List.ofFn (fun q => c_nearAtHole k e f hf tail b (supportAt f q))

/-- The support-index enumeration is a permutation of any enumeration of all
Hamilton-cycle slot/endpoint pairs. -/
theorem c_support_near_perm_slots (k : ℕ) (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool)
    (pE : Fin (2*k) ≃ Fin k × Bool) :
    (c_supportNearList k e f hf tail b).Perm
      (List.ofFn (fun q => c_nearAtSlot k e f tail b (pE q))) := by
  let σ : Equiv.Perm (Fin (2*k)) :=
    (pE.trans (keyHoleEquiv k f hf e b)).trans (supportEquiv f hf).symm
  let fn := fun q : Fin (2*k) => c_nearAtHole k e f hf tail b (supportAt f q)
  have hperm := (σ.ofFn_comp_perm fn).symm
  have heq : fn ∘ σ = fun q => c_nearAtSlot k e f tail b (pE q) := by
    funext q
    unfold fn σ
    simp only [Function.comp_apply]
    change c_nearAtHole k e f hf tail b
      ((supportEquiv f hf) ((supportEquiv f hf).symm ((keyHoleEquiv k f hf e b) (pE q)))) = _
    rw [Equiv.apply_symm_apply]
    simp only [c_nearAtHole,Equiv.symm_apply_apply]
  rw [heq] at hperm
  exact hperm

/-- Actual support-indexed near edge aggregate can be regrouped into both
near pieces of each canonically selected Hamilton cycle. -/
theorem c_support_near_flatten_perm (k : ℕ) (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) :
    (c_supportNearList k e f hf tail b).flatten.Perm
      ((List.finRange k).flatMap (fun i =>
        c_nearAtSlot k e f tail b (i,false) ++ c_nearAtSlot k e f tail b (i,true))) := by
  let pE := (sidePosEquiv k false).symm
  have h₁ := c_support_near_perm_slots k e f hf tail b pE
  have h₂ := (slot_pair_enum_perm k pE).map (c_nearAtSlot k e f tail b)
  have he : List.map (c_nearAtSlot k e f tail b) (List.ofFn pE) =
      List.ofFn (fun q => c_nearAtSlot k e f tail b (pE q)) := by
    rw [List.map_ofFn]
    rfl
  rw [he] at h₂
  have h₃ := (h₁.trans h₂).flatten
  apply h₃.trans
  have heq : ((List.finRange k ×ˢ [false,true]).map (c_nearAtSlot k e f tail b)).flatten =
      (List.finRange k).flatMap (fun i =>
        c_nearAtSlot k e f tail b (i,false) ++ c_nearAtSlot k e f tail b (i,true)) := by
    change ((List.finRange k).flatMap (fun i => [(i,false),(i,true)])).flatMap _ = _
    rw [List.flatMap_assoc]
    congr 1
    funext i
    simp
  rw [heq]
noncomputable def c_nearOnLabel (k : ℕ) (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool)
    (v : ZMod (4*k+1)) : List (Edge (ZMod (4*k+1))) := by
  classical
  exact if hv : v∈range f then c_nearAtHole k e f hf tail b ⟨v,hv⟩ else []

theorem c_nearOnLabel_flatMap (k : ℕ) (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (tail : Bool → Fin k → List (ZMod (4*k+1))) (b : Bool) :
    (List.ofFn f).flatMap (c_nearOnLabel k e f hf tail b) =
      (c_supportNearList k e f hf tail b).flatten := by
  classical
  rw [List.flatMap_def,List.map_ofFn]
  unfold c_supportNearList
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext q
  have hq : f q ∈ range f := ⟨q,rfl⟩
  change c_nearOnLabel k e f hf tail b (f q) = c_nearAtHole k e f hf tail b (supportAt f q)
  simp [c_nearOnLabel,hq,supportAt]


#print axioms keyList_degree
#print axioms keyHoleEquiv_endpoint
#print axioms c_nearAtSlot_near
#print axioms c_cycleBlock_perm
#print axioms c_nearAtHole_near
#print axioms c_support_near_perm_slots
#print axioms c_support_near_flatten_perm
#print axioms c_nearOnLabel_flatMap
end EqualSupportKeyPaths
