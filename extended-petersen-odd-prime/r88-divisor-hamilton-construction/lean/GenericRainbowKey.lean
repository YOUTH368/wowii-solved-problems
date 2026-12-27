/- SPDX-License-Identifier: MIT -/
import OddEPGFinal
set_option warningAsError true
namespace EPGGeneral
open Set EPGHole EPGOrbit EPGGraph OddEPG

def g_orientedKey (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) : List (Edge (ZMod (4*k+1))) :=
  List.ofFn (fun i => orientPair (d b i) (pairForSide f b i))

def g_keyStart (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) (i : Fin k) : ZMod (4*k+1) :=
  (orientPair (d b i) (pairForSide f b i)).1

/-- The reoriented key list has exactly the same incidences as the actual
alternating matching, independent of the choice of orientation. -/
theorem g_orientedKey_degree (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool)
    (v : ZMod (4*k+1)) : deg (g_orientedKey k d f b) v =
      if v∈range f then 1 else 0 := by
  classical
  have h : deg (g_orientedKey k d f b) v=deg (List.ofFn (pairForSide f b)) v := by
    unfold deg g_orientedKey
    simp only [List.ofFn_eq_map,List.countP_map]
    apply List.countP_congr
    intro i _
    simp only [Function.comp_apply,decide_eq_true_eq]
    exact orientPair_incidence _ _ _
  rw [h,pairForSide_list]
  cases b
  · exact leftEdges_degree f hf v
  · exact rightEdges_degree f hf v

theorem g_orientedKey_cycle_rep (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool)
    (h : ∀ i : Fin k, s((pairForSide f b i).1,(pairForSide f b i).2) ∈
      edgeOrbit (d b i)) :
    g_orientedKey k d f b =
      List.ofFn (fun i => (g_keyStart k d f b i,
        g_keyStart k d f b i+d b i)) := by
  unfold g_orientedKey g_keyStart
  apply congrArg List.ofFn
  funext i
  exact Prod.ext rfl (orientPair_difference _ _ (h i))

def g_flipForSlot (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) (i : Fin k) : Bool :=
  decide ((pairForSide f b i).2-(pairForSide f b i).1 ≠ d b i)

def g_orientedSidePos (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) : Fin k × Bool → Fin (2*k) :=
  sidePos b ∘ swapBit (g_flipForSlot k d f b)

theorem g_orientedSidePos_bijective (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) :
    Function.Bijective (g_orientedSidePos k d f b) :=
  (show Function.Bijective (sidePos b) from ⟨sidePos_injective b,sidePos_surjective b⟩).comp
    (swapBit_bijective _)

def g_keyHoleMap (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) (p : Fin k × Bool) :
    { v : ZMod (4*k+1) // v∈range f } :=
  ⟨f (g_orientedSidePos k d f b p),⟨g_orientedSidePos k d f b p,rfl⟩⟩

theorem g_keyHoleMap_bijective (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool) :
    Function.Bijective (g_keyHoleMap k d f b) := by
  have h := g_orientedSidePos_bijective k d f b
  constructor
  · intro p q he
    apply h.injective
    apply hf
    exact congrArg Subtype.val he
  · rintro ⟨v,hv⟩
    obtain ⟨p,hp⟩ := hv
    obtain ⟨q,hq⟩ := h.surjective p
    exact ⟨q,Subtype.ext (by change f (g_orientedSidePos k d f b q)=v; rw [hq,hp])⟩

noncomputable def g_holeEquiv (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool) :
    Fin k × Bool ≃ { v : ZMod (4*k+1) // v∈range f } :=
  Equiv.ofBijective (g_keyHoleMap k d f b) (g_keyHoleMap_bijective k d f hf b)
theorem g_keyHoleMap_endpoint_raw (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) (p : Fin k × Bool) :
    (g_keyHoleMap k d f b p).val =
      if p.2 then (orientPair (d b p.1) (pairForSide f b p.1)).2
      else (orientPair (d b p.1) (pairForSide f b p.1)).1 := by
  rcases p with ⟨i,t⟩
  by_cases h : (pairForSide f b i).2-(pairForSide f b i).1=d b i
  · have hf : g_flipForSlot k d f b i=false := by simp [g_flipForSlot,h]
    unfold g_keyHoleMap g_orientedSidePos swapBit orientPair
    simp only [Function.comp_apply,hf,Bool.false_eq_true,if_false,if_pos h]
    cases b <;> cases t <;> rfl
  · have hf : g_flipForSlot k d f b i=true := by simp [g_flipForSlot,h]
    unfold g_keyHoleMap g_orientedSidePos swapBit orientPair
    simp only [Function.comp_apply,hf,if_true,if_neg h]
    cases b <;> cases t <;> rfl

theorem g_holeEquiv_endpoint (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool)
    (h : ∀ i : Fin k, s((pairForSide f b i).1,(pairForSide f b i).2)∈
      edgeOrbit (d b i))
    (p : Fin k × Bool) :
    ((g_holeEquiv k d f hf b) p).val =
      if p.2 then g_keyStart k d f b p.1+d b p.1
      else g_keyStart k d f b p.1 := by
  change (g_keyHoleMap k d f b p).val = _
  rw [g_keyHoleMap_endpoint_raw]
  unfold g_keyStart
  rw [orientPair_difference _ _ (h p.1)]


section Prime
variable (k : ℕ) [Fact (4*k+1).Prime]

def g_nearAtSlot (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) (p : Fin k × Bool) :
    List (Edge (ZMod (4*k+1))) :=
  let u := g_keyStart k d f b p.1
  let d := d b p.1
  if p.2 then pairedEdges (primePath u d).tail else pairedEdges (primePath u d)

theorem g_nearAtSlot_near (d : Bool → Fin k → ZMod (4*k+1))
    (hd : ∀ b i, d b i ≠ 0)
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool)
    (h : ∀ i : Fin k, s((pairForSide f b i).1,(pairForSide f b i).2)∈
      edgeOrbit (d b i))
    (p : Fin k × Bool) :
    Near (g_nearAtSlot k d f b p) (((g_holeEquiv k d f hf b) p).val) := by
  rw [g_holeEquiv_endpoint k d f hf b h]
  unfold g_nearAtSlot
  have hp := prime_cycle_near_split (g_keyStart k d f b p.1)
    (d b p.1) (hd b p.1) (by omega : (4*k)%2=0)
  rcases p with ⟨i,t⟩
  cases t
  · exact hp.1
  · exact hp.2.1

noncomputable def g_nearAtHole (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool)
    (v : { v : ZMod (4*k+1) // v∈range f }) : List (Edge (ZMod (4*k+1))) :=
  g_nearAtSlot k d f b ((g_holeEquiv k d f hf b).symm v)

theorem g_nearAtHole_near (d : Bool → Fin k → ZMod (4*k+1))
    (hd : ∀ b i, d b i ≠ 0)
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool)
    (h : ∀ i : Fin k, s((pairForSide f b i).1,(pairForSide f b i).2)∈
      edgeOrbit (d b i))
    (v : { v : ZMod (4*k+1) // v∈range f }) :
    Near (g_nearAtHole k d f hf b v) v.val := by
  unfold g_nearAtHole
  have hn := g_nearAtSlot_near k d hd f hf b h ((g_holeEquiv k d f hf b).symm v)
  simpa only [Equiv.apply_symm_apply] using hn
/-- This list enumerates near-perfect matchings by the same support labels in
both layers. -/
noncomputable def g_supportNearList (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool) :
    List (List (Edge (ZMod (4*k+1)))) :=
  List.ofFn (fun q => g_nearAtHole k d f hf b (supportAt f q))

/-- The support-index enumeration is a permutation of any enumeration of all
prime-cycle slot/endpoint pairs. -/
theorem g_support_near_perm_slots (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool)
    (e : Fin (2*k) ≃ Fin k × Bool) :
    (g_supportNearList k d f hf b).Perm
      (List.ofFn (fun q => g_nearAtSlot k d f b (e q))) := by
  let σ : Equiv.Perm (Fin (2*k)) :=
    (e.trans (g_holeEquiv k d f hf b)).trans (supportEquiv f hf).symm
  let fn := fun q : Fin (2*k) => g_nearAtHole k d f hf b (supportAt f q)
  have hperm := (σ.ofFn_comp_perm fn).symm
  have heq : fn ∘ σ = fun q => g_nearAtSlot k d f b (e q) := by
    funext q
    unfold fn σ
    simp only [Function.comp_apply]
    change g_nearAtHole k d f hf b
      ((supportEquiv f hf) ((supportEquiv f hf).symm ((g_holeEquiv k d f hf b) (e q)))) = _
    rw [Equiv.apply_symm_apply]
    simp only [g_nearAtHole,Equiv.symm_apply_apply]
  rw [heq] at hperm
  exact hperm

/-- Actual support-indexed near edge aggregate can be regrouped into both
near pieces of each canonically selected prime cycle. -/
theorem g_support_near_flatten_perm (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool) :
    (g_supportNearList k d f hf b).flatten.Perm
      ((List.finRange k).flatMap (fun i =>
        g_nearAtSlot k d f b (i,false) ++ g_nearAtSlot k d f b (i,true))) := by
  let e := (sidePosEquiv k false).symm
  have h₁ := g_support_near_perm_slots k d f hf b e
  have h₂ := (slot_pair_enum_perm k e).map (g_nearAtSlot k d f b)
  have he : List.map (g_nearAtSlot k d f b) (List.ofFn e) =
      List.ofFn (fun q => g_nearAtSlot k d f b (e q)) := by
    rw [List.map_ofFn]
    rfl
  rw [he] at h₂
  have h₃ := (h₁.trans h₂).flatten
  apply h₃.trans
  have heq : ((List.finRange k ×ˢ [false,true]).map (g_nearAtSlot k d f b)).flatten =
      (List.finRange k).flatMap (fun i =>
        g_nearAtSlot k d f b (i,false) ++ g_nearAtSlot k d f b (i,true)) := by
    change ((List.finRange k).flatMap (fun i => [(i,false),(i,true)])).flatMap _ = _
    rw [List.flatMap_assoc]
    congr 1
    funext i
    simp
  rw [heq]
noncomputable def g_nearOnLabel (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool)
    (v : ZMod (4*k+1)) : List (Edge (ZMod (4*k+1))) := by
  classical
  exact if hv : v∈range f then g_nearAtHole k d f hf b ⟨v,hv⟩ else []

theorem g_nearOnLabel_flatMap (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool) :
    (List.ofFn f).flatMap (g_nearOnLabel k d f hf b) =
      (g_supportNearList k d f hf b).flatten := by
  classical
  rw [List.flatMap_def,List.map_ofFn]
  unfold g_supportNearList
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext q
  have hq : f q ∈ range f := ⟨q,rfl⟩
  change g_nearOnLabel k d f hf b (f q) = g_nearAtHole k d f hf b (supportAt f q)
  simp [g_nearOnLabel,hq,supportAt]


end Prime

variable (k : ℕ) [Fact (4*k+1).Prime]

/-- A designated arbitrary rainbow length partition, not necessarily
pairing consecutive odd/even labels, gives the same actual graph
factorization as the previously verified odd-parameter construction. -/
theorem arbitrary_rainbow_key_factors (d : Bool → Fin k → ZMod (4*k+1))
    (hi : Function.Injective (fun p : Bool × Fin k => d p.1 p.2))
    (hmem : ∀ b i, d b i ∈ positiveLengths (4*k+1))
    (honto : ∀ x ∈ positiveLengths (4*k+1), ∃ b i, d b i=x)
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (h : ∀ b i, s((pairForSide f b i).1,(pairForSide f b i).2) ∈ edgeOrbit (d b i)) :
    HasFactors (extendedPetersen (slotLengthSet (d false))) (2*k+1) := by
  classical
  let H := List.ofFn f
  let u := g_keyStart k d f
  let K := g_orientedKey k d f
  let N := g_nearOnLabel k d f hf
  have : NeZero (4*k+1) := ⟨by omega⟩
  have hzero : ∀ b i, d b i ≠ 0 := by
    intro b i hz
    have h' := hmem b i
    rw [hz] at h'
    exact positiveLengths_noOpposite _ h' (by simpa using h')
  apply prime_slots_factors (m:=4*k) u d K N H
    (List.nodup_ofFn.mpr hf) (by simp [H])
  · intro b i j he
    exact congrArg Prod.snd (hi (a₁:=(b,i)) (a₂:=(b,j)) he)
  · intro l hl
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    exact hmem false i
  · change slotLengthSet (d true) = positiveLengths (4*k+1) \ slotLengthSet (d false)
    ext x
    simp only [slotLengthSet,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩
      refine ⟨hmem true j,?_⟩
      rintro ⟨i,he⟩
      exact Bool.false_ne_true (congrArg Prod.fst (hi (a₁:=(false,i)) (a₂:=(true,j)) he))
    · rintro ⟨hx,hn⟩
      obtain ⟨b,i,he⟩ := honto x hx
      cases b
      · exact False.elim (hn ⟨i,he⟩)
      · exact ⟨i,he⟩
  · intro b v
    change deg (g_orientedKey k d f b) v = if v ∈ List.ofFn f then 1 else 0
    simpa only [List.mem_ofFn,Set.mem_range] using g_orientedKey_degree k d f hf b v
  · intro b v hv
    have hv' : v∈range f := List.mem_ofFn.mp hv
    change Near (g_nearOnLabel k d f hf b v) v
    simpa [g_nearOnLabel,hv'] using g_nearAtHole_near k d hzero f hf b (h b) ⟨v,hv'⟩
  · intro b
    have hNear := g_support_near_flatten_perm k d f hf b
    rw [←g_nearOnLabel_flatMap k d f hf b] at hNear
    have hPerm : (H.flatMap (N b)).Perm
        ((List.finRange k).flatMap (fun i=>cycleFirst (u b i) (d b i) ++ cycleSecond (u b i) (d b i))) := by
      simpa [H,N,g_nearAtSlot,u,cycleFirst,cycleSecond] using hNear
    have hCycle := (primeKeyNear_cover (List.finRange k) (u b) (d b)
      (H.flatMap (N b)) hPerm
      (fun i _ => hzero b i) (by omega : (4*k)%2=0)).1
    change (K b ++ H.flatMap (N b)).Perm (slotCycles (u b) (d b))
    rw [show K b = List.ofFn (fun i => (u b i,u b i+d b i)) from
      g_orientedKey_cycle_rep k d f b (h b),List.ofFn_eq_map]
    exact hCycle

#print axioms g_orientedKey_degree
#print axioms g_orientedKey_cycle_rep
#print axioms g_orientedSidePos_bijective
#print axioms g_keyHoleMap_bijective
#print axioms g_holeEquiv_endpoint
#print axioms g_nearAtSlot_near
#print axioms g_nearAtHole_near
#print axioms g_support_near_perm_slots
#print axioms g_support_near_flatten_perm
#print axioms g_nearOnLabel_flatMap
#print axioms arbitrary_rainbow_key_factors
end EPGGeneral
