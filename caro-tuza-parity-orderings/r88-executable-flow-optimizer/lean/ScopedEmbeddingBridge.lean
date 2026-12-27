import GlobalProfileBridge

namespace GlobalTypedBridge
open ComponentOrderCost ParityAutomaton SixSignatureDP

theorem scoped_outside_mask {α : Type} (emb : α → Vertex) (lab : α→Nat)
    (cover : Nat → Bool) (j : Nat) (v : α)
    (hl : localView j (emb v)=true) (hc : cover (lab v)=isCover (emb v)) :
    (!(cover (lab v)))=inComponent j (emb v) := by
  rw [hc]
  cases he : emb v with
  | cover u => rfl
  | outside c u => simp [he,localView,inComponent,isCover] at hl ⊢; exact hl

theorem scoped_mask_count {α : Type} (emb : α→Vertex) (lab : α→Nat)
    (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (cover : Nat→Bool) (j : Nat) (v : α) (xs : List α)
    (hl : ∀ u∈xs, localView j (emb u)=true)
    (hc : ∀ u∈xs, cover (lab u)=isCover (emb u)) :
    xs.countP (physicalOutsideAdj lab (fun a b => adj B A C (emb a) (emb b)) cover v) =
      maskCount (adj B A C (emb v)) (inComponent j) (xs.map emb) := by
  unfold maskCount
  rw [List.countP_map]
  apply List.countP_congr
  intro u hu
  unfold physicalOutsideAdj
  rw [scoped_outside_mask emb lab cover j u (hl u hu) (hc u hu)]
  simp [Bool.and_comm]

theorem scoped_profileFlags {α : Type} (emb : α→Vertex) (lab : α→Nat)
    (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (cover : Nat→Bool) (j : Nat) (pre xs : List α)
    (hl : ∀ u∈pre++xs, localView j (emb u)=true)
    (hc : ∀ u∈pre++xs, cover (lab u)=isCover (emb u)) :
    profileFlags (physicalCoverProfile lab (fun a b=>adj B A C (emb a) (emb b)) cover pre xs) =
      profileFlags (componentCoverProfile B A C (fun _=>0) j (pre.map emb) (xs.map emb)) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons v vs ih =>
    have hvl := hl v (List.mem_append_right _ List.mem_cons_self)
    have hvc := hc v (List.mem_append_right _ List.mem_cons_self)
    have hl' : ∀ u∈(pre++[v])++vs, localView j (emb u)=true := by
      intro u hu
      apply hl u
      simpa [List.append_assoc] using hu
    have hc' : ∀ u∈(pre++[v])++vs, cover (lab u)=isCover (emb u) := by
      intro u hu
      apply hc u
      simpa [List.append_assoc] using hu
    have htail := ih (pre++[v]) hl' hc'
    rw [List.map_append,List.map_cons,List.map_nil] at htail
    cases he : emb v with
    | outside c u =>
      simp only [he,isCover] at hvc
      simp only [physicalCoverProfile,hvc,Bool.false_eq_true,if_false,List.map_cons,he,
        componentCoverProfile]
      simpa only [he] using htail
    | cover u =>
      simp only [he,isCover] at hvc
      simp only [physicalCoverProfile,hvc,if_true,List.map_cons,he,componentCoverProfile]
      unfold profileFlags
      simp only [List.map_cons,Function.comp_apply]
      rw [scoped_mask_count emb lab B A C cover j v pre
          (fun u hu=>hl u (List.mem_append_left _ hu))
          (fun u hu=>hc u (List.mem_append_left _ hu)),
          scoped_mask_count emb lab B A C cover j v vs
          (fun u hu=>hl u (List.mem_append_right _ (List.mem_cons_of_mem _ hu)))
          (fun u hu=>hc u (List.mem_append_right _ (List.mem_cons_of_mem _ hu))),he]
      congr 1
      simpa only [profileFlags,he] using htail

theorem scoped_objective {α : Type} (emb : α→Vertex) (lab : α→Nat)
    (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (cover : Nat→Bool) (typeB : Bool) (j : Nat) (pre xs : List α)
    (hl : ∀ u∈pre++xs, localView j (emb u)=true)
    (hc : ∀ u∈pre++xs, cover (lab u)=isCover (emb u)) :
    physicalObjective (fun a=>!(cover a)) typeB (fun a b=>adj B A C (emb a) (emb b)) lab pre xs =
      selectedCost B A C typeB j (pre.map emb) (xs.map emb) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons v vs ih =>
    have hvl := hl v (List.mem_append_right _ List.mem_cons_self)
    have hvc := hc v (List.mem_append_right _ List.mem_cons_self)
    have hl' : ∀ u∈(pre++[v])++vs, localView j (emb u)=true := by
      intro u hu
      apply hl u
      simpa [List.append_assoc] using hu
    have hc' : ∀ u∈(pre++[v])++vs, cover (lab u)=isCover (emb u) := by
      intro u hu
      apply hc u
      simpa [List.append_assoc] using hu
    rw [physicalObjective,ih _ hl' hc',List.map_cons,selectedCost,
       List.map_append,List.map_cons,List.map_nil]
    congr 1
    unfold physicalCharge cost
    dsimp only
    simp only [scoped_outside_mask emb lab cover j v hvl hvc,List.countP_map,Function.comp_def]
    cases h : inComponent j (emb v)
    · simp
    · simpa using numeric_defect_eq typeB
        (pre.countP (fun u=>adj B A C (emb v) (emb u)))
        (vs.countP (fun u=>adj B A C (emb v) (emb u)))

/-- Scope assumptions only on the actual local order, so no extension of
the label coding to nonexistent physical cover vertices is required. -/
theorem scoped_embedded_entry {α : Type} (emb : α→Vertex) (lab : α→Nat)
    (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (cover : Nat→Bool) (typeB : Bool) (j : Nat) (loc : List α) (cv : List Vertex)
    (hl : ∀ u∈loc, localView j (emb u)=true)
    (hc : ∀ u∈loc, cover (lab u)=isCover (emb u))
    (hn : (loc.map emb).Nodup) (hcv : (loc.map emb).filter isCover=cv) :
    let phys := fun a b=>adj B A C (emb a) (emb b)
    let e := ComponentOrderCost.makeLocalEntry B A C typeB cv j (loc.map emb)
    e.signature=profileFlags (physicalCoverProfile lab phys cover [] loc) ∧
    e.cost=physicalObjective (fun a=>!(cover a)) typeB phys lab [] loc := by
  have H := scoped_profileFlags emb lab B A C cover j [] loc
    (by simpa using hl) (by simpa using hc)
  have D := scoped_objective emb lab B A C cover typeB j [] loc
    (by simpa using hl) (by simpa using hc)
  simp only [List.map_nil] at H D
  dsimp [ComponentOrderCost.makeLocalEntry]
  constructor
  · rw [H, componentProfile_vector B A C (fun _=>0) j _ hn cv hcv]
  · exact D.symm

#print axioms scoped_outside_mask
#print axioms scoped_mask_count
#print axioms scoped_profileFlags
#print axioms scoped_objective
#print axioms scoped_embedded_entry
end GlobalTypedBridge
