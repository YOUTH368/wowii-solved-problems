/- SPDX-License-Identifier: MIT -/
import CertifiedLocalTable

namespace DirectedEuler
variable {E V T : Type}

/-- A finite exhaustive assignment reference; intentionally not a
fixed-dimensional ILP implementation. -/
def countAssignments [DecidableEq E] (bound : E→Nat) : List E → List (E→Nat)
  | [] => [fun _ => 0]
  | e::es => (List.range (bound e+1)).flatMap
      (fun a => (countAssignments bound es).map (fun f z => if z=e then a else f z))

theorem countAssignments_complete [DecidableEq E] (bound : E→Nat)
    (types : List E) (hn : types.Nodup) (x : E→Nat)
    (hx : ∀ e∈types, x e≤bound e) :
    ∃ y∈countAssignments bound types, ∀ e∈types, y e=x e := by
  induction types with
  | nil => exact ⟨fun _=>0,List.mem_cons_self,by simp⟩
  | cons e es ih =>
    have hn' := List.nodup_cons.mp hn
    obtain ⟨f,hf,heq⟩ := ih hn'.2 (fun a ha=>hx a (List.mem_cons_of_mem _ ha))
    let y := fun z => if z=e then x e else f z
    refine ⟨y,?_,?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨x e,List.mem_range.mpr (Nat.lt_succ_of_le (hx e List.mem_cons_self)),?_⟩
      exact List.mem_map.mpr ⟨f,hf,rfl⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · simp [y]
      · have hne : a≠e := fun h=>hn'.1 (h ▸ ha)
        simp [y,hne,heq a ha]

theorem checkCounts_congr [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types : List E)
    (states : List V) (labels : List T) (x y : E→Nat)
    (s t : V) (multiplicity : T→Nat) (charge : Nat)
    (h : ∀ e∈types, x e=y e) :
    checkCounts src dst label weight types states labels x s t multiplicity charge =
      checkCounts src dst label weight types states labels y s t multiplicity charge := by
  have hp : positiveSupport types x=positiveSupport types y := by
    unfold positiveSupport
    apply List.filter_congr
    intro e he
    rw [h e he]
  have hb (v : V) : linearBalance src dst types x v=linearBalance src dst types y v := by
    unfold linearBalance
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    rw [h e he]
  have hl (a : T) : linearLabelCount label types x a=linearLabelCount label types y a := by
    unfold linearLabelCount
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    rw [h e he]
  have hw : (types.map (fun e=>x e*weight e)).sum=(types.map (fun e=>y e*weight e)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    rw [h e he]
  simp only [checkCounts,hp,hw,hb,hl]

/-- Explicit certificate bound: each count is at most the total target
multiplicity of its emitted label. -/
theorem checkedCounts_bounded [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types : List E)
    (states : List V) (labels : List T) (x : E→Nat)
    (s t : V) (multiplicity : T→Nat) (charge : Nat)
    (hs : s∈states) (he : ∀ e∈types, src e∈states ∧ dst e∈states)
    (hl : ∀ e∈types, label e∈labels)
    (h : checkCounts src dst label weight types states labels x s t multiplicity charge=true) :
    ∀ e∈types, x e≤multiplicity (label e) := by
  have hP := (checkCounts_iff src dst label weight types states labels x s t multiplicity charge hs he).mp h
  intro e he'
  rw [← hP.2.2.2.2.1 _ (hl e he')]
  exact count_bound_by_label label types x e he'

def firstAccepted {α : Type} (p : α→Bool) : List α→Option α
  | [] => none
  | a::as => if p a then some a else firstAccepted p as

theorem firstAccepted_sound {α : Type} (p : α→Bool) (xs : List α) (a : α)
    (h : firstAccepted p xs=some a) : a∈xs ∧ p a=true := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    unfold firstAccepted at h
    by_cases hb : p b=true
    · rw [if_pos hb] at h
      have he := Option.some.inj h
      subst b
      exact ⟨List.mem_cons_self,hb⟩
    · rw [if_neg hb] at h
      obtain ⟨hm,hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm,hp⟩

theorem firstAccepted_complete {α : Type} (p : α→Bool) (xs : List α)
    (h : ∃ a∈xs, p a=true) : ∃ a, firstAccepted p xs=some a := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    by_cases hb : p b=true
    · exact ⟨b,by simp [firstAccepted,hb]⟩
    · obtain ⟨a,ha,hp⟩ := h
      rcases List.mem_cons.mp ha with rfl|ha
      · contradiction
      · obtain ⟨z,hz⟩ := ih ⟨a,ha,hp⟩
        exact ⟨z,by simp [firstAccepted,hb,hz]⟩

/-- A complete bounded reference oracle using the certified checker.
The cost of enumeration can grow as the product of the count bounds;
this is not the polynomial-time fixed-dimensional ILP solver. -/
def referenceCountOracle [DecidableEq E] [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types : List E)
    (states : List V) (labels : List T)
    (s t : V) (multiplicity : T→Nat) (charge : Nat) : Option (E→Nat) :=
  firstAccepted (fun x => checkCounts src dst label weight types states labels x s t multiplicity charge)
    (countAssignments (fun e=>multiplicity (label e)) types)

theorem referenceCountOracle_sound [DecidableEq E] [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types : List E)
    (states : List V) (labels : List T) (s t : V) (multiplicity : T→Nat) (charge : Nat)
    (x : E→Nat)
    (h : referenceCountOracle src dst label weight types states labels s t multiplicity charge=some x) :
    checkCounts src dst label weight types states labels x s t multiplicity charge=true :=
  (firstAccepted_sound _ _ _ h).2

theorem referenceCountOracle_complete [DecidableEq E] [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types : List E)
    (states : List V) (labels : List T)
    (s t : V) (multiplicity : T→Nat) (charge : Nat)
    (hnt : types.Nodup) (hs : s∈states)
    (he : ∀ e∈types, src e∈states ∧ dst e∈states)
    (hl : ∀ e∈types, label e∈labels)
    (h : ∃ x,checkCounts src dst label weight types states labels x s t multiplicity charge=true) :
    ∃ y, referenceCountOracle src dst label weight types states labels s t multiplicity charge=some y ∧
      checkCounts src dst label weight types states labels y s t multiplicity charge=true := by
  obtain ⟨x,hx⟩ := h
  have hb := checkedCounts_bounded src dst label weight types states labels x s t multiplicity charge hs he hl hx
  obtain ⟨y,hy,heq⟩ := countAssignments_complete (fun e=>multiplicity (label e)) types hnt x hb
  have hc := checkCounts_congr src dst label weight types states labels y x s t multiplicity charge heq
  have hy' := hc.trans hx
  have hm := firstAccepted_complete (fun x => checkCounts src dst label weight types states labels x s t multiplicity charge)
    (countAssignments (fun e=>multiplicity (label e)) types) ⟨y,hy,hy'⟩
  obtain ⟨z,hz⟩ := hm
  exact ⟨z,hz,(firstAccepted_sound _ _ _ hz).2⟩

#print axioms countAssignments_complete
#print axioms checkCounts_congr
#print axioms checkedCounts_bounded
#print axioms firstAccepted_sound
#print axioms firstAccepted_complete
#print axioms referenceCountOracle_sound
#print axioms referenceCountOracle_complete
end DirectedEuler
