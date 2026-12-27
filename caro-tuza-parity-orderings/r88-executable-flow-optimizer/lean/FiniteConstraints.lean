import SupportEnumeration
namespace DirectedEuler

variable {E V T : Type}

theorem balance_zero_outside [DecidableEq V] (src dst : E→V)
    (types : List E) (x : E→Nat) (v : V)
    (h : ∀ e∈types, src e≠v ∧ dst e≠v) :
    linearBalance src dst types x v=0 := by
  induction types with
  | nil => rfl
  | cons e es ih =>
    have he := h e List.mem_cons_self
    have hs := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    unfold linearBalance at hs ⊢
    rw [List.map_cons,List.sum_cons,hs]
    simp [delta,he.1,he.2]

theorem labelCount_zero_outside [DecidableEq T] (label : E→T)
    (types : List E) (x : E→Nat) (a : T) (h : ∀ e∈types, label e≠a) :
    linearLabelCount label types x a=0 := by
  induction types with
  | nil => rfl
  | cons e es ih =>
    have he := h e List.mem_cons_self
    have hs := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    unfold linearLabelCount at hs ⊢
    simp [he,hs]

theorem finite_balance_iff [DecidableEq V] (src dst : E→V) (types : List E) (x : E→Nat)
    (states : List V) (s t : V) (hs : s∈states) (ht : t∈states)
    (hE : ∀ e∈types, src e∈states ∧ dst e∈states) :
    (∀ v∈states, linearBalance src dst types x v=delta s v-delta t v) ↔
    ∀ v, linearBalance src dst types x v=delta s v-delta t v := by
  constructor
  · intro hb v
    by_cases hv : v∈states
    · exact hb v hv
    · have hE' : ∀ e∈types, src e≠v ∧ dst e≠v := by
        intro e he
        obtain ⟨hS,hT⟩ := hE e he
        exact ⟨fun h => hv (h ▸ hS),fun h => hv (h ▸ hT)⟩
      have hS : s≠v := fun h => hv (h ▸ hs)
      have hT : t≠v := fun h => hv (h ▸ ht)
      rw [balance_zero_outside src dst types x v hE']
      simp [delta,hS,hT]
  · exact fun h v _ => h v

theorem finite_labelCount_iff [DecidableEq T] (label : E→T)
    (types : List E) (x : E→Nat) (labels : List T)
    (multiplicity : T→Nat) (hE : ∀ e∈types, label e∈labels)
    (hm : ∀ a, a∉labels → multiplicity a=0) :
    (∀ a∈labels, linearLabelCount label types x a=multiplicity a) ↔
    ∀ a, linearLabelCount label types x a=multiplicity a := by
  constructor
  · intro h a
    by_cases ha : a∈labels
    · exact h a ha
    · have h' : ∀ e∈types, label e≠a := fun e he h => ha (h ▸ hE e he)
      rw [labelCount_zero_outside label types x a h',hm a ha]
  · exact fun h a _ => h a

/-- Only enumerated states and emitted labels appear in the linear equations. -/
def finiteFeasibleOnSupport [DecidableEq V] [DecidableEq T] (src dst : E→V)
    (label : E→T) (weight : E→Nat) (types P : List E)
    (states : List V) (labels : List T) (x : E→Nat)
    (s t : V) (multiplicity : T→Nat) (charge : Nat) : Prop :=
  P∈allSupports types ∧ SupportConnected src dst s P ∧ supportConstraints types P x ∧
    (∀ v∈states, linearBalance src dst types x v=delta s v-delta t v) ∧
    (∀ a∈labels, linearLabelCount label types x a=multiplicity a) ∧
    (types.map (fun e => x e * weight e)).sum=charge

theorem finiteFeasible_iff [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types P : List E)
    (states : List V) (labels : List T) (x : E→Nat)
    (s t : V) (multiplicity : T→Nat) (charge : Nat)
    (hs : s∈states) (ht : t∈states)
    (hE : ∀ e∈types, src e∈states ∧ dst e∈states)
    (hL : ∀ e∈types, label e∈labels) (hm : ∀ a, a∉labels → multiplicity a=0) :
    finiteFeasibleOnSupport src dst label weight types P states labels x s t multiplicity charge ↔
      feasibleOnSupport src dst label weight types P x s t multiplicity charge := by
  unfold finiteFeasibleOnSupport feasibleOnSupport
  rw [finite_balance_iff src dst types x states s t hs ht hE,
      finite_labelCount_iff label types x labels multiplicity hL hm]

theorem finiteSupportFlow_exists_iff [DecidableEq E] [BEq E] [LawfulBEq E]
    [DecidableEq V] [DecidableEq T] (src dst : E→V)
    (label : E→T) (weight : E→Nat) (types : List E) (hnt : types.Nodup)
    (states : List V) (labels : List T) (s t : V) (multiplicity : T→Nat) (charge : Nat)
    (hs : s∈states) (ht : t∈states)
    (hE : ∀ e∈types, src e∈states ∧ dst e∈states)
    (hL : ∀ e∈types, label e∈labels) (hm : ∀ a, a∉labels → multiplicity a=0) :
    (∃ P x, finiteFeasibleOnSupport src dst label weight types P states labels x s t multiplicity charge) ↔
    ∃ w : List E, (∀ e∈w, e∈types) ∧
      Walk src dst s t w ∧ (∀ a, labelCount label a w=multiplicity a) ∧ weighted weight w=charge := by
  rw [← supportFlow_exists_iff src dst label weight types hnt s t multiplicity charge]
  constructor
  · rintro ⟨P,x,h⟩
    exact ⟨P,x,(finiteFeasible_iff src dst label weight types P states labels x
      s t multiplicity charge hs ht hE hL hm).mp h⟩
  · rintro ⟨P,x,h⟩
    exact ⟨P,x,(finiteFeasible_iff src dst label weight types P states labels x
      s t multiplicity charge hs ht hE hL hm).mpr h⟩

#print axioms balance_zero_outside
#print axioms labelCount_zero_outside
#print axioms finite_balance_iff
#print axioms finite_labelCount_iff
#print axioms finiteFeasible_iff
#print axioms finiteSupportFlow_exists_iff
end DirectedEuler
