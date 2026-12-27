import DirectedEuler
namespace DirectedEuler

variable {E V : Type} [DecidableEq V]

/-- Remove the first actual occurrence leaving vertex s; all other
    occurrences remain, including copies of the same type. -/
def pickOutgoing (src : E→V) (s : V) : List E → Option (E × List E)
  | [] => none
  | e::es =>
    if src e=s then some (e,es)
    else (pickOutgoing src s es).map (fun p => (p.1,e::p.2))

theorem pickOutgoing_sound (src : E→V) (s : V) (es : List E) (e : E) (rest : List E)
    (h : pickOutgoing src s es=some (e,rest)) :
    es.Perm (e::rest) ∧ src e=s := by
  induction es generalizing e rest with
  | nil => simp [pickOutgoing] at h
  | cons a as ih =>
    by_cases he : src a=s
    · have h' : a=e ∧ as=rest := by simpa [pickOutgoing,he] using h
      obtain ⟨heq,hr⟩ := h'
      subst e; subst rest
      exact ⟨List.Perm.refl _,he⟩
    · rw [pickOutgoing,if_neg he] at h
      obtain ⟨p,hp,hout⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨b,bs⟩ := p
      have heq : b=e ∧ a::bs=rest := by simpa using hout
      obtain ⟨heq,hr⟩ := heq
      subst b; subst rest
      obtain ⟨hp',hs⟩ := ih e bs hp
      exact ⟨(hp'.cons a).trans (List.Perm.swap e a bs),hs⟩

theorem pickOutgoing_none (src : E→V) (s : V) (es : List E) :
    pickOutgoing src s es=none ↔ ∀ e∈es, src e≠s := by
  induction es with
  | nil => simp [pickOutgoing]
  | cons a as ih =>
    by_cases he : src a=s
    · simp [pickOutgoing,he]
    · cases h : pickOutgoing src s as with
      | none =>
        have hs := ih.mp h
        simp [pickOutgoing,he,h]
        exact hs
      | some p =>
        constructor
        · simp [pickOutgoing,he,h]
        · intro hh
          have hs : ∀ e∈as, src e≠s := fun e hm => hh e (List.mem_cons_of_mem _ hm)
          rw [ih.mpr hs] at h
          contradiction

structure GreedyResult (E V : Type) where
  terminal : V
  used : List E
  rest : List E

/-- Greedy extraction with explicit fuel. No graph or balance premise is
needed to run the program. With fuel equal to edge count it is maximal. -/
def greedyTrail (src dst : E→V) : Nat → V → List E → GreedyResult E V
  | 0,s,es => ⟨s,[],es⟩
  | n+1,s,es =>
    match pickOutgoing src s es with
    | none => ⟨s,[],es⟩
    | some (e,rs) =>
      let r := greedyTrail src dst n (dst e) rs
      ⟨r.terminal,e::r.used,r.rest⟩

theorem greedyTrail_sound (src dst : E→V) (n : Nat) (s : V) (es : List E) :
    let r := greedyTrail src dst n s es
    es.Perm (r.used++r.rest) ∧ Walk src dst s r.terminal r.used := by
  induction n generalizing s es with
  | zero =>
    exact ⟨List.Perm.refl _,Walk.nil _⟩
  | succ n ih =>
    unfold greedyTrail
    cases h : pickOutgoing src s es with
    | none => exact ⟨List.Perm.refl _,Walk.nil _⟩
    | some p =>
      rcases p with ⟨e,rs⟩
      obtain ⟨hp,hs⟩ := pickOutgoing_sound src s es e rs h
      obtain ⟨hp',hw⟩ := ih (dst e) rs
      simp only [List.cons_append]
      exact ⟨hp.trans (hp'.cons e),hs ▸ Walk.cons e hw⟩

theorem greedyTrail_maximal (src dst : E→V) (n : Nat) (s : V) (es : List E)
    (hn : es.length≤n) :
    let r := greedyTrail src dst n s es
    ∀ e∈r.rest, src e≠r.terminal := by
  induction n generalizing s es with
  | zero =>
    have hz : es=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst es
    simp [greedyTrail]
  | succ n ih =>
    unfold greedyTrail
    cases h : pickOutgoing src s es with
    | none => exact (pickOutgoing_none src s es).mp h
    | some p =>
      rcases p with ⟨e,rs⟩
      obtain ⟨hp,_⟩ := pickOutgoing_sound src s es e rs h
      have hl := hp.length_eq
      simp only [List.length_cons] at hl
      exact ih (dst e) rs (by omega)

theorem greedyTrail_balanced (src dst : E→V) (es : List E) (s t : V)
    (hb : ∀ v, balance src dst es v=delta s v-delta t v) :
    let r := greedyTrail src dst es.length s es
    r.terminal=t ∧ (∀ v, balance src dst r.rest v=0) ∧
      (∀ e∈r.rest, src e≠t) := by
  let r := greedyTrail src dst es.length s es
  obtain ⟨hp,hw⟩ := greedyTrail_sound src dst es.length s es
  have hout := greedyTrail_maximal src dst es.length s es (Nat.le_refl _)
  change es.Perm (r.used++r.rest) at hp
  change Walk src dst s r.terminal r.used at hw
  change ∀ e∈r.rest, src e≠r.terminal at hout
  have hRest : ∀ v, balance src dst r.rest v=delta r.terminal v-delta t v := by
    intro v
    have h := balance_perm src dst hp v
    rw [balance_append,hw.balance v,hb] at h
    omega
  have he : r.terminal=t := by
    by_cases he : r.terminal=t
    · exact he
    · have h := hRest r.terminal
      have hz := (outCount_zero src r.rest r.terminal).mpr hout
      have hn' : t≠r.terminal := Ne.symm he
      simp [delta,hn'] at h
      unfold balance at h
      omega
  refine ⟨he,?_,?_⟩
  · intro v
    change balance src dst r.rest v=0
    rw [hRest,he]
    omega
  · rw [← he]
    exact hout

theorem greedyTrail_nonempty (src dst : E→V) (es : List E) (s t : V)
    (hb : ∀ v, balance src dst es v=delta s v-delta t v)
    (he : ∃ e∈es, src e=s) (hst : s=t) :
    (greedyTrail src dst es.length s es).used≠[] := by
  subst t
  obtain ⟨hp,hw⟩ := greedyTrail_sound src dst es.length s es
  obtain ⟨_,_,hno⟩ := greedyTrail_balanced src dst es s s hb
  exact unused_nonempty src es _ _ s hp hno he

#print axioms pickOutgoing_sound
#print axioms pickOutgoing_none
#print axioms greedyTrail_sound
#print axioms greedyTrail_maximal
#print axioms greedyTrail_balanced
#print axioms greedyTrail_nonempty
end DirectedEuler
