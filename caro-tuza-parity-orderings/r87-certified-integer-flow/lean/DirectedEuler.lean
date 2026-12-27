import Lean
namespace DirectedEuler

variable {E V : Type}

inductive Walk (src dst : E → V) : V → V → List E → Prop where
  | nil (v : V) : Walk src dst v v []
  | cons (e : E) {t : V} {es : List E} :
      Walk src dst (dst e) t es → Walk src dst (src e) t (e::es)

theorem Walk.append {src dst : E → V} {s t u : V} {xs ys : List E}
    (h : Walk src dst s t xs) (hy : Walk src dst t u ys) :
    Walk src dst s u (xs++ys) := by
  induction h with
  | nil v => exact hy
  | cons e ht ih => exact .cons e (ih hy)

def visited (dst : E → V) (s : V) (es : List E) : List V := s::es.map dst

theorem Walk.edges_visited {src dst : E → V} {s t : V} {xs : List E}
    (h : Walk src dst s t xs) : ∀ e∈xs, src e∈visited dst s xs ∧ dst e∈visited dst s xs := by
  induction h with
  | nil v => simp
  | cons e hw ih =>
    intro f hf
    rcases List.mem_cons.mp hf with he|hm
    · subst f
      simp [visited]
    · obtain ⟨hs,hd⟩ := ih f hm
      exact ⟨List.mem_cons_of_mem _ hs,List.mem_cons_of_mem _ hd⟩

theorem Walk.split {src dst : E → V} {s t x : V} {es : List E}
    (h : Walk src dst s t es) (hx : x ∈ visited dst s es) :
    ∃ before after, es=before++after ∧ Walk src dst s x before ∧ Walk src dst x t after := by
  induction h with
  | nil v =>
    have he : x=v := by simpa [visited] using hx
    subst x
    exact ⟨[],[],rfl,.nil _,.nil _⟩
  | cons e hw ih =>
    rcases List.mem_cons.mp hx with he|hm
    · subst x
      exact ⟨[],_,rfl,.nil _,.cons e hw⟩
    · obtain ⟨before,after,he,hb,ha⟩ := ih hm
      refine ⟨e::before,after,?_,.cons e hb,ha⟩
      simp [he]

def outCount [DecidableEq V] (src : E→V) (es : List E) (v : V) : Nat :=
  es.countP (fun e => decide (src e=v))

def inCount [DecidableEq V] (dst : E→V) (es : List E) (v : V) : Nat :=
  es.countP (fun e => decide (dst e=v))

def balance [DecidableEq V] (src dst : E→V) (es : List E) (v : V) : Int :=
  (outCount src es v : Int) - (inCount dst es v : Int)

def delta [DecidableEq V] (s v : V) : Int := if s=v then 1 else 0

theorem balance_cons [DecidableEq V] (src dst : E→V) (e : E) (es : List E) (v : V) :
    balance src dst (e::es) v =
      delta (src e) v - delta (dst e) v + balance src dst es v := by
  unfold balance outCount inCount delta
  rw [List.countP_cons,List.countP_cons]
  by_cases hs : src e=v <;> by_cases ht : dst e=v <;> simp [hs,ht] <;> omega

theorem balance_append [DecidableEq V] (src dst : E→V) (xs ys : List E) (v : V) :
    balance src dst (xs++ys) v = balance src dst xs v + balance src dst ys v := by
  simp only [balance,outCount,inCount,List.countP_append,Int.natCast_add]
  omega

theorem balance_perm [DecidableEq V] (src dst : E→V) {xs ys : List E}
    (hp : xs.Perm ys) (v : V) :
    balance src dst xs v=balance src dst ys v := by
  unfold balance outCount inCount
  rw [hp.countP_eq,hp.countP_eq]

theorem Walk.balance [DecidableEq V] {src dst : E→V} {s t : V} {xs : List E}
    (h : Walk src dst s t xs) (v : V) :
    balance src dst xs v=delta s v-delta t v := by
  induction h with
  | nil w => simp [DirectedEuler.balance,outCount,inCount]
  | cons e hw ih =>
    rw [balance_cons,ih]
    omega

theorem outCount_zero [DecidableEq V] (src : E→V) (es : List E) (v : V) :
    outCount src es v=0 ↔ ∀ e∈es, src e≠v := by
  unfold outCount
  rw [List.countP_eq_zero]
  simp

theorem inCount_zero [DecidableEq V] (dst : E→V) (es : List E) (v : V) :
    inCount dst es v=0 ↔ ∀ e∈es, dst e≠v := by
  unfold inCount
  rw [List.countP_eq_zero]
  simp

theorem balanced_no_out_no_in [DecidableEq V] (src dst : E→V) (es : List E) (v : V)
    (hb : balance src dst es v=0) (ho : ∀ e∈es, src e≠v) :
    ∀ e∈es, dst e≠v := by
  apply (inCount_zero dst es v).mp
  have h0 := (outCount_zero src es v).mpr ho
  unfold balance at hb
  omega

theorem maximalTrail_aux (src dst : E→V) (n : Nat) (es : List E) (s : V)
    (hn : es.length≤n) :
    ∃ t used rest, es.Perm (used++rest) ∧ Walk src dst s t used ∧
      ∀ e∈rest, src e≠t := by
  classical
  induction n generalizing es s with
  | zero =>
    have he : es=[] := by
      apply List.eq_nil_of_length_eq_zero
      omega
    subst es
    exact ⟨s,[],[],List.Perm.nil,.nil _,by simp⟩
  | succ n ih =>
    by_cases h : ∃ e∈es, src e=s
    · obtain ⟨e,he,hs⟩ := h
      obtain ⟨pre,post,hList⟩ := List.mem_iff_append.mp he
      have hlen : (pre++post).length≤n := by
        rw [hList] at hn
        simp only [List.length_append,List.length_cons] at hn
        simp only [List.length_append]
        omega
      obtain ⟨t,used,rest,hperm,hw,ht⟩ := ih (pre++post) (dst e) hlen
      refine ⟨t,e::used,rest,?_,?_,ht⟩
      · rw [hList]
        exact List.perm_middle.trans (hperm.cons e)
      · rw [← hs]
        exact Walk.cons e hw
    · refine ⟨s,[],es,?_,.nil _,?_⟩
      · exact List.Perm.refl _
      · intro e he he'
        exact h ⟨e,he,he'⟩

theorem maximalTrail (src dst : E→V) (es : List E) (s : V) :
    ∃ t used rest, es.Perm (used++rest) ∧ Walk src dst s t used ∧
      ∀ e∈rest, src e≠t :=
  maximalTrail_aux src dst es.length es s (Nat.le_refl _)

theorem partialTrail [DecidableEq V] (src dst : E→V) (es : List E) (s t : V)
    (hb : ∀ v, balance src dst es v=delta s v-delta t v) :
    ∃ used rest, es.Perm (used++rest) ∧ Walk src dst s t used ∧
      (∀ v, balance src dst rest v=0) ∧ (∀ e∈rest, src e≠t) := by
  obtain ⟨u,used,rest,hperm,hw,hn⟩ := maximalTrail src dst es s
  have hRest : ∀ v, balance src dst rest v=delta u v-delta t v := by
    intro v
    have h := balance_perm src dst hperm v
    rw [balance_append,hw.balance v,hb v] at h
    omega
  have hut : u=t := by
    by_cases h : u=t
    · exact h
    · have h0 := hRest u
      have hz := (outCount_zero src rest u).mpr hn
      have hn' : t≠u := Ne.symm h
      simp [delta,hn'] at h0
      unfold balance at h0
      omega
  subst u
  exact ⟨used,rest,hperm,hw,(fun v => by rw [hRest]; omega),hn⟩

/-- Weak edge-support connectivity from s: every set containing s and
invariant along either endpoint of every arc contains all arc endpoints.
This permits the empty graph and isolated vertices outside the support. -/
def SupportConnected (src dst : E→V) (s : V) (es : List E) : Prop :=
  ∀ P : V→Prop, P s → (∀ e∈es, P (src e) ↔ P (dst e)) →
    ∀ e∈es, P (src e) ∧ P (dst e)

inductive Reachable (src dst : E→V) (es : List E) (s : V) : V→Prop where
  | refl : Reachable src dst es s s
  | forward (e : E) : e∈es → Reachable src dst es s (src e) → Reachable src dst es s (dst e)
  | backward (e : E) : e∈es → Reachable src dst es s (dst e) → Reachable src dst es s (src e)

theorem Reachable.closed {src dst : E→V} {es : List E} {s v : V}
    (h : Reachable src dst es s v) (P : V→Prop) (hs : P s)
    (he : ∀ e∈es, P (src e) ↔ P (dst e)) : P v := by
  induction h with
  | refl => exact hs
  | forward e hm hr ih => exact (he e hm).mp ih
  | backward e hm hr ih => exact (he e hm).mpr ih

theorem connected_iff_reachable (src dst : E→V) (s : V) (es : List E) :
    SupportConnected src dst s es ↔
    ∀ e∈es, Reachable src dst es s (src e) ∧ Reachable src dst es s (dst e) := by
  constructor
  · intro h
    apply h (Reachable src dst es s) .refl
    intro e hm
    exact ⟨.forward e hm,.backward e hm⟩
  · intro h P hs he e hm
    exact ⟨(h e hm).1.closed P hs he,(h e hm).2.closed P hs he⟩

theorem Walk.connected {src dst : E→V} {s t : V} {es : List E}
    (hw : Walk src dst s t es) : SupportConnected src dst s es := by
  intro P hs he
  induction hw with
  | nil v => simp
  | cons e ht ih =>
    intro f hf
    have hDst := (he e List.mem_cons_self).mp hs
    rcases List.mem_cons.mp hf with h|hm
    · subst f
      exact ⟨hs,hDst⟩
    · exact ih hDst (fun g hg => he g (List.mem_cons_of_mem _ hg)) f hm

theorem SupportConnected.perm {src dst : E→V} {s : V} {xs ys : List E}
    (h : SupportConnected src dst s xs) (hp : xs.Perm ys) :
    SupportConnected src dst s ys := by
  intro P hs he e hm
  exact h P hs (fun f hf => he f (hp.mem_iff.mp hf)) e (hp.mem_iff.mpr hm)

theorem incident_unused [DecidableEq V] (src dst : E→V) (es used rest : List E) (s t : V)
    (hp : es.Perm (used++rest)) (hw : Walk src dst s t used)
    (hb : ∀ v, balance src dst rest v=0) (hc : SupportConnected src dst s es)
    (hn : rest≠[]) :
    ∃ e∈rest, src e∈visited dst s used := by
  classical
  by_cases h : ∃ e∈rest, src e∈visited dst s used
  · exact h
  · have hs : ∀ e∈rest, src e∉visited dst s used := fun e hm hv => h ⟨e,hm,hv⟩
    have hd : ∀ e∈rest, dst e∉visited dst s used := by
      intro e hm hv
      have ho : ∀ f∈rest, src f≠dst e := by
        intro f hf he
        exact hs f hf (he ▸ hv)
      exact balanced_no_out_no_in src dst rest (dst e) (hb _) ho e hm rfl
    have h' := hc (fun v => v∈visited dst s used) List.mem_cons_self
    have he : ∀ e∈es, (src e∈visited dst s used) ↔ (dst e∈visited dst s used) := by
      intro e hm
      rcases List.mem_append.mp (hp.mem_iff.mp hm) with hU|hR
      · have H := hw.edges_visited e hU
        exact ⟨fun _ => H.2,fun _ => H.1⟩
      · exact ⟨fun v => False.elim (hs e hR v),fun v => False.elim (hd e hR v)⟩
    cases rest with
    | nil => contradiction
    | cons e rs =>
      have hm : e∈es := hp.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self)
      exact False.elim (hs e List.mem_cons_self (h' he e hm).1)

theorem unused_nonempty (src : E→V) (rest used leftover : List E) (x : V)
    (hp : rest.Perm (used++leftover)) (hno : ∀ e∈leftover, src e≠x)
    (he : ∃ e∈rest, src e=x) : used≠[] := by
  intro hn
  rw [hn,List.nil_append] at hp
  obtain ⟨e,hm,hx⟩ := he
  exact hno e (hp.mem_iff.mp hm) hx

theorem splice_perm (pre after cycle rest : List E) :
    ((pre++after)++(cycle++rest)).Perm (((pre++cycle)++after)++rest) := by
  simp only [List.append_assoc]
  simpa only [List.append_assoc] using ((List.perm_append_comm (l₁:=after) (l₂:=cycle)).append_right rest).append_left pre

/-- Splice unused directed circuits into a current source-target trail. -/
theorem completeTrail_aux [DecidableEq V] (src dst : E→V) (es : List E) (s t : V)
    (hc : SupportConnected src dst s es)
    (n : Nat) (used rest : List E)
    (hp : es.Perm (used++rest)) (hw : Walk src dst s t used)
    (hb : ∀ v, balance src dst rest v=0) (hn : rest.length≤n) :
    ∃ w, es.Perm w ∧ Walk src dst s t w := by
  induction n generalizing used rest with
  | zero =>
    have he : rest=[] := by apply List.eq_nil_of_length_eq_zero; omega
    subst rest
    exact ⟨used,by simpa using hp,hw⟩
  | succ n ih =>
    by_cases he : rest=[]
    · subst rest
      exact ⟨used,by simpa using hp,hw⟩
    · obtain ⟨e,hem,hev⟩ := incident_unused src dst es used rest s t hp hw hb hc he
      let x := src e
      obtain ⟨pre,after,heq,hpre,hafter⟩ := hw.split hev
      have hbal : ∀ v, balance src dst rest v=delta x v-delta x v := by
        intro v
        rw [hb]
        omega
      obtain ⟨cycle,leftover,hperm,hcy,hleft,hno⟩ := partialTrail src dst rest x x hbal
      have hne : cycle≠[] := unused_nonempty src rest cycle leftover x hperm hno ⟨e,hem,rfl⟩
      have hpos : 0<cycle.length := by
        by_cases h0 : cycle.length=0
        · exact False.elim (hne (List.eq_nil_of_length_eq_zero h0))
        · omega
      have hlen := hperm.length_eq
      simp only [List.length_append] at hlen
      have hsmall : leftover.length≤n := by omega
      have hnewp : es.Perm (((pre++cycle)++after)++leftover) := by
        rw [heq] at hp
        exact (hp.trans (hperm.append_left (pre++after))).trans
          (splice_perm pre after cycle leftover)
      exact ih _ _ hnewp ((hpre.append hcy).append hafter) hleft hsmall

theorem euler_trail [DecidableEq V] (src dst : E→V) (es : List E) (s t : V)
    (hb : ∀ v, balance src dst es v=delta s v-delta t v)
    (hc : SupportConnected src dst s es) :
    ∃ w, es.Perm w ∧ Walk src dst s t w := by
  obtain ⟨used,rest,hperm,hw,hrest,_⟩ := partialTrail src dst es s t hb
  exact completeTrail_aux src dst es s t hc rest.length used rest hperm hw hrest (Nat.le_refl _)

theorem euler_iff [DecidableEq V] (src dst : E→V) (es : List E) (s t : V) :
    (∃ w, es.Perm w ∧ Walk src dst s t w) ↔
      (∀ v, balance src dst es v=delta s v-delta t v) ∧ SupportConnected src dst s es := by
  constructor
  · rintro ⟨w,hp,hw⟩
    refine ⟨?_,hw.connected.perm hp.symm⟩
    intro v
    rw [balance_perm src dst hp,hw.balance]
  · rintro ⟨hb,hc⟩
    exact euler_trail src dst es s t hb hc

#print axioms Walk.append
#print axioms Walk.edges_visited
#print axioms Walk.split
#print axioms Walk.balance
#print axioms balanced_no_out_no_in
#print axioms maximalTrail
#print axioms partialTrail
#print axioms connected_iff_reachable
#print axioms Walk.connected
#print axioms incident_unused
#print axioms unused_nonempty
#print axioms splice_perm
#print axioms completeTrail_aux
#print axioms euler_trail
#print axioms euler_iff
end DirectedEuler
