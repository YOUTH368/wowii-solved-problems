import DirectedEuler
namespace DirectedEuler

variable {E V T : Type}

/-- A finite list of edge types and their nonnegative integer counts determines
    the actual multigraph list of edge occurrences, including parallel arcs. -/
def expandCounts (types : List E) (x : E→Nat) : List E :=
  types.flatMap (fun e => List.replicate (x e) e)

def positiveSupport (types : List E) (x : E→Nat) : List E :=
  types.filter (fun e => x e != 0)

theorem mem_expandCounts (types : List E) (x : E→Nat) (e : E) :
    e∈expandCounts types x ↔ e∈types ∧ x e≠0 := by
  unfold expandCounts
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,hm⟩
    obtain ⟨hn,he⟩ := List.mem_replicate.mp hm
    subst a
    exact ⟨ha,hn⟩
  · rintro ⟨hm,hn⟩
    exact ⟨e,hm,List.mem_replicate.mpr ⟨hn,rfl⟩⟩

theorem mem_positiveSupport (types : List E) (x : E→Nat) (e : E) :
    e∈positiveSupport types x ↔ e∈expandCounts types x := by
  rw [positiveSupport,List.mem_filter,mem_expandCounts,bne_iff_ne]

theorem support_expand_iff (src dst : E→V) (s : V) (types : List E) (x : E→Nat) :
    SupportConnected src dst s (expandCounts types x) ↔
      SupportConnected src dst s (positiveSupport types x) := by
  constructor
  · intro h P hs he e hm
    exact h P hs (fun f hf => he f ((mem_positiveSupport types x f).mpr hf)) e
      ((mem_positiveSupport types x e).mp hm)
  · intro h P hs he e hm
    exact h P hs (fun f hf => he f ((mem_positiveSupport types x f).mp hf)) e
      ((mem_positiveSupport types x e).mpr hm)

theorem countP_expand (p : E→Bool) (types : List E) (x : E→Nat) :
    (expandCounts types x).countP p = (types.map (fun e => if p e then x e else 0)).sum := by
  induction types with
  | nil => rfl
  | cons e es ih =>
    simp only [expandCounts,List.flatMap_cons,List.countP_append,List.countP_replicate,
      List.map_cons,List.sum_cons]
    rw [← expandCounts,ih]

theorem expandCounts_length (types : List E) (x : E→Nat) :
    (expandCounts types x).length=(types.map x).sum := by
  induction types with
  | nil => rfl
  | cons a as ih =>
    simp [expandCounts] at ih ⊢

def edgeCount [DecidableEq E] (e : E) (es : List E) : Nat :=
  es.countP (fun a => decide (a=e))

theorem countOnTypes [DecidableEq E] (types : List E) (x : E→Nat) (e : E)
    (h : types.Nodup) :
    (types.map (fun a => if a=e then x a else 0)).sum = if e∈types then x e else 0 := by
  induction types with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    by_cases he : a=e
    · subst e
      simp [ih ht,hn]
    · simp [he,Ne.symm he,ih ht]

theorem edgeCount_expand [DecidableEq E] (types : List E) (x : E→Nat) (e : E)
    (h : types.Nodup) :
    edgeCount e (expandCounts types x) = if e∈types then x e else 0 := by
  rw [edgeCount,countP_expand]
  simpa using countOnTypes types x e h

theorem edgeCount_perm [DecidableEq E] (e : E) {xs ys : List E} (hp : xs.Perm ys) :
    edgeCount e xs=edgeCount e ys := by
  exact hp.countP_eq _

theorem edgeCount_eq_count [DecidableEq E] [BEq E] [LawfulBEq E] (e : E) (xs : List E) :
    edgeCount e xs=xs.count e := by
  rw [edgeCount,List.count_eq_countP]
  apply List.countP_congr
  intro a ha
  simp [beq_iff_eq]

theorem expand_perm_iff [DecidableEq E] [BEq E] [LawfulBEq E] (types : List E) (x : E→Nat)
    (h : types.Nodup) (w : List E) :
    (expandCounts types x).Perm w ↔
      ∀ e, edgeCount e w = if e∈types then x e else 0 := by
  constructor
  · intro hp e
    rw [← edgeCount_perm e hp,edgeCount_expand types x e h]
    by_cases hm : e∈types <;> simp [hm]
  · intro hm
    apply List.perm_iff_count.mpr
    intro e
    rw [← edgeCount_eq_count,← edgeCount_eq_count,edgeCount_expand types x e h,hm e]
    by_cases he : e∈types <;> simp [he]

def weighted (f : E→Nat) (es : List E) : Nat := (es.map f).sum

theorem sum_replicate_nat (n a : Nat) : (List.replicate n a).sum=n*a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]

theorem weighted_expand (f : E→Nat) (types : List E) (x : E→Nat) :
    weighted f (expandCounts types x)=(types.map (fun e => x e * f e)).sum := by
  induction types with
  | nil => rfl
  | cons a as ih =>
    simp only [expandCounts,List.flatMap_cons,weighted,List.map_append,List.sum_append,
      List.map_replicate,sum_replicate_nat,List.map_cons,List.sum_cons]
    rw [← expandCounts,← weighted,ih]

theorem weighted_perm (f : E→Nat) {xs ys : List E} (hp : xs.Perm ys) :
    weighted f xs=weighted f ys := by
  induction hp with
  | nil => rfl
  | cons e h ih => simp [weighted] at ih ⊢; rw [ih]
  | swap a b es => simp [weighted]; omega
  | trans h h' ih ih' => exact ih.trans ih'

def linearBalance [DecidableEq V] (src dst : E→V) (types : List E) (x : E→Nat) (v : V) : Int :=
  (types.map (fun e => (x e : Int)*(delta (src e) v-delta (dst e) v))).sum

theorem balance_replicate [DecidableEq V] (src dst : E→V) (e : E) (n : Nat) (v : V) :
    balance src dst (List.replicate n e) v=(n:Int)*(delta (src e) v-delta (dst e) v) := by
  unfold balance outCount inCount delta
  rw [List.countP_replicate,List.countP_replicate]
  by_cases hs : src e=v <;> by_cases hd : dst e=v <;> simp [hs,hd] <;> omega

theorem balance_expand [DecidableEq V] (src dst : E→V) (types : List E) (x : E→Nat) (v : V) :
    balance src dst (expandCounts types x) v=linearBalance src dst types x v := by
  induction types with
  | nil => rfl
  | cons a as ih =>
    simp only [expandCounts,List.flatMap_cons,balance_append,balance_replicate,
      linearBalance,List.map_cons,List.sum_cons]
    rw [← expandCounts,ih]
    rfl

def labelCount [DecidableEq T] (label : E→T) (a : T) (w : List E) : Nat :=
  w.countP (fun e => decide (label e=a))

def linearLabelCount [DecidableEq T] (label : E→T) (types : List E) (x : E→Nat) (a : T) : Nat :=
  (types.map (fun e => if label e=a then x e else 0)).sum

theorem labelCount_expand [DecidableEq T] (label : E→T) (types : List E) (x : E→Nat) (a : T) :
    labelCount label a (expandCounts types x)=linearLabelCount label types x a := by
  rw [labelCount,countP_expand]
  simp [linearLabelCount]

theorem labelCount_perm [DecidableEq T] (label : E→T) (a : T) {xs ys : List E} (hp : xs.Perm ys) :
    labelCount label a xs=labelCount label a ys := hp.countP_eq _

/-- Exact integer flow feasibility is equivalent to a trail traversing exactly
the prescribed multiset, with exact emission counts and objective. Support is
the set of strictly positive variables (zero variables contribute no arcs). -/
theorem countFlow_iff [DecidableEq E] [BEq E] [LawfulBEq E]
    [DecidableEq V] [DecidableEq T] (src dst : E→V) (label : E→T) (weight : E→Nat)
    (types : List E) (x : E→Nat) (ht : types.Nodup) (s t : V)
    (multiplicity : T→Nat) (charge : Nat) :
    ((∀ v, linearBalance src dst types x v=delta s v-delta t v) ∧
      SupportConnected src dst s (positiveSupport types x) ∧
      (∀ a, linearLabelCount label types x a=multiplicity a) ∧
      (types.map (fun e => x e * weight e)).sum=charge) ↔
    ∃ w : List E, (∀ e, edgeCount e w=if e∈types then x e else 0) ∧
      Walk src dst s t w ∧ (∀ a, labelCount label a w=multiplicity a) ∧ weighted weight w=charge := by
  constructor
  · rintro ⟨hb,hc,hm,hcst⟩
    have hb' : ∀ v, balance src dst (expandCounts types x) v=delta s v-delta t v := by
      intro v; rw [balance_expand,hb]
    obtain ⟨w,hp,hw⟩ := euler_trail src dst (expandCounts types x) s t hb'
      ((support_expand_iff src dst s types x).mpr hc)
    refine ⟨w,(expand_perm_iff types x ht w).mp hp,hw,?_,?_⟩
    · intro a
      rw [← labelCount_perm label a hp,labelCount_expand,hm]
    · rw [← weighted_perm weight hp,weighted_expand,hcst]
  · rintro ⟨w,hm,hw,hl,hcst⟩
    have hp := (expand_perm_iff types x ht w).mpr hm
    refine ⟨?_,?_,?_,?_⟩
    · intro v
      rw [← balance_expand,balance_perm src dst hp,hw.balance]
    · exact (support_expand_iff src dst s types x).mp (hw.connected.perm hp.symm)
    · intro a
      rw [← labelCount_expand,labelCount_perm label a hp,hl]
    · rw [← weighted_expand,weighted_perm weight hp,hcst]

#print axioms mem_expandCounts
#print axioms support_expand_iff
#print axioms countP_expand
#print axioms expandCounts_length
#print axioms edgeCount_expand
#print axioms expand_perm_iff
#print axioms weighted_expand
#print axioms weighted_perm
#print axioms balance_expand
#print axioms labelCount_expand
#print axioms countFlow_iff
end DirectedEuler
