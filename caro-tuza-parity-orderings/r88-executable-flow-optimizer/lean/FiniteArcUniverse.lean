/- SPDX-License-Identifier: MIT -/
import AugmentedEulerBridge
import CountFlow

namespace ParityAutomaton

theorem state_list_injective {n : Nat} {q r : finiteState n}
    (h : List.ofFn q = List.ofFn r) : q=r := by
  unfold finiteState at q r
  funext i
  have hh := congrArg (fun xs : List (Fin 6) => xs[i.val]?) h
  change (List.ofFn q)[i.val]? = (List.ofFn r)[i.val]? at hh
  have hq : (List.ofFn q)[i.val]? = some (q i) := by
    rw [List.getElem?_ofFn, dif_pos i.isLt]
  have hr : (List.ofFn r)[i.val]? = some (r i) := by
    rw [List.getElem?_ofFn, dif_pos i.isLt]
  exact Option.some.inj (hq.symm.trans (hh.trans hr))

instance finiteStateDecEq (n : Nat) : DecidableEq (finiteState n) := fun q r =>
  if h : List.ofFn q=List.ofFn r then isTrue (state_list_injective h)
  else isFalse (fun e => h (congrArg List.ofFn e))

instance traceArcDecEq (n : Nat) : DecidableEq (TraceArc n) := fun e f =>
  if h : e.src=f.src ∧ e.dst=f.dst ∧ e.emit=f.emit then
    isTrue (by cases e; cases f; simp_all)
  else isFalse (fun he => h (he ▸ ⟨rfl,rfl,rfl⟩))

theorem nodup_map_injective {α β : Type} (f : α → β) (xs : List α)
    (hn : xs.Nodup) (hi : ∀ a b, f a=f b → a=b) : (xs.map f).Nodup := by
  exact List.Pairwise.map f (fun a b h he => h (hi a b he)) hn

def cross {α β : Type} (xs : List α) (ys : List β) : List (α×β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem cross_mem {α β : Type} (xs : List α) (ys : List β) (a : α) (b : β) :
    (a,b) ∈ cross xs ys ↔ a∈xs ∧ b∈ys := by
  simp [cross,List.mem_flatMap,List.mem_map]

theorem cross_length {α β : Type} (xs : List α) (ys : List β) :
    (cross xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons a as ih =>
    change ((ys.map (fun y => (a,y))) ++ cross as ys).length = (a::as).length * ys.length
    simp [ih,Nat.succ_mul,Nat.add_comm]

theorem cross_nodup {α β : Type} (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) : (cross xs ys).Nodup := by
  induction xs with
  | nil => simp [cross]
  | cons a as ih =>
    obtain ⟨ha,has⟩ := List.nodup_cons.mp hx
    change ((ys.map (fun y=>(a,y))) ++ cross as ys).Nodup
    apply List.nodup_append.mpr
    refine ⟨nodup_map_injective _ ys hy (fun _ _ e => congrArg Prod.snd e),ih has,?_⟩
    intro x hx y hy' he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    subst y
    exact ha ((cross_mem as ys a b).mp hy').1

def consState {n : Nat} (p : Fin 6 × finiteState n) : finiteState (n+1) :=
  Fin.cases p.1 p.2

theorem consState_inj {n : Nat} (p q : Fin 6 × finiteState n)
    (he : consState p=consState q) : p=q := by
  apply Prod.ext
  · exact congrFun he 0
  · funext i
    exact congrFun he i.succ

def allFlagStates : (n : Nat) → List (finiteState n)
  | 0 => [Fin.elim0]
  | n+1 => (cross (List.finRange 6) (allFlagStates n)).map consState

theorem allFlagStates_mem (n : Nat) (q : finiteState n) : q ∈ allFlagStates n := by
  induction n with
  | zero =>
    have h : q=Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [h]
    exact List.mem_cons_self
  | succ n ih =>
    unfold allFlagStates
    apply List.mem_map.mpr
    refine ⟨(q 0,fun i => q i.succ),(cross_mem _ _ _ _).mpr ⟨List.mem_finRange _,ih _⟩,?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [consState]

theorem allFlagStates_length (n : Nat) : (allFlagStates n).length = 6^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [allFlagStates,List.length_map,cross_length,ih,Nat.pow_succ,Nat.mul_comm]

theorem allFlagStates_nodup (n : Nat) : (allFlagStates n).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.mpr ⟨fun h => List.not_mem_nil h,List.nodup_nil⟩
  | succ n ih =>
    exact nodup_map_injective _ _ (cross_nodup _ _ (List.nodup_finRange _) ih) consState_inj

def cursorStates (n r : Nat) : List (AugState n) :=
  cross (allFlagStates n) (List.range (r+1))

theorem cursorStates_mem (n r : Nat) (s : AugState n) :
    s∈cursorStates n r ↔ s.2≤r := by
  rcases s with ⟨q,i⟩
  rw [cursorStates,cross_mem,List.mem_range]
  simp [allFlagStates_mem]
  omega

theorem cursorStates_length (n r : Nat) : (cursorStates n r).length = 6^n*(r+1) := by
  simp [cursorStates,cross_length,allFlagStates_length]

theorem cursorStates_nodup (n r : Nat) : (cursorStates n r).Nodup :=
  cross_nodup _ _ (allFlagStates_nodup _) List.nodup_range

def stepState {n : Nat} (q : finiteState n) (a : Fin n) (live : Bool) : finiteState n :=
  fun t => if t=a then encodeFlags ⟨!(decodeFlags (q a)).parity,true,live⟩ else q t

/-- A legal transition determines the complete destination state from its
source, emitted label and one live/not-live bit. -/
theorem stepState_of_finiteStep {n : Nat} {q r : finiteState n} {a : Fin n}
    (h : finiteStep q r a) :
    stepState q a (decodeFlags (r a)).live = r := by
  funext t
  by_cases he : t=a
  · subst t
    have hh := h a
    simp only [ite_true] at hh
    unfold stepState
    rw [if_pos rfl]
    have hEq : (⟨!(decodeFlags (q a)).parity,true,(decodeFlags (r a)).live⟩ : Flags) =
      decodeFlags (r a) := by
      cases hh
      rename_i _ hh
      cases hh
      rename_i hs hp
      cases h' : decodeFlags (r a)
      simp_all
    rw [hEq,encode_decode]
  · have hh : r t=q t := by simpa only [if_neg he] using h t
    simp [stepState,he,hh]

def candidateArc {n : Nat} (cover : Nat → Bool)
    (p : AugState n × (Fin n × Bool)) : TraceArc n :=
  ⟨p.1,(stepState p.1.1 p.2.1 p.2.2,
    if cover p.2.1.val then p.1.2+1 else p.1.2),p.2.1⟩

theorem candidateArc_inj {n : Nat} (cover : Nat → Bool)
    (p q : AugState n × (Fin n × Bool)) (he : candidateArc cover p = candidateArc cover q) : p=q := by
  have hs : p.1=q.1 := congrArg TraceArc.src he
  have hl : p.2.1=q.2.1 := congrArg TraceArc.emit he
  have hd := congrArg (fun a => a.dst.1 p.2.1) he
  change stepState p.1.1 p.2.1 p.2.2 p.2.1 =
    stepState q.1.1 q.2.1 q.2.2 p.2.1 at hd
  rw [hs,hl] at hd
  simp only [stepState,ite_true] at hd
  have hvalid (b : Bool) : validFlags ⟨!(decodeFlags (q.1.1 q.2.1)).parity,true,b⟩ := by
    simp [validFlags]
  have hb := congrArg (fun x => (decodeFlags x).live) hd
  rw [decode_encode _ (hvalid _),decode_encode _ (hvalid _)] at hb
  exact Prod.ext hs (Prod.ext hl hb)

def candidateArcs (n r : Nat) (cover : Nat → Bool) : List (TraceArc n) :=
  (cross (cursorStates n r) (cross (List.finRange n) [false,true])).map (candidateArc cover)

theorem candidateArcs_nodup (n r : Nat) (cover : Nat → Bool) :
    (candidateArcs n r cover).Nodup := by
  apply nodup_map_injective
  · apply cross_nodup
    · exact cursorStates_nodup _ _
    · apply cross_nodup
      · exact List.nodup_finRange _
      · decide
  · exact candidateArc_inj cover

theorem candidateArcs_length (n r : Nat) (cover : Nat → Bool) :
    (candidateArcs n r cover).length = 6^n*(r+1)*(2*n) := by
  simp [candidateArcs,cross_length,cursorStates_length,Nat.mul_comm 2 n]

theorem allowedArc_candidate {n : Nat} (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) (e : TraceArc n)
    (h : allowedArc cover K desired e) (hs : e.src.2≤desired.length) :
    e ∈ candidateArcs n desired.length cover := by
  unfold candidateArcs
  apply List.mem_map.mpr
  let p : AugState n × (Fin n × Bool) := (e.src,e.emit,(decodeFlags (e.dst.1 e.emit)).live)
  refine ⟨p,(cross_mem _ _ _ _).mpr ⟨(cursorStates_mem _ _ _).mpr hs,
    (cross_mem _ _ _ _).mpr ⟨List.mem_finRange _,?_⟩⟩,?_⟩
  · cases (decodeFlags (e.dst.1 e.emit)).live <;> simp
  · have hst := stepState_of_finiteStep h.1
    have hc : (if cover e.emit.val then e.src.2+1 else e.src.2)=e.dst.2 := by
      by_cases hcov : cover e.emit.val=true
      · have hh := h.2
        rw [if_pos hcov] at hh ⊢
        exact hh.2.symm
      · have hh := h.2
        rw [if_neg hcov] at hh ⊢
        exact hh.symm
    cases e
    simp_all [candidateArc,p]

#print axioms state_list_injective
#print axioms cross_mem
#print axioms cross_length
#print axioms cross_nodup
#print axioms consState_inj
#print axioms allFlagStates_mem
#print axioms allFlagStates_length
#print axioms allFlagStates_nodup
#print axioms cursorStates_mem
#print axioms cursorStates_length
#print axioms cursorStates_nodup
#print axioms stepState_of_finiteStep
#print axioms candidateArc_inj
#print axioms candidateArcs_nodup
#print axioms candidateArcs_length
#print axioms allowedArc_candidate
end ParityAutomaton
