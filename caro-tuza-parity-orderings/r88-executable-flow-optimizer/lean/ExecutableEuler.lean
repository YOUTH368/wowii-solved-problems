import GreedyTrail
namespace DirectedEuler

variable {E V : Type} [DecidableEq V]

/-- Split a walk at the first occurrence of vertex x, preserving every
    edge occurrence. The function is also defined on arbitrary edge lists. -/
def cutWalk (dst : E→V) (x : V) : V → List E → Option (List E × List E)
  | s,[] => if s=x then some ([],[]) else none
  | s,e::es => if s=x then some ([],e::es)
    else (cutWalk dst x (dst e) es).map (fun p => (e::p.1,p.2))

theorem cutWalk_sound (src dst : E→V) (x s t : V) (es pre post : List E)
    (hw : Walk src dst s t es) (hc : cutWalk dst x s es=some (pre,post)) :
    es=pre++post ∧ Walk src dst s x pre ∧ Walk src dst x t post := by
  induction hw generalizing pre post with
  | nil v =>
    by_cases he : v=x
    · subst x
      have h : pre=[] ∧ post=[] := by simpa [cutWalk] using hc.symm
      obtain ⟨hp,hq⟩ := h
      subst pre; subst post
      exact ⟨rfl,.nil _,.nil _⟩
    · simp [cutWalk,he] at hc
  | @cons e t es hw ih =>
    by_cases he : src e=x
    · have h : pre=[] ∧ post=e::es := by simpa [cutWalk,he] using hc.symm
      obtain ⟨hp,hq⟩ := h
      subst pre; subst post
      refine ⟨rfl,?_,?_⟩
      · rw [he]
        exact .nil _
      · rw [← he]
        exact .cons e hw
    · rw [cutWalk,if_neg he] at hc
      obtain ⟨p,hp,hout⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨a,b⟩ := p
      have h : e::a=pre ∧ b=post := by simpa using hout
      obtain ⟨ha,hb⟩ := h
      subst pre; subst post
      obtain ⟨heq,hA,hB⟩ := ih a b hp
      exact ⟨by simp [heq],.cons e hA,hB⟩

theorem cutWalk_exists (src dst : E→V) (x s t : V) (es : List E)
    (hw : Walk src dst s t es) (h : x∈visited dst s es) :
    ∃ pre post, cutWalk dst x s es=some (pre,post) := by
  induction hw with
  | nil v =>
    have he : x=v := by simpa [visited] using h
    exact ⟨[],[],by simp [cutWalk,he]⟩
  | @cons e t es hw ih =>
    by_cases he : src e=x
    · exact ⟨[],e::es,by simp [cutWalk,he]⟩
    · have hx : x∈visited dst (dst e) es := by
        rcases List.mem_cons.mp h with he'|hm
        · exact False.elim (he he'.symm)
        · exact hm
      obtain ⟨pre,post,hc⟩ := ih hx
      exact ⟨e::pre,post,by simp [cutWalk,he,hc]⟩

/-- One actual deterministic splice. An unsuccessful guard returns none.
    The circuit itself is obtained by executable greedy extraction. -/
def extendOnce (src dst : E→V) (s : V) (used rest : List E) :
    Option (List E × List E) :=
  match rest.find? (fun e => decide (src e∈visited dst s used)) with
  | none => none
  | some e =>
    let x := src e
    match cutWalk dst x s used with
    | none => none
    | some (pre,post) =>
      let r := greedyTrail src dst rest.length x rest
      if r.terminal=x then some (((pre++r.used)++post),r.rest) else none

theorem extendOnce_sound (src dst : E→V) (s t : V) (es used rest used' rest' : List E)
    (hp : es.Perm (used++rest)) (hw : Walk src dst s t used)
    (he : extendOnce src dst s used rest=some (used',rest')) :
    es.Perm (used'++rest') ∧ Walk src dst s t used' := by
  unfold extendOnce at he
  cases hFind : rest.find? (fun e => decide (src e∈visited dst s used)) with
  | none => simp [hFind] at he
  | some e =>
    rw [hFind] at he
    dsimp only at he
    cases hCut : cutWalk dst (src e) s used with
    | none => simp [hCut] at he
    | some p =>
      rcases p with ⟨pre,post⟩
      rw [hCut] at he
      dsimp only at he
      let r := greedyTrail src dst rest.length (src e) rest
      by_cases hEnd : r.terminal=src e
      · have he' : ((pre++r.used)++post)=used' ∧ r.rest=rest' := by
          change (if r.terminal=src e then some (((pre++r.used)++post),r.rest) else none)=some (used',rest') at he
          simpa [hEnd] using he
        obtain ⟨hu,hr⟩ := he'
        subst used'; subst rest'
        obtain ⟨hEq,hBefore,hAfter⟩ := cutWalk_sound src dst (src e) s t used pre post hw hCut
        obtain ⟨hP,hW⟩ := greedyTrail_sound src dst rest.length (src e) rest
        change rest.Perm (r.used++r.rest) at hP
        change Walk src dst (src e) r.terminal r.used at hW
        rw [hEnd] at hW
        rw [hEq] at hp
        exact ⟨(hp.trans (hP.append_left (pre++post))).trans (splice_perm pre post r.used r.rest),
          (hBefore.append hW).append hAfter⟩
      · change (if r.terminal=src e then some (((pre++r.used)++post),r.rest) else none)=some (used',rest') at he
        simp [hEnd] at he

theorem extendOnce_success (src dst : E→V) (s t : V) (es used rest : List E)
    (hp : es.Perm (used++rest)) (hw : Walk src dst s t used)
    (hb : ∀ v, balance src dst rest v=0)
    (hc : SupportConnected src dst s es) (hn : rest≠[]) :
    ∃ used' rest', extendOnce src dst s used rest=some (used',rest') ∧
      es.Perm (used'++rest') ∧ Walk src dst s t used' ∧
      (∀ v, balance src dst rest' v=0) ∧ rest'.length<rest.length := by
  obtain ⟨e,hem,hev⟩ := incident_unused src dst es used rest s t hp hw hb hc hn
  have hFind : ∃ a, rest.find? (fun e => decide (src e∈visited dst s used))=some a := by
    cases h : rest.find? (fun e => decide (src e∈visited dst s used)) with
    | none =>
      have H := (List.find?_eq_none.mp h) e hem
      simp [hev] at H
    | some a => exact ⟨a,rfl⟩
  obtain ⟨a,ha⟩ := hFind
  have hm := List.mem_of_find?_eq_some ha
  have hv : src a∈visited dst s used := of_decide_eq_true (List.find?_some (p:=fun e : E => decide (src e∈visited dst s used)) ha)
  obtain ⟨pre,post,hCut⟩ := cutWalk_exists src dst (src a) s t used hw hv
  let x := src a
  let r := greedyTrail src dst rest.length x rest
  have hb' : ∀ v, balance src dst rest v=delta x v-delta x v := by
    intro v; rw [hb]; omega
  obtain ⟨hEnd,hB,hNo⟩ := greedyTrail_balanced src dst rest x x hb'
  have hNE := greedyTrail_nonempty src dst rest x x hb' ⟨a,hm,rfl⟩ rfl
  change r.terminal=x at hEnd
  change ∀ v, balance src dst r.rest v=0 at hB
  change r.used≠[] at hNE
  have heq : extendOnce src dst s used rest=some (((pre++r.used)++post),r.rest) := by
    unfold extendOnce
    rw [ha]
    dsimp only
    rw [hCut]
    change (if r.terminal=x then some (((pre++r.used)++post),r.rest) else none)=_
    simp [hEnd]
  obtain ⟨hp',hw'⟩ := extendOnce_sound src dst s t es used rest _ _ hp hw heq
  obtain ⟨hGreedy,_⟩ := greedyTrail_sound src dst rest.length x rest
  change rest.Perm (r.used++r.rest) at hGreedy
  have hLen := hGreedy.length_eq
  simp only [List.length_append] at hLen
  have hPos : 0<r.used.length := by
    by_cases hz : r.used.length=0
    · exact False.elim (hNE (List.eq_nil_of_length_eq_zero hz))
    · omega
  exact ⟨_,_,heq,hp',hw',hB,by omega⟩

/-- At most one circuit splice per fuel unit. The greedy extraction and
    edge scans are executable; no classical witness choice is used. -/
def completeExec (src dst : E→V) (s : V) : Nat → List E → List E → Option (List E)
  | 0,used,rest => if rest.isEmpty then some used else none
  | n+1,used,rest =>
    if rest.isEmpty then some used
    else match extendOnce src dst s used rest with
      | none => none
      | some (used',rest') => completeExec src dst s n used' rest'

theorem completeExec_sound (src dst : E→V) (s t : V) (es : List E) (n : Nat)
    (used rest w : List E) (hp : es.Perm (used++rest)) (hw : Walk src dst s t used)
    (he : completeExec src dst s n used rest=some w) :
    es.Perm w ∧ Walk src dst s t w := by
  induction n generalizing used rest with
  | zero =>
    cases rest with
    | nil =>
      have hh : used=w := by simpa [completeExec] using he
      subst w
      exact ⟨by simpa using hp,hw⟩
    | cons r rs => simp [completeExec] at he
  | succ n ih =>
    cases rest with
    | nil =>
      have hh : used=w := by simpa [completeExec] using he
      subst w
      exact ⟨by simpa using hp,hw⟩
    | cons r rs =>
      simp only [completeExec,List.isEmpty_cons,Bool.false_eq_true,if_false] at he
      cases hNext : extendOnce src dst s used (r::rs) with
      | none => simp [hNext] at he
      | some p =>
        rcases p with ⟨used',rest'⟩
        rw [hNext] at he
        obtain ⟨hp',hw'⟩ := extendOnce_sound src dst s t es used (r::rs) used' rest' hp hw hNext
        exact ih used' rest' hp' hw' he

theorem completeExec_success (src dst : E→V) (s t : V) (es : List E) (n : Nat)
    (used rest : List E) (hp : es.Perm (used++rest)) (hw : Walk src dst s t used)
    (hb : ∀ v, balance src dst rest v=0) (hc : SupportConnected src dst s es)
    (hn : rest.length≤n) : ∃ w, completeExec src dst s n used rest=some w := by
  induction n generalizing used rest with
  | zero =>
    have hz : rest=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst rest
    exact ⟨used,rfl⟩
  | succ n ih =>
    cases rest with
    | nil => exact ⟨used,rfl⟩
    | cons r rs =>
      obtain ⟨used',rest',he,hp',hw',hb',hLen⟩ :=
        extendOnce_success src dst s t es used (r::rs) hp hw hb hc (by simp)
      obtain ⟨w,hw⟩ := ih used' rest' hp' hw' hb' (by omega)
      exact ⟨w,by simp [completeExec,he,hw]⟩

/-- Deterministic Euler word extraction from the actual finite list. -/
def eulerExec (src dst : E→V) (es : List E) (s t : V) : Option (List E) :=
  let r := greedyTrail src dst es.length s es
  if r.terminal=t then completeExec src dst s r.rest.length r.used r.rest
  else none

theorem eulerExec_sound (src dst : E→V) (es : List E) (s t : V) (w : List E)
    (h : eulerExec src dst es s t=some w) : es.Perm w ∧ Walk src dst s t w := by
  let r := greedyTrail src dst es.length s es
  change (if r.terminal=t then completeExec src dst s r.rest.length r.used r.rest else none)=some w at h
  by_cases he : r.terminal=t
  · rw [if_pos he] at h
    obtain ⟨hp,hw⟩ := greedyTrail_sound src dst es.length s es
    change Walk src dst s r.terminal r.used at hw
    rw [he] at hw
    exact completeExec_sound src dst s t es r.rest.length r.used r.rest w hp hw h
  · simp [he] at h

theorem eulerExec_success (src dst : E→V) (es : List E) (s t : V)
    (hb : ∀ v, balance src dst es v=delta s v-delta t v)
    (hc : SupportConnected src dst s es) :
    ∃ w, eulerExec src dst es s t=some w := by
  let r := greedyTrail src dst es.length s es
  obtain ⟨hp,hw⟩ := greedyTrail_sound src dst es.length s es
  obtain ⟨he,hb',hno⟩ := greedyTrail_balanced src dst es s t hb
  change r.terminal=t at he
  change Walk src dst s r.terminal r.used at hw
  rw [he] at hw
  obtain ⟨w,he'⟩ := completeExec_success src dst s t es r.rest.length r.used r.rest hp hw hb' hc (Nat.le_refl _)
  refine ⟨w,?_⟩
  change (if r.terminal=t then completeExec src dst s r.rest.length r.used r.rest else none)=some w
  rw [if_pos he,he']

theorem eulerExec_iff (src dst : E→V) (es : List E) (s t : V) :
    (∃ w, eulerExec src dst es s t=some w) ↔
      (∀ v, balance src dst es v=delta s v-delta t v) ∧ SupportConnected src dst s es := by
  constructor
  · rintro ⟨w,h⟩
    exact (euler_iff src dst es s t).mp ⟨w,eulerExec_sound src dst es s t w h⟩
  · rintro ⟨hb,hc⟩
    exact eulerExec_success src dst es s t hb hc

#print axioms cutWalk_sound
#print axioms cutWalk_exists
#print axioms extendOnce_sound
#print axioms extendOnce_success
#print axioms completeExec_sound
#print axioms completeExec_success
#print axioms eulerExec_sound
#print axioms eulerExec_success
#print axioms eulerExec_iff
end DirectedEuler
