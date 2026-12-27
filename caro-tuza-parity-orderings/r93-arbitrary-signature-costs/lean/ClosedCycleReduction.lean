/- SPDX-License-Identifier: MIT -/
import ShortestPrices
namespace AssignmentPrices
open DirectedEuler
variable {V E : Type}

theorem walk_visited_sources {src dst : E→V} {s t : V} {es : List E}
    (h : Walk src dst s t es) : visited dst s es=es.map src++[t] := by
  induction h with
  | nil v=>rfl
  | cons e hw ih=>
    simp only [visited,List.map_cons,List.cons_append] at ih ⊢
    exact congrArg (src e :: ·) ih

theorem closed_sources_perm {src dst : E→V} {s : V} {es : List E}
    (h : Walk src dst s s es) : (es.map src).Perm (es.map dst) := by
  have he := walk_visited_sources h
  have hp : (s::es.map dst).Perm (s::es.map src) := by
    change (s::es.map dst)=(es.map src)++[s] at he
    rw [he]
    have hmid := List.perm_middle (a:=s) (l₁:=es.map src) (l₂:=[])
    rw [List.append_nil] at hmid
    exact hmid
  exact (List.Perm.cons_inv hp).symm

/-- Cut at an occurrence as the source of an arc, so the suffix
is nonempty. This is needed to make the removed cycle proper. -/
theorem split_source {src dst : E→V} {s t x : V} {es : List E}
    (h : Walk src dst s t es) (hx : x∈es.map src) :
    ∃ pre post, es=pre++post ∧ Walk src dst s x pre ∧
      Walk src dst x t post ∧ post≠[] := by
  induction h with
  | nil v=>simp at hx
  | cons e hw ih=>
    rcases List.mem_cons.mp hx with he|hm
    · subst x
      exact ⟨[],e::_,rfl,.nil _,.cons e hw,by simp⟩
    · obtain ⟨pre,post,he,hp,hpost,hn⟩ := ih hm
      exact ⟨e::pre,post,by simp [he],.cons e hp,hpost,hn⟩

/-- Repeated source labels decompose a walk into a proper closed
subwalk and a shorter residual walk with the same endpoints. -/
theorem repeated_source_split {src dst : E→V} (w : E→Int) {s t : V} {es : List E}
    (h : Walk src dst s t es) (hn : ¬(es.map src).Nodup) :
    ∃ x cycle rem, Walk src dst x x cycle ∧ Walk src dst s t rem ∧
      cycle⊆es ∧ rem⊆es ∧ cycle.length<es.length ∧ rem.length<es.length ∧
      walkWeight w es=walkWeight w cycle+walkWeight w rem := by
  classical
  induction h with
  | nil v=>simp at hn
  | @cons e t tail hw ih=>
    by_cases hm : src e∈tail.map src
    · obtain ⟨pre,post,he,hpre,hpost,hnpost⟩ := split_source hw hm
      refine ⟨src e,e::pre,post,.cons e hpre,hpost,?_,?_,?_,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (he ▸ List.mem_append_left post hx)
      · intro x hx
        exact List.mem_cons_of_mem _ (he ▸ List.mem_append_right pre hx)
      · have hlen : 0<post.length := List.length_pos_iff.mpr hnpost
        simp [he];omega
      · simp [he]
        omega
      · simp [he,walkWeight,List.sum_append,Int.add_assoc]
    · have hn' : ¬(tail.map src).Nodup := by
        intro hx
        exact hn (List.nodup_cons.mpr ⟨hm,hx⟩)
      obtain ⟨x,cycle,rem,hc,hr,hcs,hrs,hcl,hrl,he⟩ := ih hn'
      refine ⟨x,cycle,e::rem,hc,.cons e hr,?_,?_,?_,?_,?_⟩
      · exact fun x hx=>List.mem_cons_of_mem _ (hcs hx)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hrs hx)
      · simp;omega
      · simp;omega
      · simp only [walkWeight,List.map_cons,List.sum_cons] at he ⊢
        omega

theorem no_negative_closed_of_simple {src dst : E→V} (w : E→Int) (allowed : List E)
    (h : ∀ x es, Walk src dst x x es → es⊆allowed → (es.map src).Nodup → 0≤walkWeight w es) :
    ∀ x es, Walk src dst x x es → es⊆allowed → 0≤walkWeight w es := by
  classical
  have aux : ∀ n x es, es.length≤n → Walk src dst x x es → es⊆allowed → 0≤walkWeight w es := by
    intro n
    induction n with
    | zero=>
      intro x es hlen hw ha
      have hz : es=[] := List.length_eq_zero_iff.mp (by omega)
      subst es
      exact h _ _ hw ha (by simp)
    | succ n ih=>
      intro x es hlen hw ha
      by_cases hn : (es.map src).Nodup
      · exact h _ _ hw ha hn
      · obtain ⟨u,cycle,rem,hc,hr,hcs,hrs,hcl,hrl,he⟩ := repeated_source_split w hw hn
        have hc0 := ih u cycle (by omega) hc (hcs.trans ha)
        have hr0 := ih x rem (by omega) hr (hrs.trans ha)
        omega
  intro x es hw ha
  exact aux es.length x es (Nat.le_refl _) hw ha

#print axioms walk_visited_sources
#print axioms closed_sources_perm
#print axioms split_source
#print axioms repeated_source_split
#print axioms no_negative_closed_of_simple
end AssignmentPrices
