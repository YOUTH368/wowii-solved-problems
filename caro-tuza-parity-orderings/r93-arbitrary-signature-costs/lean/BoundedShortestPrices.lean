/- SPDX-License-Identifier: MIT -/
import ShortestPrices
namespace AssignmentPrices
open DirectedEuler
variable {V E : Type}

/-- Every word over a fixed finite arc list of length at most n. -/
def boundedWords (allowed : List E) : Nat→List (List E)
  | 0=>[[]]
  | n+1=>[]::allowed.flatMap (fun e=>(boundedWords allowed n).map (e::·))

theorem boundedWords_complete (allowed : List E) (n : Nat) (xs : List E)
    (hs : xs⊆allowed) (hl : xs.length≤n) : xs∈boundedWords allowed n := by
  induction n generalizing xs with
  | zero =>
    have he : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp [boundedWords]
  | succ n ih =>
    cases xs with
    | nil=>simp [boundedWords]
    | cons e es=>
      have he : e∈allowed := hs List.mem_cons_self
      have hs' : es⊆allowed := fun _ h=>hs (List.mem_cons_of_mem _ h)
      have hl' : es.length≤n := by simp at hl;omega
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨es,ih es hs' hl',rfl⟩⟩)

theorem finite_min_witness {X : Type} (xs : List X) (P : X→Prop) (f : X→Int)
    (h : ∃ x∈xs,P x) :
    ∃ x∈xs,P x ∧ ∀ y∈xs,P y → f x≤f y := by
  classical
  induction xs with
  | nil=>simp at h
  | cons x xs ih=>
    by_cases he : ∃ y∈xs,P y
    · obtain ⟨y,hy,hPy,hmin⟩ := ih he
      by_cases hx : P x ∧ f x≤f y
      · refine ⟨x,List.mem_cons_self,hx.1,?_⟩
        intro z hz hP
        rcases List.mem_cons.mp hz with rfl|hm
        · exact Int.le_refl _
        · exact Int.le_trans hx.2 (hmin z hm hP)
      · refine ⟨y,List.mem_cons_of_mem _ hy,hPy,?_⟩
        intro z hz hP
        rcases List.mem_cons.mp hz with rfl|hm
        · by_cases hc : f y≤f z
          · exact hc
          · exact False.elim (hx ⟨hP,by omega⟩)
        · exact hmin z hm hP
    · obtain ⟨y,hy,hPy⟩ := h
      have hyx : y=x := by
        rcases List.mem_cons.mp hy with hi|hi
        · exact hi
        · exact False.elim (he ⟨y,hi,hPy⟩)
      subst y
      refine ⟨x,List.mem_cons_self,hPy,?_⟩
      intro z hz hP
      rcases List.mem_cons.mp hz with rfl|hm
      · exact Int.le_refl _
      · exact False.elim (he ⟨z,hm,hP⟩)

theorem simple_length_bound (dst : E→V) (states : List V) (hall : ∀ v,v∈states)
    (s : V) (xs : List E) (hn : (visited dst s xs).Nodup) :
    xs.length<states.length := by
  have h := hn.length_le_of_subset (fun v _=>hall v : visited dst s xs⊆states)
  simp [visited] at h
  omega

/-- On a finite directed graph with no negative closed allowed walk,
every reachable target has a minimum weight permitted walk which visits
each vertex at most once. The bound is in actual vertex count, independent
of the arc costs or their binary magnitude. -/
theorem minimum_walk_exists (src dst : E→V) (w : E→Int)
    (allowed : List E) (states : List V) (hall : ∀ v,v∈states)
    (hnc : ∀ x es, Walk src dst x x es → es⊆allowed → 0≤walkWeight w es)
    (s t : V) (hreach : ∃ es,Walk src dst s t es ∧ es⊆allowed) :
    ∃ es,Walk src dst s t es ∧ es⊆allowed ∧ (visited dst s es).Nodup ∧
      es.length<states.length ∧
      ∀ ys,Walk src dst s t ys → ys⊆allowed → walkWeight w es≤walkWeight w ys := by
  obtain ⟨walk,hw,ha⟩ := hreach
  obtain ⟨short,hshort,hsub,hn, _⟩ := reduce_walk w allowed hnc hw ha
  have hsa : short⊆allowed := hsub.subset.trans ha
  have hbound := simple_length_bound dst states hall s short hn
  let P := fun es=>Walk src dst s t es ∧ es⊆allowed
  obtain ⟨best,_,hb,hmin⟩ := finite_min_witness
    (boundedWords allowed states.length) P (walkWeight w)
    ⟨short,boundedWords_complete allowed states.length short hsa (by omega),hshort,hsa⟩
  obtain ⟨final,hf,hfs,hfN,hfle⟩ := reduce_walk w allowed hnc hb.1 hb.2
  refine ⟨final,hf,hfs.subset.trans hb.2,hfN,simple_length_bound dst states hall s final hfN,?_⟩
  intro ys hy hya
  obtain ⟨z,hz,hza,hzN,hzw⟩ := reduce_walk w allowed hnc hy hya
  have hzl := simple_length_bound dst states hall s z hzN
  have hza' : z⊆allowed := hza.subset.trans hya
  exact Int.le_trans hfle (Int.le_trans
    (hmin z (boundedWords_complete allowed states.length z hza' (by omega)) ⟨hz,hza'⟩) hzw)

/-- Actual feasible reduced-cost prices obtained as shortest path values.
All vertices must be reachable from the common source. No LP duality
theorem or unproved existence of prices is required under the
no-negative-closed-walk hypothesis. -/
theorem shortest_prices_exist (src dst : E→V) (w : E→Int)
    (allowed : List E) (states : List V) (hall : ∀ v,v∈states)
    (hnc : ∀ x es, Walk src dst x x es → es⊆allowed → 0≤walkWeight w es)
    (s : V) (hreach : ∀ t,∃ es,Walk src dst s t es ∧ es⊆allowed) :
    ∃ price : V→Int,
      (∀ e∈allowed,price (dst e)≤price (src e)+w e) ∧
      ∀ t,∃ es,Walk src dst s t es ∧ es⊆allowed ∧
        (visited dst s es).Nodup ∧ es.length<states.length ∧ price t=walkWeight w es := by
  have h := fun t=>minimum_walk_exists src dst w allowed states hall hnc s t (hreach t)
  let path : V→List E := fun t=>Classical.choose (h t)
  have hp t := Classical.choose_spec (h t)
  let price : V→Int := fun t=>walkWeight w (path t)
  refine ⟨price,?_,?_⟩
  · intro e he
    have hpath : Walk src dst s (dst e) (path (src e)++[e]) :=
      (hp (src e)).1.append (.cons e (.nil _))
    have hsub : path (src e)++[e]⊆allowed := by
      intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · exact (hp (src e)).2.1 hf
      · have hf' : f=e := by simpa using hf
        exact hf' ▸ he
    have hmin := (hp (dst e)).2.2.2.2 _ hpath hsub
    change price (dst e)≤walkWeight w (path (src e)++[e]) at hmin
    rw [walkWeight_append] at hmin
    simpa [price,walkWeight] using hmin
  · intro t
    exact ⟨path t,(hp t).1,(hp t).2.1,(hp t).2.2.1,(hp t).2.2.2.1,rfl⟩

#print axioms boundedWords_complete
#print axioms finite_min_witness
#print axioms simple_length_bound
#print axioms minimum_walk_exists
#print axioms shortest_prices_exist
end AssignmentPrices
