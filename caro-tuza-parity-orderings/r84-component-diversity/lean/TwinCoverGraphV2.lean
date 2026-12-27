import Lean
namespace TwinCoverGraph

inductive Vertex where
  | cover (v : Nat)
  | outside (component label : Nat)
deriving DecidableEq, BEq

def inClique (j : Nat) : Vertex → Bool
  | .cover _ => false
  | .outside c _ => c == j

def isCover : Vertex → Bool
  | .cover _ => true
  | .outside _ _ => false

def outsideToCover (A : Nat → Nat → Bool) (j : Nat) : Vertex → Bool
  | .cover v => A j v
  | .outside _ _ => false

def adjacency (A B : Nat → Nat → Bool) : Vertex → Vertex → Bool
  | .cover u, .cover v => B u v
  | .cover u, .outside c _ => A c u
  | .outside c _, .cover v => A c v
  | .outside c u, .outside d v => (c == d) && !(u == v)

theorem outside_count (A B : Nat → Nat → Bool) (j v : Nat)
    (xs : List Vertex) (h : Vertex.outside j v ∉ xs) :
    xs.countP (adjacency A B (.outside j v)) =
    xs.countP (inClique j) + xs.countP (outsideToCover A j) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht : Vertex.outside j v ∉ xs := by
      intro hin; exact h (List.mem_cons_of_mem _ hin)
    have hh : Vertex.outside j v ≠ x := by
      intro he; exact h (he ▸ List.mem_cons_self)
    have he := ih ht
    cases x with
    | cover w =>
      cases hAw : A j w <;> simp [adjacency, inClique, outsideToCover, hAw, he]
      <;> omega
    | outside c w =>
      by_cases hc : c=j
      · subst c
        have hv : v ≠ w := by
          intro hw; subst w; exact hh rfl
        have hne : (v == w)=false := by simp [hv]
        simp [adjacency, inClique, outsideToCover, hne, he] <;> omega
      · have hn1 : (j==c)=false := by simp [Ne.symm hc]
        have hn2 : (c==j)=false := by simp [hc]
        simp [adjacency, inClique, outsideToCover, hn1, hn2, he]

theorem countP_filter_preserve {α : Type} (p q : α → Bool)
  (h : ∀ x, p x = true → q x = true) (xs : List α) :
    (xs.filter q).countP p = xs.countP p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x
    · simp [hp,hq,ih]
    · simp [hp,hq,ih]
    · have hh := h x hp
      rw [hq] at hh
      contradiction
    · simp [hp,hq,ih]

theorem cover_filter_preserves (A : Nat → Nat → Bool) (j : Nat) (xs : List Vertex) :
    (xs.filter isCover).countP (outsideToCover A j) = xs.countP (outsideToCover A j) := by
  apply countP_filter_preserve
  intro x h
  cases x <;> simp_all [outsideToCover, isCover]

theorem clique_filter_rank (j : Nat) (xs : List Vertex) :
    (xs.filter (inClique j)).length = xs.countP (inClique j) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hc : inClique j x <;> simp [hc, ih]

theorem interleave_outside_invariant (A B : Nat → Nat → Bool) (j v : Nat)
  (xs ys : List Vertex)
  (hx : Vertex.outside j v ∉ xs) (hy : Vertex.outside j v ∉ ys)
  (hc : xs.filter (inClique j) = ys.filter (inClique j))
  (hs : xs.filter isCover = ys.filter isCover) :
    xs.countP (adjacency A B (.outside j v)) =
    ys.countP (adjacency A B (.outside j v)) := by
  rw [outside_count A B j v xs hx, outside_count A B j v ys hy]
  rw [← clique_filter_rank j xs, ← clique_filter_rank j ys, hc]
  rw [← cover_filter_preserves A j xs, ← cover_filter_preserves A j ys, hs]

def outsideGroup (g : Nat × List Nat) : List Vertex :=
  g.2.map (Vertex.outside g.1)
def groupContribution (A : Nat → Nat → Bool) (u : Nat) (g : Nat × List Nat) : Nat :=
  if A g.1 u then g.2.length else 0
theorem group_count (A B : Nat → Nat → Bool) (u : Nat) (g : Nat × List Nat) :
    (outsideGroup g).countP (adjacency A B (.cover u)) = groupContribution A u g := by
  rcases g with ⟨j,vs⟩
  simp only [outsideGroup, List.countP_map, Function.comp_def, adjacency, groupContribution]
  induction vs with
  | nil => simp
  | cons x xs ih =>
    cases h : A j u <;> simp_all

theorem cover_count (A B : Nat → Nat → Bool) (u : Nat)
    (xs : List Vertex) (vs : List Nat) (groups : List (Nat × List Nat))
    (hp : xs.Perm (vs.map Vertex.cover ++ groups.flatMap outsideGroup)) :
    xs.countP (adjacency A B (.cover u)) =
      vs.countP (B u) + (groups.map (groupContribution A u)).sum := by
  rw [hp.countP_eq, List.countP_append, List.countP_map, List.countP_flatMap]
  have h : (adjacency A B (.cover u) ∘ Vertex.cover) = B u := by
    funext x; rfl
  rw [h]
  congr 1
  clear hp
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, group_count]
    rw [ih]

theorem actual_rank_gap (A B : Nat → Nat → Bool) (j v : Nat) (xs : List Vertex)
    (hx : Vertex.outside j v ∉ xs)
    (r b : Nat)
    (hr : (xs.filter (inClique j)).length = r)
    (hb : (xs.filter isCover).countP (outsideToCover A j) = b) :
    xs.countP (adjacency A B (.outside j v)) = r+b := by
  rw [outside_count A B j v xs hx, ← clique_filter_rank, hr, ← cover_filter_preserves A j xs, hb]

theorem actual_rank_and_suffix (A B : Nat → Nat → Bool) (j v : Nat)
    (xs ys : List Vertex)
    (hx : Vertex.outside j v ∉ xs) (hy : Vertex.outside j v ∉ ys)
    (m b c r : Nat)
    (hm : (xs ++ Vertex.outside j v :: ys).countP (inClique j) = m)
    (hr : xs.countP (inClique j) = r)
    (hb : xs.countP (outsideToCover A j) = b)
    (hc : ys.countP (outsideToCover A j) = c) :
    xs.countP (adjacency A B (.outside j v)) = r+b ∧
    ys.countP (adjacency A B (.outside j v)) = m-1-r+c := by
  constructor
  · rw [outside_count A B j v xs hx,hr,hb]
  · rw [outside_count A B j v ys hy,hc]
    simp [inClique] at hm
    omega

def splitSizes {α : Type} : List Nat → List α → List (List α)
  | [], _ => []
  | k::ks, xs => xs.take k :: splitSizes ks (xs.drop k)

theorem splitSizes_flatten {α : Type} (ks : List Nat) (xs : List α)
    (h : ks.sum = xs.length) :
    (splitSizes ks xs).flatten = xs := by
  induction ks generalizing xs with
  | nil =>
    cases xs <;> simp_all [splitSizes]
  | cons k ks ih =>
    simp only [List.sum_cons] at h
    have hdrop : ks.sum = (xs.drop k).length := by
      simp
      omega
    simp only [splitSizes,List.flatten_cons,ih _ hdrop]
    exact List.take_append_drop k xs

theorem splitSizes_lengths {α : Type} (ks : List Nat) (xs : List α)
    (h : ks.sum = xs.length) :
    (splitSizes ks xs).map List.length = ks := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.sum_cons] at h
    have hk : k ≤ xs.length := by omega
    have hdrop : ks.sum = (xs.drop k).length := by
      simp
      omega
    simp [splitSizes, ih _ hdrop, Nat.min_eq_left hk]

def scheduled : List Nat → List (List Vertex) → List Vertex
  | [], gs => gs.flatten
  | c::cs, [] => (c::cs).map Vertex.cover
  | c::cs, g::gs => g ++ Vertex.cover c :: scheduled cs gs

theorem scheduled_perm (cs : List Nat) (gs : List (List Vertex)) :
    (scheduled cs gs).Perm (cs.map Vertex.cover ++ gs.flatten) := by
  induction cs generalizing gs with
  | nil => simp [scheduled]
  | cons c cs ih =>
    cases gs with
    | nil => simp [scheduled]
    | cons g gs =>
      simp only [scheduled,List.map_cons,List.flatten_cons,List.cons_append]
      apply List.Perm.trans List.perm_middle
      apply List.Perm.cons
      apply List.Perm.trans ((ih gs).append_left g)
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right gs.flatten

theorem scheduled_clique (j : Nat) (cs : List Nat) (gs : List (List Vertex)) :
    (scheduled cs gs).filter (inClique j) = (gs.map (List.filter (inClique j))).flatten := by
  induction cs generalizing gs with
  | nil => simp [scheduled, List.filter_flatten]
  | cons c cs ih =>
    cases gs with
    | nil =>
      simp [scheduled,List.filter_map,Function.comp_def,inClique]
    | cons g gs =>
      simp [scheduled,inClique,ih]

theorem scheduled_covers (cs : List Nat) (gs : List (List Vertex))
    (h : ∀ g ∈ gs, g.filter isCover = []) :
    (scheduled cs gs).filter isCover = cs.map Vertex.cover := by
  induction cs generalizing gs with
  | nil =>
    simp only [scheduled,List.filter_flatten,List.map_nil]
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      simp [h g (List.mem_cons_self), ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
  | cons c cs ih =>
    cases gs with
    | nil => simp [scheduled,isCover]
    | cons g gs =>
      rw [scheduled,List.filter_append,h g List.mem_cons_self,List.nil_append]
      simp only [List.filter_cons, isCover, List.map_cons, if_true]
      rw [ih gs (fun a ha => h a (List.mem_cons_of_mem _ ha))]

def mergeGaps {α : Type} : List (List α) → List (List α) → List (List α)
  | [], ys => ys
  | xs, [] => xs
  | x::xs,y::ys => (x++y)::mergeGaps xs ys

theorem mergeGaps_length {α : Type} (xs ys : List (List α))
    (h : xs.length = ys.length) : (mergeGaps xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [mergeGaps]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [mergeGaps, ih ys h]

theorem mergeGaps_projection_left {α : Type} (p : α → Bool)
    (xs ys : List (List α)) (hlen : xs.length = ys.length)
    (hy : ∀ y ∈ ys, y.filter p = []) :
    (mergeGaps xs ys).map (List.filter p) = xs.map (List.filter p) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [mergeGaps]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp [mergeGaps,hy y (List.mem_cons_self),
        ih ys hlen (fun a ha => hy a (List.mem_cons_of_mem _ ha))]

theorem mergeGaps_projection_right {α : Type} (p : α → Bool)
    (xs ys : List (List α)) (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, x.filter p = []) :
    (mergeGaps xs ys).map (List.filter p) = ys.map (List.filter p) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [mergeGaps]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp [mergeGaps,hx x (List.mem_cons_self),
        ih ys hlen (fun a ha => hx a (List.mem_cons_of_mem _ ha))]

theorem mergeGaps_perm {α : Type} (xs ys : List (List α)) :
    (mergeGaps xs ys).flatten.Perm (xs.flatten ++ ys.flatten) := by
  induction xs generalizing ys with
  | nil => simp [mergeGaps]
  | cons x xs ih =>
    cases ys with
    | nil => simp [mergeGaps]
    | cons y ys =>
      simp only [mergeGaps, List.flatten_cons]
      apply List.Perm.trans ((ih ys).append_left (x++y))
      simp only [List.append_assoc]
      apply List.Perm.append_left
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right ys.flatten

def mergeAll {α : Type} (k : Nat) : List (List (List α)) → List (List α)
  | [] => List.replicate k []
  | x::xs => mergeGaps x (mergeAll k xs)

theorem mergeAll_length {α : Type} (k : Nat) (rows : List (List (List α)))
    (h : ∀ row ∈ rows, row.length = k) : (mergeAll k rows).length = k := by
  induction rows with
  | nil => simp [mergeAll]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [mergeAll, mergeGaps_length _ _ (hx.trans ht.symm),hx]

theorem mergeAll_perm {α : Type} (k : Nat) (rows : List (List (List α))) :
    (mergeAll k rows).flatten.Perm (rows.map List.flatten).flatten := by
  induction rows with
  | nil => simp [mergeAll]
  | cons x xs ih =>
    rw [mergeAll,List.map_cons,List.flatten_cons]
    exact (mergeGaps_perm _ _).trans (ih.append_left x.flatten)

theorem mergeGaps_empty_projection {α : Type} (p : α → Bool)
  (xs ys : List (List α))
  (hx : ∀ g ∈ xs, g.filter p = [])
  (hy : ∀ g ∈ ys, g.filter p = []) :
    ∀ g ∈ mergeGaps xs ys, g.filter p = [] := by
  induction xs generalizing ys with
  | nil => exact hy
  | cons x xs ih =>
    cases ys with
    | nil => exact hx
    | cons y ys =>
      intro g hg
      simp only [mergeGaps,List.mem_cons] at hg
      rcases hg with he|he
      · subst g
        simp [hx x List.mem_cons_self,hy y List.mem_cons_self]
      · exact ih ys (fun a ha => hx a (List.mem_cons_of_mem _ ha))
          (fun a ha => hy a (List.mem_cons_of_mem _ ha)) g he

theorem mergeAll_empty_projection {α : Type} (p : α → Bool) (k : Nat)
    (rows : List (List (List α)))
    (h : ∀ row ∈ rows, ∀ g ∈ row, g.filter p = []) :
    ∀ g ∈ mergeAll k rows, g.filter p = [] := by
  induction rows with
  | nil => simp [mergeAll]
  | cons x xs ih =>
    exact mergeGaps_empty_projection p _ _ (h x List.mem_cons_self)
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem mergeAll_selected_projection {α : Type} (p : α → Bool) (k : Nat)
    (left right : List (List (List α))) (row : List (List α))
    (h : ∀ r ∈ left ++ row::right, r.length = k)
    (hz : ∀ r ∈ left ++ right, ∀ g ∈ r, g.filter p = []) :
    (mergeAll k (left ++ row::right)).map (List.filter p) =
      row.map (List.filter p) := by
  induction left with
  | nil =>
    simp only [List.nil_append] at h hz ⊢
    rw [mergeAll]
    apply mergeGaps_projection_left
    · exact (h row List.mem_cons_self).trans
        (mergeAll_length k right (fun r hr => h r (List.mem_cons_of_mem _ hr))).symm
    · exact mergeAll_empty_projection p k right hz
  | cons a left ih =>
    simp only [List.cons_append] at h hz ⊢
    rw [mergeAll, mergeGaps_projection_right]
    · exact ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
        (fun r hr => hz r (List.mem_cons_of_mem _ hr))
    · exact (h a List.mem_cons_self).trans
        (mergeAll_length k _ (fun r hr => h r (List.mem_cons_of_mem _ hr))).symm
    · exact hz a List.mem_cons_self

theorem assembled_witness (cs : List Nat) (rows : List (List (List Vertex)))
    (h : ∀ row ∈ rows, ∀ g ∈ row, g.filter isCover = []) :
    let gs := mergeAll (cs.length+1) rows
    (scheduled cs gs).Perm (cs.map Vertex.cover ++ (rows.map List.flatten).flatten) ∧
    (scheduled cs gs).filter isCover = cs.map Vertex.cover := by
  dsimp
  constructor
  · exact (scheduled_perm cs (mergeAll (cs.length+1) rows)).trans ((mergeAll_perm (cs.length+1) rows).append_left (cs.map Vertex.cover))
  · exact scheduled_covers cs (mergeAll (cs.length+1) rows) (mergeAll_empty_projection isCover (cs.length+1) rows h)

theorem assembled_clique_exact (cs : List Nat) (j : Nat)
    (left right : List (List (List Vertex))) (row : List (List Vertex))
    (hlen : ∀ r ∈ left ++ row::right, r.length = cs.length+1)
    (hz : ∀ r ∈ left ++ right, ∀ g ∈ r, g.filter (inClique j) = [])
    (hrow : row.map (List.filter (inClique j)) = row) :
    let gs := mergeAll (cs.length+1) (left ++ row::right)
    gs.map (List.filter (inClique j)) = row ∧
    (scheduled cs gs).filter (inClique j) = row.flatten := by
  dsimp
  have hh := (mergeAll_selected_projection (inClique j) (cs.length+1) left right row hlen hz).trans hrow
  exact ⟨hh,by rw [scheduled_clique,hh]⟩

#print axioms assembled_witness
#print axioms assembled_clique_exact
#print axioms mergeAll_length
#print axioms mergeAll_perm
#print axioms mergeGaps_empty_projection
#print axioms mergeAll_empty_projection
#print axioms mergeAll_selected_projection
#print axioms mergeGaps_perm
#print axioms mergeGaps_projection_left
#print axioms mergeGaps_projection_right
#print axioms mergeGaps_length
#print axioms scheduled_perm
#print axioms scheduled_clique
#print axioms scheduled_covers
#print axioms splitSizes_flatten
#print axioms splitSizes_lengths
#print axioms actual_rank_and_suffix
#print axioms cover_count
#print axioms group_count
#print axioms actual_rank_gap
#print axioms outside_count
#print axioms countP_filter_preserve
#print axioms cover_filter_preserves
#print axioms clique_filter_rank
#print axioms interleave_outside_invariant
end TwinCoverGraph


