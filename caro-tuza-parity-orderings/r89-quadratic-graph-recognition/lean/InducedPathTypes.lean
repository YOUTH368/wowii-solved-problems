import ConnectedPaths
namespace NeighborhoodObstruction
variable {α : Type}

theorem notTwin_of_witness {A : α→α→Bool} {V : List α} {u v w : α}
    (hm : w∈V) (hu : w≠u) (hv : w≠v) (he : A u w≠A v w) :
    ¬ IsTwin A V u v := fun h => he (h w hm hu hv)

theorem induced_word_nodup (A : α→α→Bool) (xs : List α)
    (h : InducedWord A xs) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons u us ih =>
    cases us with
    | nil => simp
    | cons v vs =>
      exact List.nodup_cons.mpr ⟨h.1,ih h.2.2.2⟩

/-- A path on at least four vertices really has all its vertices in distinct
    twin classes, including its two ends. Witnesses are within the path. -/
theorem induced_word_separated (A : α→α→Bool) (hs : ∀ a b, A a b=A b a)
    (xs : List α) (h : InducedWord A xs) (hlen : 4≤xs.length) :
    xs.Pairwise (fun u v => ¬ IsTwin A xs u v) := by
  induction xs with
  | nil => simp at hlen
  | cons u us ih =>
    cases us with
    | nil => simp at hlen
    | cons v vs =>
      cases vs with
      | nil => simp at hlen
      | cons w ws =>
        cases ws with
        | nil => simp at hlen
        | cons z zs =>
          have hU : u∉v::w::z::zs := h.1
          have hUV : A u v=true := h.2.1
          have hUn : ∀ a∈w::z::zs, A u a=false := h.2.2.1
          have hV : InducedWord A (v::w::z::zs) := h.2.2.2
          have hVne : v∉w::z::zs := hV.1
          have hVW : A v w=true := hV.2.1
          have hVn : ∀ a∈z::zs, A v a=false := hV.2.2.1
          have hW : InducedWord A (w::z::zs) := hV.2.2.2
          have hWne : w∉z::zs := hW.1
          have hWZ : A w z=true := hW.2.1
          have hunv : u≠v := fun e => hU (e.symm ▸ List.mem_cons_self)
          have hunw : u≠w := fun e => hU (e.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have hunz : u≠z := fun e => hU (e.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have hvnw : v≠w := fun e => hVne (e.symm ▸ List.mem_cons_self)
          have hvnz : v≠z := fun e => hVne (e.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have hwnz : w≠z := fun e => hWne (e.symm ▸ List.mem_cons_self)
          apply List.pairwise_cons.mpr
          constructor
          · intro a ha
            rcases List.mem_cons.mp ha with he|hm
            · subst a
              apply notTwin_of_witness (w:=w)
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                (Ne.symm hunw) (Ne.symm hvnw)
              rw [hUn w List.mem_cons_self,hVW]
              decide
            · rcases List.mem_cons.mp hm with he|hm
              · subst a
                apply notTwin_of_witness (w:=z)
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                  (Ne.symm hunz) (Ne.symm hwnz)
                rw [hUn z (List.mem_cons_of_mem _ List.mem_cons_self),hWZ]
                decide
              · have hvna : v≠a := fun e => hVne (e.symm ▸ List.mem_cons_of_mem _ hm)
                apply notTwin_of_witness (w:=v) (List.mem_cons_of_mem _ List.mem_cons_self)
                  (Ne.symm hunv) hvna
                rw [hUV,hs a v,hVn a hm]
                decide
          · by_cases hz : zs=[]
            · subst zs
              apply List.pairwise_cons.mpr
              refine ⟨?_,?_⟩
              · intro a ha
                rcases List.mem_cons.mp ha with he|hm
                · subst a
                  apply notTwin_of_witness (w:=u) List.mem_cons_self hunv hunw
                  rw [hs v u,hUV,hs w u,hUn w List.mem_cons_self]
                  decide
                · have he : a=z := by simpa using hm
                  subst a
                  apply notTwin_of_witness (w:=u) List.mem_cons_self hunv hunz
                  rw [hs v u,hUV,hs z u,hUn z (List.mem_cons_of_mem _ List.mem_cons_self)]
                  decide
              · apply List.pairwise_cons.mpr
                refine ⟨?_,by simp⟩
                intro a ha
                have he : a=z := by simpa using ha
                subst a
                apply notTwin_of_witness (w:=v) (List.mem_cons_of_mem _ List.mem_cons_self)
                  hvnw hvnz
                rw [hs w v,hVW,hs z v,hVn z List.mem_cons_self]
                decide
            · have hpos : 0<zs.length := by
                by_cases h0 : zs.length=0
                · exact False.elim (hz (List.eq_nil_of_length_eq_zero h0))
                · omega
              have hh : 4≤(v::w::z::zs).length := by simp; omega
              have htail := ih hV hh
              exact htail.imp (fun ht => notTwin_mono (fun a ha => List.mem_cons_of_mem _ ha) ht)

theorem shortest_prefix {A : α→α→Bool} {V : List α} {u v : α} {xs : List α}
    (h : Shortest A V u v xs) (n : Nat) (hn : n≤xs.length) :
    ∃ w, Shortest A V u w (xs.take n) := by
  obtain ⟨w,hpre,hpost⟩ := h.1.split_take n hn
  refine ⟨w,hpre,?_⟩
  intro ys hy
  have hpath := hy.append hpost
  have hl := h.2 _ hpath
  simp only [List.length_append,List.length_take,List.length_drop,Nat.min_eq_left hn] at hl ⊢
  omega

/-- A long shortest path gives a bounded connected obstruction on exactly
    m vertices, all pairwise non-twin within the obstruction itself. -/
theorem long_path_obstruction (A : α→α→Bool) (V : List α)
    (hsym : ∀ a b, A a b=A b a) (m : Nat) (hm : 4≤m)
    (u v : α) (xs : List α) (h : Shortest A V u v xs) (hl : m≤xs.length+1) :
    ∃ W : List α, (∀ a∈W,a∈V) ∧ W.length=m ∧ Connected A W ∧
      W.Pairwise (fun u v => ¬ IsTwin A W u v) := by
  let n := m-1
  have hn : n≤xs.length := by omega
  obtain ⟨w,hpre⟩ := shortest_prefix h n hn
  let W := u::xs.take n
  have hLen : W.length=m := by
    simp only [W,List.length_cons,List.length_take,Nat.min_eq_left hn]
    omega
  refine ⟨W,hpre.1.vertices_mem,hLen,path_vertices_connected A V u w _ hsym hpre.1,?_⟩
  exact induced_word_separated A hsym W (shortest_induced hpre) (by rw [hLen]; exact hm)

#print axioms induced_word_nodup
#print axioms induced_word_separated
#print axioms shortest_prefix
#print axioms long_path_obstruction
end NeighborhoodObstruction
