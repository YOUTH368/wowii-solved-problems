import TwinRelation
namespace NeighborhoodObstruction
variable {α : Type}

/-- A finite graph path/walk, represented by its destination list.
Every actual vertex lies in the indicated induced vertex set. -/
inductive VPath (A : α→α→Bool) (V : List α) : α→α→List α→Prop where
  | nil (u : α) : u∈V → VPath A V u u []
  | cons (u v : α) {t : α} {xs : List α} :
      u∈V → A u v=true → VPath A V v t xs → VPath A V u t (v::xs)

theorem VPath.source_mem {A : α→α→Bool} {V : List α} {u v : α} {xs : List α}
    (h : VPath A V u v xs) : u∈V := by cases h <;> assumption

theorem VPath.target_mem {A : α→α→Bool} {V : List α} {u v : α} {xs : List α}
    (h : VPath A V u v xs) : v∈V := by induction h <;> assumption

theorem VPath.dest_mem {A : α→α→Bool} {V : List α} {u v : α} {xs : List α}
    (h : VPath A V u v xs) : ∀ w∈xs, w∈V := by
  induction h with
  | nil u hu => simp
  | cons u v hu he hw ih =>
    intro w hm
    rcases List.mem_cons.mp hm with e|hm
    · subst w
      exact hw.source_mem
    · exact ih w hm

theorem VPath.vertices_mem {A : α→α→Bool} {V : List α} {u v : α} {xs : List α}
    (h : VPath A V u v xs) : ∀ w∈u::xs, w∈V := by
  intro w hm
  rcases List.mem_cons.mp hm with e|hm
  · subst w
    exact h.source_mem
  · exact h.dest_mem w hm

theorem VPath.append {A : α→α→Bool} {V : List α} {u v w : α} {xs ys : List α}
    (h : VPath A V u v xs) (hy : VPath A V v w ys) :
    VPath A V u w (xs++ys) := by
  induction h with
  | nil u hu => exact hy
  | cons u v hu he hp ih => exact .cons u v hu he (ih hy)

theorem VPath.reverse_exists {A : α→α→Bool} {V : List α} {u v : α} {xs : List α}
    (h : VPath A V u v xs) (hs : ∀ a b, A a b=A b a) :
    ∃ ys, VPath A V v u ys ∧ ys.length=xs.length := by
  induction h with
  | nil u hu => exact ⟨[],.nil u hu,rfl⟩
  | cons u v hu he hp ih =>
    obtain ⟨ys,hy,hlen⟩ := ih
    have hEdge : VPath A V v u [u] := .cons v u hp.source_mem ((hs v u).trans he) (.nil u hu)
    exact ⟨ys++[u],hy.append hEdge,by simp [hlen]⟩

theorem VPath.mono {A : α→α→Bool} {V W : List α} {u v : α} {xs : List α}
    (h : VPath A V u v xs) (hsub : ∀ a∈V, a∈W) : VPath A W u v xs := by
  induction h with
  | nil u hu => exact .nil u (hsub u hu)
  | cons u v hu he hp ih => exact .cons u v (hsub u hu) he ih

theorem VPath.restrict {A : α→α→Bool} {V W : List α} {u v : α} {xs : List α}
    (h : VPath A V u v xs) (hW : ∀ a∈u::xs, a∈W) : VPath A W u v xs := by
  induction h with
  | nil u hu => exact .nil u (hW u List.mem_cons_self)
  | cons u v hu he hp ih =>
    exact .cons u v (hW u List.mem_cons_self) he
      (ih (fun a ha => hW a (List.mem_cons_of_mem _ ha)))

theorem VPath.split_destination {A : α→α→Bool} {V : List α} {u v w : α} {xs : List α}
    (h : VPath A V u v xs) (hm : w∈xs) :
    ∃ pre post, xs=pre++post ∧ pre≠[] ∧ VPath A V u w pre ∧ VPath A V w v post := by
  induction h with
  | nil u hu => contradiction
  | cons u v hu he hp ih =>
    rcases List.mem_cons.mp hm with heq|hm
    · subst w
      exact ⟨[v],_,rfl,List.cons_ne_nil _ _, .cons u v hu he (.nil v hp.source_mem),hp⟩
    · obtain ⟨pre,post,heq,hne,hpre,hpost⟩ := ih hm
      exact ⟨v::pre,post,by simp [heq],List.cons_ne_nil _ _,.cons u v hu he hpre,hpost⟩

theorem VPath.split_member {A : α→α→Bool} {V : List α} {u v w : α} {xs : List α}
    (h : VPath A V u v xs) (hm : w∈u::xs) :
    ∃ pre post, xs=pre++post ∧ VPath A V u w pre ∧ VPath A V w v post := by
  rcases List.mem_cons.mp hm with e|hm
  · subst w
    exact ⟨[],xs,rfl,.nil u h.source_mem,h⟩
  · obtain ⟨pre,post,he,_,hp,hq⟩ := h.split_destination hm
    exact ⟨pre,post,he,hp,hq⟩

theorem VPath.split_take {A : α→α→Bool} {V : List α} {u v : α} {xs : List α}
    (h : VPath A V u v xs) (n : Nat) (hn : n≤xs.length) :
    ∃ w, VPath A V u w (xs.take n) ∧ VPath A V w v (xs.drop n) := by
  induction h generalizing n with
  | nil u hu =>
    have h0 : n=0 := by simp at hn; exact hn
    subst n
    exact ⟨u,.nil u hu,.nil u hu⟩
  | cons u v hu he hp ih =>
    cases n with
    | zero => exact ⟨u,.nil u hu,.cons u v hu he hp⟩
    | succ n =>
      have hN : n≤_ := Nat.le_of_succ_le_succ hn
      obtain ⟨w,hp',hq⟩ := ih n hN
      exact ⟨w,.cons u v hu he hp',hq⟩

def Connected (A : α→α→Bool) (V : List α) : Prop :=
  ∀ u∈V, ∀ v∈V, ∃ xs, VPath A V u v xs

theorem connected_from_root (A : α→α→Bool) (W : List α) (s : α)
    (hsym : ∀ a b, A a b=A b a)
    (hReach : ∀ v∈W, ∃ xs, VPath A W s v xs) : Connected A W := by
  intro u hu v hv
  obtain ⟨xs,hx⟩ := hReach u hu
  obtain ⟨ys,hy⟩ := hReach v hv
  obtain ⟨rx,hr,_⟩ := hx.reverse_exists hsym
  exact ⟨rx++ys,hr.append hy⟩

theorem path_vertices_connected (A : α→α→Bool) (V : List α) (u v : α) (xs : List α)
    (hsym : ∀ a b, A a b=A b a) (h : VPath A V u v xs) :
    Connected A (u::xs) := by
  apply connected_from_root A (u::xs) u hsym
  intro w hw
  obtain ⟨pre,post,he,hpre,_⟩ := h.split_member hw
  exact ⟨pre,hpre.restrict (by
    intro a ha
    rw [he]
    rcases List.mem_cons.mp ha with h|h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h))⟩

def Shortest (A : α→α→Bool) (V : List α) (u v : α) (xs : List α) : Prop :=
  VPath A V u v xs ∧ ∀ ys, VPath A V u v ys → xs.length≤ys.length

theorem shortest_exists_aux (A : α→α→Bool) (V : List α) (u v : α)
    (n : Nat) (xs : List α) (h : VPath A V u v xs) (hn : xs.length≤n) :
    ∃ ys, Shortest A V u v ys ∧ ys.length≤xs.length := by
  classical
  induction n generalizing xs with
  | zero => exact ⟨xs,⟨h,fun ys _ => by omega⟩,Nat.le_refl _⟩
  | succ n ih =>
    by_cases he : ∃ ys, VPath A V u v ys ∧ ys.length<xs.length
    · obtain ⟨ys,hy,hl⟩ := he
      obtain ⟨zs,hz,hzlen⟩ := ih ys hy (by omega)
      exact ⟨zs,hz,by omega⟩
    · refine ⟨xs,⟨h,?_⟩,Nat.le_refl _⟩
      intro ys hy
      by_cases H : xs.length≤ys.length
      · exact H
      · exact False.elim (he ⟨ys,hy,by omega⟩)

theorem shortest_exists (A : α→α→Bool) (V : List α) (u v : α)
    (h : ∃ xs, VPath A V u v xs) : ∃ ys, Shortest A V u v ys := by
  obtain ⟨xs,hx⟩ := h
  obtain ⟨ys,hy,_⟩ := shortest_exists_aux A V u v xs.length xs hx (Nat.le_refl _)
  exact ⟨ys,hy⟩

theorem shortest_tail {A : α→α→Bool} {V : List α} {u v t : α} {xs : List α}
    (hu : u∈V) (he : A u v=true) (h : VPath A V v t xs)
    (hmin : ∀ ys, VPath A V u t ys → (v::xs).length≤ys.length) :
    Shortest A V v t xs := by
  refine ⟨h,?_⟩
  intro ys hy
  have hm := hmin (v::ys) (.cons u v hu he hy)
  simpa using hm

theorem shortest_head_fresh {A : α→α→Bool} {V : List α} {u v t : α} {xs : List α}
    (h : VPath A V v t xs)
    (hmin : ∀ ys, VPath A V u t ys → (v::xs).length≤ys.length) :
    u∉v::xs := by
  intro hm
  obtain ⟨pre,post,he,_,hp⟩ := h.split_member hm
  have hl := hmin post hp
  have hLen := congrArg List.length he
  simp only [List.length_append,List.length_cons] at hl hLen
  omega

theorem shortest_head_no_chord {A : α→α→Bool} {V : List α} {u v t : α} {xs : List α}
    (hu : u∈V) (h : VPath A V v t xs)
    (hmin : ∀ ys, VPath A V u t ys → (v::xs).length≤ys.length) :
    ∀ w∈xs, A u w=false := by
  intro w hm
  cases hA : A u w with
  | false => rfl
  | true =>
    obtain ⟨pre,post,he,hne,_,hp⟩ := h.split_destination hm
    have hpath : VPath A V u t (w::post) := .cons u w hu hA hp
    have hl := hmin _ hpath
    have hLen := congrArg List.length he
    have hPos : 0<pre.length := by
      cases pre with
      | nil => contradiction
      | cons a as => simp
    simp only [List.length_append,List.length_cons] at hl hLen
    omega

def InducedWord (A : α→α→Bool) : List α→Prop
  | [] => True
  | [_] => True
  | u::v::xs => u∉v::xs ∧ A u v=true ∧ (∀ w∈xs, A u w=false) ∧ InducedWord A (v::xs)

theorem shortest_induced {A : α→α→Bool} {V : List α} {u v : α} {xs : List α}
    (h : Shortest A V u v xs) : InducedWord A (u::xs) := by
  obtain ⟨hw,hmin⟩ := h
  induction hw with
  | nil u hu => trivial
  | cons u v hu he hpath ih =>
    have ht := shortest_tail hu he hpath hmin
    exact ⟨shortest_head_fresh hpath hmin,he,shortest_head_no_chord hu hpath hmin,ih ht.2⟩

#print axioms VPath.reverse_exists
#print axioms VPath.restrict
#print axioms VPath.split_destination
#print axioms VPath.split_member
#print axioms VPath.split_take
#print axioms connected_from_root
#print axioms path_vertices_connected
#print axioms shortest_exists
#print axioms shortest_tail
#print axioms shortest_head_fresh
#print axioms shortest_head_no_chord
#print axioms shortest_induced
end NeighborhoodObstruction
