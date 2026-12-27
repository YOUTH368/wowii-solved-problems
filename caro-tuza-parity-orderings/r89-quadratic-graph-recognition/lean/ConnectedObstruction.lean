import InducedPathTypes
import LinearTwinAnchors
namespace NeighborhoodObstruction
variable {α : Type}

theorem VPath.target_in_vertices {A : α→α→Bool} {V : List α} {u v : α} {xs : List α}
    (h : VPath A V u v xs) : v∈u::xs := by
  induction h with
  | nil u hu => exact List.mem_cons_self
  | cons u v hu he hp ih => exact List.mem_cons_of_mem _ ih

/-- Connect a specified anchor list to root s using available paths of length
at most b. The union is represented by a list of length at most 1+|anchors|b;
duplicates are harmless and do not increase this bound. -/
theorem connect_anchors_at_root (A : α→α→Bool) (V : List α) (s : α)
    (hs : s∈V) (b : Nat) (anchors : List α)
    (hshort : ∀ v∈anchors, ∃ xs, VPath A V s v xs ∧ xs.length≤b) :
    ∃ W : List α, s∈W ∧ anchors⊆W ∧ W⊆V ∧ W.length≤1+anchors.length*b ∧
      ∀ v∈W, ∃ xs, VPath A W s v xs := by
  induction anchors with
  | nil =>
    refine ⟨[s],List.mem_cons_self,by simp,?_,by simp,?_⟩
    · intro a ha
      have he : a=s := by simpa using ha
      subst a
      exact hs
    · intro v hv
      have he : v=s := by simpa using hv
      subst v
      exact ⟨[],.nil s List.mem_cons_self⟩
  | cons a as ih =>
    obtain ⟨xs,hpath,hLen⟩ := hshort a List.mem_cons_self
    obtain ⟨W,hSW,hAW,hWV,hWLen,hReach⟩ := ih
      (fun v hv => hshort v (List.mem_cons_of_mem _ hv))
    let U := W++xs
    have hU : s∈U := List.mem_append_left _ hSW
    have hxa : a∈U := by
      rcases List.mem_cons.mp hpath.target_in_vertices with he|hm
      · subst a; exact hU
      · exact List.mem_append_right _ hm
    refine ⟨U,hU,?_,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with he|hm
      · subst z; exact hxa
      · exact List.mem_append_left _ (hAW hm)
    · intro z hz
      rcases List.mem_append.mp hz with hm|hm
      · exact hWV hm
      · exact hpath.dest_mem z hm
    · simp only [U,List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · intro v hv
      rcases List.mem_append.mp hv with hW|hxs
      · obtain ⟨ys,hy⟩ := hReach v hW
        exact ⟨ys,hy.mono (fun z hz=>List.mem_append_left _ hz)⟩
      · obtain ⟨pre,post,hEq,_,hpre,_⟩ := hpath.split_destination hxs
        refine ⟨pre,hpre.restrict ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with he|hm
        · subst z; exact hU
        · exact List.mem_append_right _ (hEq.symm ▸ List.mem_append_left _ hm)

theorem connect_anchors_bounded (A : α→α→Bool) (V U : List α)
    (hsym : ∀ a b, A a b=A b a) (hU : U⊆V) (hne : U≠[]) (b : Nat)
    (hshort : ∀ u∈V, ∀ v∈V, ∃ xs,VPath A V u v xs ∧ xs.length≤b) :
    ∃ W : List α, U⊆W ∧ W⊆V ∧ W.length≤1+(U.length-1)*b ∧ Connected A W := by
  cases U with
  | nil => contradiction
  | cons s as =>
    have hs := hU List.mem_cons_self
    obtain ⟨W,hSW,hAW,hWV,hLen,hReach⟩ := connect_anchors_at_root A V s hs b as
      (fun v hv => hshort s hs v (hU (List.mem_cons_of_mem _ hv)))
    refine ⟨W,?_,hWV,by simpa using hLen,connected_from_root A W s hsym hReach⟩
    intro v hv
    rcases List.mem_cons.mp hv with he|hm
    · subst v; exact hSW
    · exact hAW hm

/-- Pairwise ordered non-twins imply separation of every two distinct
representative vertices, since twinhood is symmetric. -/
theorem pairwise_separated (A : α→α→Bool) (W R : List α)
    (h : R.Pairwise (fun u v=>¬IsTwin A W u v)) :
    LinearTwinAnchors.Separated A W R := by
  induction R with
  | nil => simp [LinearTwinAnchors.Separated]
  | cons r rs ih =>
    obtain ⟨hR,ht⟩ := List.pairwise_cons.mp h
    intro u hu v hv hne htwin
    rcases List.mem_cons.mp hu with he|hu <;> rcases List.mem_cons.mp hv with he'|hv
    · exact hne (he.trans he'.symm)
    · subst u
      exact hR v hv htwin
    · subst v
      exact hR u hu (twin_symm htwin)
    · exact ih ht u hu v hv hne htwin

def obstructionBound (t : Nat) : Nat := max (t+3) (1+2*t*(t+1))

/-- Actual connected graph obstruction: t+1 distinct neighborhood types
imply a connected induced subset on at most the displayed quadratic bound,
with >t pairwise non-twin representatives distinguished within that subset.
No pre-assumed small obstruction or diameter hypothesis. -/
theorem quadratic_connected_obstruction [DecidableEq α]
    (A : α→α→Bool) (hsym : ∀ a b, A a b=A b a) (V : List α)
    (hc : Connected A V) (R : List α) (t : Nat) (ht : 1≤t)
    (hr : R.length=t+1) (hn : R.Nodup) (hRV : R⊆V)
    (hsep : LinearTwinAnchors.Separated A V R) :
    ∃ W R' : List α, W⊆V ∧ Connected A W ∧ R'⊆W ∧ R'.Nodup ∧
      t<R'.length ∧ LinearTwinAnchors.Separated A W R' ∧ W.length≤obstructionBound t := by
  classical
  by_cases hlong : ∃ u v xs, Shortest A V u v xs ∧ t+2≤xs.length
  · obtain ⟨u,v,xs,hp,hl⟩ := hlong
    obtain ⟨W,hWV,hLen,hconn,hsep'⟩ := long_path_obstruction A V hsym (t+3) (by omega)
      u v xs hp (by omega)
    have hN : W.Nodup := by
      apply List.nodup_iff_pairwise_ne.mpr
      apply hsep'.imp
      intro a b hn he
      subst b
      exact hn (twin_refl A W a)
    refine ⟨W,W,hWV,hconn,List.Subset.refl _,hN,by omega,pairwise_separated A W W hsep',?_⟩
    rw [hLen,obstructionBound]
    exact Nat.le_max_left _ _
  · have hshort : ∀ u∈V, ∀ v∈V, ∃ xs,VPath A V u v xs ∧ xs.length≤t+1 := by
      intro u hu v hv
      obtain ⟨xs,hx⟩ := shortest_exists A V u v (hc u hu v hv)
      have hb : xs.length≤t+1 := by
        by_cases h : xs.length≤t+1
        · exact h
        · exact False.elim (hlong ⟨u,v,xs,hx,by omega⟩)
      exact ⟨xs,hx.1,hb⟩
    obtain ⟨U,hRU,hUV,hSU,hUlen⟩ := LinearTwinAnchors.quadratic_obstruction_anchors A hsym V R t hr hn hRV hsep
    have hUne : U≠[] := by
      intro he
      have hRempty : R=[] := by
        cases R with
        | nil => rfl
        | cons r rs =>
          have hm := hRU (List.mem_cons_self (a:=r) (l:=rs))
          rw [he] at hm
          contradiction
      rw [hRempty] at hr
      simp at hr
    obtain ⟨W,hUW,hWV,hWL,hconn⟩ := connect_anchors_bounded A V U hsym hUV hUne (t+1) hshort
    have hRW : R⊆W := fun z hz => hUW (hRU hz)
    have hS := LinearTwinAnchors.separated_mono A hUW hSU
    have hmul := Nat.mul_le_mul_right (t+1) (show U.length-1≤2*t by omega)
    have hbound : W.length≤1+2*t*(t+1) := by omega
    exact ⟨W,R,hWV,hconn,hRW,hn,by omega,hS,
      Nat.le_trans hbound (Nat.le_max_right _ _)⟩

#print axioms VPath.target_in_vertices
#print axioms connect_anchors_at_root
#print axioms connect_anchors_bounded
#print axioms pairwise_separated
#print axioms quadratic_connected_obstruction
end NeighborhoodObstruction
