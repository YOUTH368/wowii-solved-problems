/- SPDX-License-Identifier: MIT -/
import Std

namespace LinearTwinAnchors

/-- Twins in an induced vertex list; equality is allowed. -/
def Twin {α : Type} (A : α → α → Bool) (W : List α) (u v : α) : Prop :=
  ∀ w ∈ W, w ≠ u → w ≠ v → A u w = A v w

theorem twin_symm {α : Type} (A : α → α → Bool) (W : List α) {u v : α}
    (h : Twin A W u v) : Twin A W v u := by
  intro w hw hv hu
  exact (h w hw hu hv).symm

theorem twin_trans {α : Type} [DecidableEq α] (A : α → α → Bool)
    (sym : ∀ u v, A u v = A v u) (W : List α) {u v z : α}
    (hu : u ∈ W) (_hv : v ∈ W) (hz : z ∈ W)
    (h1 : Twin A W u v) (h2 : Twin A W v z) : Twin A W u z := by
  intro w hw hwu hwz
  by_cases huw : u = v
  · subst u
    exact h2 w hw hwu hwz
  by_cases hvz : v = z
  · subst z
    exact h1 w hw hwu hwz
  by_cases huz : u = z
  · subst z
    rfl
  by_cases hwv : w = v
  · subst w
    calc
      A u v = A v u := sym _ _
      _ = A z u := h2 u hu huw huz
      _ = A u z := sym _ _
      _ = A v z := h1 z hz (Ne.symm huz) (Ne.symm hvz)
      _ = A z v := sym _ _
  · exact (h1 w hw hwu hwv).trans (h2 w hw hwv hwz)

def Separated {α : Type} (A : α → α → Bool) (W R : List α) : Prop :=
  ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ¬ Twin A W u v

theorem twin_of_subset {α : Type} (A : α → α → Bool) {W V : List α}
    (hWV : W ⊆ V) {u v : α} (h : Twin A V u v) : Twin A W u v := by
  intro w hw hu hv
  exact h w (hWV hw) hu hv

theorem separated_mono {α : Type} (A : α → α → Bool) {W V R : List α}
    (hWV : W ⊆ V) (h : Separated A W R) : Separated A V R := by
  intro u hu v hv hne he
  exact h u hu v hv hne (twin_of_subset A hWV he)

/-- Only one old representative can still be a twin of a new one. -/
theorem unique_old_twin {α : Type} [DecidableEq α] (A : α → α → Bool)
    (sym : ∀ u v, A u v = A v u) (W R : List α) (x r y : α)
    (hRW : R ⊆ W) (hx : x ∈ W) (hr : r ∈ R) (hy : y ∈ R)
    (hsep : Separated A W R) (hxr : Twin A W x r) (hxy : Twin A W x y) : r = y := by
  by_cases he : r = y
  · exact he
  · exfalso
    exact hsep r hr y hy he (twin_trans A sym W (hRW hr) hx (hRW hy) (twin_symm A W hxr) hxy)

/-- A linear number of auxiliary vertices suffices to maintain pairwise
non-twin representatives. Start from any anchor list containing the representatives.
At every insertion, at most one old twin class needs to be split. -/
theorem linear_anchors {α : Type} [DecidableEq α] (A : α → α → Bool)
    (sym : ∀ u v, A u v = A v u) (V R W : List α)
    (hrnd : R.Nodup) (hRW : R ⊆ W) (hWV : W ⊆ V)
    (hsep : Separated A V R) :
    ∃ U : List α, W ⊆ U ∧ U ⊆ V ∧ Separated A U R ∧
      U.length ≤ W.length + (R.length - 1) := by
  classical
  induction R with
  | nil =>
    exact ⟨W,List.Subset.refl W,hWV,by simp [Separated],by simp⟩
  | cons x R ih =>
    have htail : R ⊆ W := fun _ hm => hRW (List.mem_cons_of_mem _ hm)
    have hx : x ∈ W := hRW (List.mem_cons_self ..)
    have hn := List.nodup_cons.mp hrnd
    have htailsep : Separated A V R := by
      intro u hu v hv hne
      exact hsep u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) hne
    obtain ⟨U,hWU,hUV,hU,hsize⟩ := ih hn.2 htail htailsep
    have hrU : R ⊆ U := fun _ hm => hWU (htail hm)
    have hxU : x ∈ U := hWU hx
    by_cases he : ∃ r ∈ R, Twin A U x r
    · obtain ⟨r,hr,hxr⟩ := he
      have hxn : x ≠ r := fun eq => hn.1 (eq ▸ hr)
      have hnr := hsep x (List.mem_cons_self ..) r (List.mem_cons_of_mem _ hr) hxn
      have hwit : ∃ w ∈ V, w ≠ x ∧ w ≠ r ∧ A x w ≠ A r w := by
        by_cases nh : ∃ w ∈ V, w ≠ x ∧ w ≠ r ∧ A x w ≠ A r w
        · exact nh
        · exfalso
          apply hnr
          intro w hw hwx hwr
          by_cases heq : A x w = A r w
          · exact heq
          · exact False.elim (nh ⟨w,hw,hwx,hwr,heq⟩)
      obtain ⟨w,hw,hwx,hwr,hd⟩ := hwit
      have hsub : U ⊆ w :: U := fun _ hm => List.mem_cons_of_mem _ hm
      refine ⟨w::U,fun _ hm => hsub (hWU hm),?_,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with hz|hz
        · subst z; exact hw
        · exact hUV hz
      · have hnew : ∀ y ∈ R, ¬ Twin A (w::U) x y := by
          intro y hy hxy
          have hxyU := twin_of_subset A hsub hxy
          have hry := unique_old_twin A sym U R x r y hrU hxU hr hy hU hxr hxyU
          subst y
          exact hd (hxy w (List.mem_cons_self ..) hwx hwr)
        intro u hu v hv hne ht
        rcases List.mem_cons.mp hu with hu|hu <;> rcases List.mem_cons.mp hv with hv|hv
        · exact hne (hu.trans hv.symm)
        · subst u; exact hnew v hv ht
        · subst v; exact hnew u hu (twin_symm A _ ht)
        · exact (separated_mono A hsub hU) u hu v hv hne ht
      · have hp : 0 < R.length := List.length_pos_of_mem hr
        simp only [List.length_cons]
        omega
    · refine ⟨U,hWU,hUV,?_,?_⟩
      · intro u hu v hv hne ht
        rcases List.mem_cons.mp hu with hu|hu <;> rcases List.mem_cons.mp hv with hv|hv
        · exact hne (hu.trans hv.symm)
        · subst u; exact he ⟨v,hv,ht⟩
        · subst v; exact he ⟨u,hu,twin_symm A _ ht⟩
        · exact hU u hu v hv hne ht
      · simp only [List.length_cons]; omega

/-- t+1 distinguished representatives have an anchor set on at most 2t+1
vertices (counted as a list, hence also as a set). -/
theorem quadratic_obstruction_anchors {α : Type} [DecidableEq α]
    (A : α → α → Bool) (sym : ∀ u v, A u v=A v u)
    (V R : List α) (t : Nat) (hlen : R.length=t+1) (hnd : R.Nodup)
    (hsub : R ⊆ V) (hsep : Separated A V R) :
    ∃ U : List α, R ⊆ U ∧ U ⊆ V ∧ Separated A U R ∧ U.length ≤ 2*t+1 := by
  obtain ⟨U,hRU,hUV,hU,hsize⟩ := linear_anchors A sym V R R hnd (List.Subset.refl R) hsub hsep
  exact ⟨U,hRU,hUV,hU,by omega⟩

#print axioms twin_symm
#print axioms twin_trans
#print axioms twin_of_subset
#print axioms separated_mono
#print axioms unique_old_twin
#print axioms linear_anchors
#print axioms quadratic_obstruction_anchors
end LinearTwinAnchors
