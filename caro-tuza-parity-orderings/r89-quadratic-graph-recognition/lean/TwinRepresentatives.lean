/- SPDX-License-Identifier: MIT -/
import ExecutableTwinAnchors

namespace LinearTwinAnchors

def RepCover {α : Type} (A : α → α → Bool) (V C R : List α) : Prop :=
  ∀ x ∈ C, ∃ r ∈ R, Twin A V x r

def repExec {α : Type} [DecidableEq α] (A : α → α → Bool) (V : List α) :
    List α → List α
  | [] => []
  | x::xs =>
    let R := repExec A V xs
    if R.any (twinB A V x) then R else x::R

theorem twin_refl {α : Type} (A : α → α → Bool) (V : List α) (x : α) : Twin A V x x := by
  intro w _ _ _
  rfl

/-- Greedy actual representative scan: every vertex is covered by a twin,
and the returned representatives are pairwise non-twins. -/
theorem repExec_correct {α : Type} [DecidableEq α] (A : α → α → Bool) (V C : List α)
    (hnd : C.Nodup) :
    (repExec A V C) ⊆ C ∧ (repExec A V C).Nodup ∧
    Separated A V (repExec A V C) ∧ RepCover A V C (repExec A V C) := by
  induction C with
  | nil => simp [repExec,Separated,RepCover]
  | cons x xs ih =>
    have hn := List.nodup_cons.mp hnd
    obtain ⟨hsub,hR,hsep,hcover⟩ := ih hn.2
    let R := repExec A V xs
    change R ⊆ xs at hsub
    change R.Nodup at hR
    change Separated A V R at hsep
    change RepCover A V xs R at hcover
    cases he : R.any (twinB A V x) with
    | true =>
      have heq : repExec A V (x::xs)=R := by
        unfold repExec
        change (if R.any (twinB A V x) then R else x::R)=R
        rw [he]; rfl
      rw [heq]
      refine ⟨fun _ hm => List.mem_cons_of_mem _ (hsub hm),hR,hsep,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with hy|hy
      · subst y
        obtain ⟨r,hr,hb⟩ := List.any_eq_true.mp he
        exact ⟨r,hr,(twinB_iff A V x r).mp hb⟩
      · exact hcover y hy
    | false =>
      have heq : repExec A V (x::xs)=x::R := by
        unfold repExec
        change (if R.any (twinB A V x) then R else x::R)=x::R
        rw [he]; rfl
      rw [heq]
      refine ⟨?_,List.nodup_cons.mpr ⟨fun hm => hn.1 (hsub hm),hR⟩,?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with hy|hy
        · exact List.mem_cons.mpr (Or.inl hy)
        · exact List.mem_cons_of_mem _ (hsub hy)
      · have hnew : ∀ r ∈ R, ¬ Twin A V x r := by
          intro r hr ht
          have hb := (twinB_iff A V x r).mpr ht
          have htrue : R.any (twinB A V x)=true := List.any_eq_true.mpr ⟨r,hr,hb⟩
          rw [he] at htrue; contradiction
        intro u hu v hv hne ht
        rcases List.mem_cons.mp hu with hu|hu <;> rcases List.mem_cons.mp hv with hv|hv
        · exact hne (hu.trans hv.symm)
        · subst u; exact hnew v hv ht
        · subst v; exact hnew u hu (twin_symm A V ht)
        · exact hsep u hu v hv hne ht
      · intro y hy
        rcases List.mem_cons.mp hy with hy|hy
        · subst y; exact ⟨x,List.mem_cons_self ..,twin_refl A V x⟩
        · obtain ⟨r,hr,ht⟩ := hcover y hy
          exact ⟨r,List.mem_cons_of_mem _ hr,ht⟩

/-- A separated list needs at least its length in any covering list of twin
representatives.  Delete one chosen representative and recurse. -/
theorem separated_le_cover {α : Type} [DecidableEq α] (A : α → α → Bool)
    (sym : ∀ u v, A u v=A v u) (V R D : List α)
    (hnd : R.Nodup) (hRV : R ⊆ V) (hDV : D ⊆ V)
    (hsep : Separated A V R) (hcover : RepCover A V R D) :
    R.length ≤ D.length := by
  induction R generalizing D with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨d,hd,hxd⟩ := hcover x (List.mem_cons_self ..)
    have hn := List.nodup_cons.mp hnd
    have hxsV : xs ⊆ V := fun _ hm => hRV (List.mem_cons_of_mem _ hm)
    have hxssep : Separated A V xs := fun u hu v hv hne =>
      hsep u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) hne
    have hcover' : RepCover A V xs (D.erase d) := by
      intro y hy
      obtain ⟨e,he,hye⟩ := hcover y (List.mem_cons_of_mem _ hy)
      have hed : e ≠ d := by
        intro heq; subst e
        have hxy := twin_trans A sym V (hRV (List.mem_cons_self ..)) (hDV hd) (hxsV hy) hxd (twin_symm A V hye)
        exact hsep x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) (fun eq => hn.1 (eq ▸ hy)) hxy
      exact ⟨e,(List.mem_erase_of_ne hed).mpr he,hye⟩
    have hde : D.erase d ⊆ V := fun _ hm => hDV (List.mem_of_mem_erase hm)
    have hbound := ih (D.erase d) hn.2 hxsV hde hxssep hcover'
    rw [List.length_erase_of_mem hd] at hbound
    have hdpos : 0 < D.length := List.length_pos_of_mem hd
    simp only [List.length_cons]; omega

/-- The returned count is the exact minimum size of a representative cover
in an induced undirected graph. -/
theorem repExec_minimal {α : Type} [DecidableEq α] (A : α → α → Bool)
    (sym : ∀ u v, A u v=A v u) (V : List α) (hnd : V.Nodup)
    (D : List α) (hDV : D ⊆ V) (hc : RepCover A V V D) :
    (repExec A V V).length ≤ D.length := by
  obtain ⟨hRV,hn,hs,_⟩ := repExec_correct A V V hnd
  apply separated_le_cover A sym V _ D hn hRV hDV hs
  intro x hx
  exact hc x (hRV hx)

/-- The computable threshold is exact against arbitrary representative covers. -/
theorem repExec_threshold {α : Type} [DecidableEq α] (A : α → α → Bool)
    (sym : ∀ u v, A u v=A v u) (V : List α) (hnd : V.Nodup) (t : Nat) :
    (repExec A V V).length ≤ t ↔
      ∃ D : List α, D ⊆ V ∧ D.length ≤ t ∧ RepCover A V V D := by
  constructor
  · intro ht
    obtain ⟨hs,_,_,hc⟩ := repExec_correct A V V hnd
    exact ⟨_,hs,ht,hc⟩
  · rintro ⟨D,hsub,hlen,hcov⟩
    exact Nat.le_trans (repExec_minimal A sym V hnd D hsub hcov) hlen

#print axioms twin_refl
#print axioms repExec_correct
#print axioms separated_le_cover
#print axioms repExec_minimal
#print axioms repExec_threshold
end LinearTwinAnchors
