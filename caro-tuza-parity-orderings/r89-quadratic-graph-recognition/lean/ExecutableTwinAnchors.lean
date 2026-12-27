/- SPDX-License-Identifier: MIT -/
import LinearTwinAnchors
namespace LinearTwinAnchors

def witnessB {α : Type} [DecidableEq α] (A : α → α → Bool) (u v w : α) : Bool :=
  decide (w ≠ u) && decide (w ≠ v) && (A u w != A v w)

def twinB {α : Type} [DecidableEq α] (A : α → α → Bool) (W : List α) (u v : α) : Bool :=
  !(W.any (witnessB A u v))

theorem witnessB_iff {α : Type} [DecidableEq α] (A : α → α → Bool) (u v w : α) :
    witnessB A u v w = true ↔ w ≠ u ∧ w ≠ v ∧ A u w ≠ A v w := by
  simp [witnessB,Bool.and_eq_true,and_assoc]

theorem twinB_iff {α : Type} [DecidableEq α] (A : α → α → Bool) (W : List α) (u v : α) :
    twinB A W u v = true ↔ Twin A W u v := by
  constructor
  · intro h w hw hu hv
    by_cases he : A u w = A v w
    · exact he
    · have hb := (witnessB_iff A u v w).mpr ⟨hu,hv,he⟩
      have ha : W.any (witnessB A u v)=true := List.any_eq_true.mpr ⟨w,hw,hb⟩
      simp [twinB,ha] at h
  · intro h
    cases he : W.any (witnessB A u v) with
    | false => simp [twinB,he]
    | true =>
      obtain ⟨w,hw,hb⟩ := List.any_eq_true.mp he
      obtain ⟨hu,hv,hn⟩ := (witnessB_iff A u v w).mp hb
      exact False.elim (hn (h w hw hu hv))

/-- Deterministic: process representatives tail-first, then split at most one
old class using the first separating vertex in the supplied vertex list. -/
def anchorExec {α : Type} [DecidableEq α] (A : α → α → Bool) (V W : List α) :
    List α → List α
  | [] => W
  | x::R =>
    let U := anchorExec A V W R
    match R.find? (twinB A U x) with
    | none => U
    | some r => match V.find? (witnessB A x r) with
      | none => U
      | some w => w::U

theorem anchorExec_correct {α : Type} [DecidableEq α] (A : α → α → Bool)
    (sym : ∀ u v, A u v = A v u) (V R W : List α)
    (hrnd : R.Nodup) (hRW : R ⊆ W) (hWV : W ⊆ V)
    (hsep : Separated A V R) :
    W ⊆ anchorExec A V W R ∧ anchorExec A V W R ⊆ V ∧
    Separated A (anchorExec A V W R) R ∧
    (anchorExec A V W R).length ≤ W.length + (R.length - 1) := by
  induction R with
  | nil => exact ⟨List.Subset.refl W,hWV,by simp [Separated],by simp [anchorExec]⟩
  | cons x R ih =>
    have hn := List.nodup_cons.mp hrnd
    have htail : R ⊆ W := fun _ hm => hRW (List.mem_cons_of_mem _ hm)
    have htailsep : Separated A V R := fun u hu v hv hne =>
      hsep u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) hne
    obtain ⟨hWU,hUV,hU,hsize⟩ := ih hn.2 htail htailsep
    let U := anchorExec A V W R
    change W ⊆ U at hWU
    change U ⊆ V at hUV
    change Separated A U R at hU
    change U.length ≤ W.length + (R.length - 1) at hsize
    have hrU : R ⊆ U := fun _ hm => hWU (htail hm)
    have hxU : x ∈ U := hWU (hRW (List.mem_cons_self ..))
    -- use a local lemma to avoid repeating pairwise cases
    have extend {Z : List α} (hsub : U ⊆ Z)
        (hnew : ∀ y ∈ R, ¬ Twin A Z x y) : Separated A Z (x::R) := by
      intro u hu v hv hne ht
      rcases List.mem_cons.mp hu with hu|hu <;> rcases List.mem_cons.mp hv with hv|hv
      · exact hne (hu.trans hv.symm)
      · subst u; exact hnew v hv ht
      · subst v; exact hnew u hu (twin_symm A _ ht)
      · exact (separated_mono A hsub hU) u hu v hv hne ht
    cases hf : R.find? (twinB A U x) with
    | none =>
      have hZ : anchorExec A V W (x::R) = U := by
        unfold anchorExec
        change (match R.find? (twinB A U x) with | none => U | some r => match V.find? (witnessB A x r) with | none => U | some w => w::U) = U
        rw [hf]
      rw [hZ]
      refine ⟨hWU,hUV,extend (List.Subset.refl U) ?_,?_⟩
      · intro y hy ht
        have hfalse := List.find?_eq_none.mp hf y hy
        exact hfalse ((twinB_iff A U x y).mpr ht)
      · simp only [List.length_cons]; omega
    | some r =>
      have hr := List.mem_of_find?_eq_some hf
      have hb := List.find?_some hf
      have hxr := (twinB_iff A U x r).mp hb
      have hxn : x ≠ r := fun eq => hn.1 (eq ▸ hr)
      have hnr := hsep x (List.mem_cons_self ..) r (List.mem_cons_of_mem _ hr) hxn
      cases hwf : V.find? (witnessB A x r) with
      | none =>
        exfalso
        apply hnr
        intro w hw hwx hwr
        by_cases he : A x w=A r w
        · exact he
        · have hb := (witnessB_iff A x r w).mpr ⟨hwx,hwr,he⟩
          have hf' := List.find?_eq_none.mp hwf w hw
          exact False.elim (hf' hb)
      | some w =>
        have hZ : anchorExec A V W (x::R) = w::U := by
          unfold anchorExec
          change (match R.find? (twinB A U x) with | none => U | some r => match V.find? (witnessB A x r) with | none => U | some w => w::U) = w::U
          rw [hf]
          change (match V.find? (witnessB A x r) with | none => U | some w => w::U) = w::U
          rw [hwf]
        rw [hZ]
        have hw := List.mem_of_find?_eq_some hwf
        have hb' := List.find?_some hwf
        obtain ⟨hwx,hwr,hd⟩ := (witnessB_iff A x r w).mp hb'
        have hsub : U ⊆ w :: U := fun _ hm => List.mem_cons_of_mem _ hm
        refine ⟨fun _ hm => hsub (hWU hm),?_,extend hsub ?_,?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with hz|hz
          · subst z; exact hw
          · exact hUV hz
        · intro y hy hxy
          have hry := unique_old_twin A sym U R x r y hrU hxU hr hy hU hxr (twin_of_subset A hsub hxy)
          subst y
          exact hd (hxy w (List.mem_cons_self ..) hwx hwr)
        · have hp : 0 < R.length := List.length_pos_of_mem hr
          simp only [List.length_cons]; omega

theorem anchorExec_quadratic {α : Type} [DecidableEq α] (A : α → α → Bool)
    (sym : ∀ u v, A u v=A v u) (V R : List α) (t : Nat)
    (hlen : R.length=t+1) (hnd : R.Nodup) (hsub : R ⊆ V) (hsep : Separated A V R) :
    R ⊆ anchorExec A V R R ∧ anchorExec A V R R ⊆ V ∧
    Separated A (anchorExec A V R R) R ∧ (anchorExec A V R R).length ≤ 2*t+1 := by
  obtain ⟨hRU,hUV,hU,hsize⟩ := anchorExec_correct A sym V R R hnd (List.Subset.refl R) hsub hsep
  exact ⟨hRU,hUV,hU,by omega⟩

#print axioms witnessB_iff
#print axioms twinB_iff
#print axioms anchorExec_correct
#print axioms anchorExec_quadratic
end LinearTwinAnchors
