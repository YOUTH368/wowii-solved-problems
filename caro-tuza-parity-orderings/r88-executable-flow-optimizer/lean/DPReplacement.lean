/- SPDX-License-Identifier: MIT -/
import ExactChoiceWitness

namespace ExactMinPlus
variable {S W α : Type}

theorem expand_bi_subset (combine : S→S→S)
    (xs ys xs' ys' : List (Entry S W))
    (hx : xs⊆xs') (hy : ys⊆ys') :
    expand combine xs ys ⊆ expand combine xs' ys' := by
  intro z hz
  obtain ⟨x,hx',y,hy',rfl⟩ := (expand_member combine xs ys z).mp hz
  exact (expand_member combine xs' ys' _).mpr ⟨x,hx hx',y,hy hy',rfl⟩

theorem expand_bi_dominates (combine : S→S→S)
    (xs ys xs' ys' : List (Entry S W))
    (hx : Dominates xs xs') (hy : Dominates ys ys') :
    Dominates (expand combine xs ys) (expand combine xs' ys') := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := (expand_member combine xs' ys' z).mp hz
  obtain ⟨x,hxm,hxs,hxc⟩ := hx a ha
  obtain ⟨y,hym,hys,hyc⟩ := hy b hb
  refine ⟨advance combine x y,(expand_member combine xs ys _).mpr ⟨x,hxm,y,hym,rfl⟩,?_,?_⟩
  · simp [advance,hxs,hys]
  · simp only [advance]
    omega

/-- Any per-row replacement preserving actual witnesses and dominance
preserves the global DP optimum. No associativity of the combination
operation is required. -/
theorem dp_replace_rows [DecidableEq S] (combine : S→S→S)
    (ids : List α) (fast slow : α→List (Entry S W))
    (xs ys : List (Entry S W))
    (hsub : xs⊆ys) (hdom : Dominates xs ys)
    (hr : ∀ j∈ids, fast j⊆slow j ∧ Dominates (fast j) (slow j)) :
    dp combine xs (ids.map fast) ⊆ raw combine ys (ids.map slow) ∧
    Dominates (dp combine xs (ids.map fast)) (raw combine ys (ids.map slow)) := by
  induction ids generalizing xs ys with
  | nil => exact ⟨hsub,hdom⟩
  | cons j ids ih =>
    simp only [List.map_cons,dp,raw]
    have hj := hr j List.mem_cons_self
    apply ih
    · intro z hz
      exact expand_bi_subset combine xs (fast j) ys (slow j) hsub hj.1 (prune_subset _ z hz)
    · exact dominates_trans _ _ _ (prune_dominates _)
        (expand_bi_dominates combine xs (fast j) ys (slow j) hdom hj.2)
    · exact fun a ha=>hr a (List.mem_cons_of_mem _ ha)

/-- A selected output of the faster rows is an actual exhaustive witness
and is optimal against all choices of the original exhaustive rows. -/
theorem replacement_optimizer [DecidableEq S] (combine : S→S→S) (penalty : S→Nat)
    (ids : List α) (fast slow : α→List (Entry S W))
    (start : List (Entry S W))
    (hr : ∀ j∈ids, fast j⊆slow j ∧ Dominates (fast j) (slow j)) :
    (chooseMinimum penalty (dp combine start (ids.map fast))=none ↔
      raw combine start (ids.map slow)=[]) ∧
    ∀ z, chooseMinimum penalty (dp combine start (ids.map fast))=some z →
      z∈raw combine start (ids.map slow) ∧
      ∀ y∈raw combine start (ids.map slow),z.cost+penalty z.signature≤y.cost+penalty y.signature := by
  obtain ⟨hs,hd⟩ := dp_replace_rows combine ids fast slow start start (fun _ h=>h)
    (fun e he=>⟨e,he,rfl,Nat.le_refl _⟩) hr
  obtain ⟨hn,hopt⟩ := chooseMinimum_spec penalty (dp combine start (ids.map fast))
  constructor
  · rw [hn]
    constructor
    · intro h
      cases he : raw combine start (ids.map slow) with
      | nil => rfl
      | cons a as =>
        obtain ⟨b,hb,_,_⟩ := hd a (he ▸ List.mem_cons_self)
        rw [h] at hb
        contradiction
    · intro h
      cases he : dp combine start (ids.map fast) with
      | nil => rfl
      | cons a as =>
        have ha := hs (he ▸ List.mem_cons_self : a∈dp combine start (ids.map fast))
        rw [h] at ha
        contradiction
  · intro z hz
    obtain ⟨hzm,hmin⟩ := hopt z hz
    refine ⟨hs hzm,?_⟩
    intro y hy
    obtain ⟨u,hu,hsg,hc⟩ := hd y hy
    have h := hmin u hu
    rw [hsg] at h
    omega

#print axioms expand_bi_subset
#print axioms expand_bi_dominates
#print axioms dp_replace_rows
#print axioms replacement_optimizer
end ExactMinPlus
