/- SPDX-License-Identifier: MIT -/
import TwinRepresentatives

namespace LinearTwinAnchors

/-- Boolean class labels agree exactly for twin vertices when representatives
cover the vertex set and are pairwise non-twins. -/
def classOf {α : Type} [DecidableEq α] (A : α → α → Bool) (V R : List α) (x : α) : Option α :=
  R.find? (twinB A V x)

theorem classOf_defined {α : Type} [DecidableEq α] (A : α → α → Bool)
    (V R : List α) (hcov : RepCover A V V R) (x : α) (hx : x∈V) :
    ∃ r ∈ R, classOf A V R x = some r ∧ Twin A V x r := by
  obtain ⟨r,hr,ht⟩ := hcov x hx
  cases he : classOf A V R x with
  | none =>
    have hn : R.find? (twinB A V x) = none := he
    exact False.elim ((List.find?_eq_none.mp hn r hr) ((twinB_iff A V x r).mpr ht))
  | some s =>
    have hs : R.find? (twinB A V x) = some s := he
    exact ⟨s,List.mem_of_find?_eq_some hs,rfl,(twinB_iff A V x s).mp (List.find?_some hs)⟩

theorem classOf_same_iff_twin {α : Type} [DecidableEq α] (A : α → α → Bool)
    (sym : ∀ u v, A u v=A v u) (V R : List α)
    (hsub : R⊆V) (hcov : RepCover A V V R) (hsep : Separated A V R)
    (x y : α) (hx : x∈V) (hy : y∈V) :
    classOf A V R x = classOf A V R y ↔ Twin A V x y := by
  obtain ⟨r,hr,he,ht⟩ := classOf_defined A V R hcov x hx
  obtain ⟨s,hs,hf,hu⟩ := classOf_defined A V R hcov y hy
  rw [he,hf]
  constructor
  · intro h
    have ers := Option.some.inj h
    subst s
    exact twin_trans A sym V hx (hsub hr) hy ht (twin_symm A V hu)
  · intro h
    have hry := twin_trans A sym V (hsub hr) hx hy (twin_symm A V ht) h
    have hrs := twin_trans A sym V (hsub hr) hy (hsub hs) hry hu
    by_cases heq : r=s
    · rw [heq]
    · exact False.elim (hsep r hr s hs heq hrs)

/-- Distinct twin classes have homogeneous cross edges. -/
theorem cross_homogeneous {α : Type} [DecidableEq α] (A : α → α → Bool)
    (sym : ∀ u v, A u v=A v u) (V : List α)
    (u u' v v' : α) (hu : u∈V) (hu' : u'∈V) (hv : v∈V) (hv' : v'∈V)
    (hT : Twin A V u u') (hS : Twin A V v v') (hsep : ¬Twin A V u v) :
    A u v=A u' v' := by
  have hvu : v≠u := by
    intro he; subst v; exact hsep (twin_refl A V u)
  have hvu' : v≠u' := by
    intro he; subst v; exact hsep hT
  have hu'v' : u'≠v' := by
    intro he; subst v'
    exact hsep (twin_trans A sym V hu hu' hv hT (twin_symm A V hS))
  calc
    A u v=A u' v := hT v hv hvu hvu'
    _=A v u' := sym _ _
    _=A v' u' := hS u' hu' (Ne.symm hvu') hu'v'
    _=A u' v' := sym _ _

/-- Inside a twin class all edges between distinct vertices are equal. -/
theorem internal_homogeneous {α : Type} [DecidableEq α] (A : α → α → Bool)
    (sym : ∀ u v, A u v=A v u) (V : List α)
    (u v x y : α) (hu : u∈V) (hv : v∈V) (hx : x∈V) (hy : y∈V)
    (huv : u≠v) (hxy : x≠y)
    (hvu : Twin A V u v) (hxu : Twin A V u x) (hyu : Twin A V u y) :
    A u v=A x y := by
  have hstar : ∀ z∈V, z≠u → Twin A V u z → A u v=A u z := by
    intro z hz hzu ht
    by_cases hzv : z=v
    · rw [hzv]
    · have hvz := twin_trans A sym V hv hu hz (twin_symm A V hvu) ht
      exact calc
        A u v = A v u := sym _ _
        _ = A z u := hvz u hu huv (Ne.symm hzu)
        _ = A u z := sym _ _
  by_cases hxu' : x=u
  · subst x
    exact hstar y hy (Ne.symm hxy) hyu
  by_cases hyu' : y=u
  · subst y
    exact (hstar x hx hxu' hxu).trans (sym _ _)
  exact (hstar y hy hyu' hyu).trans (hxu y hy hyu' (Ne.symm hxy))

/-- Executable labels from the exact representative scan give the usual
homogeneous neighborhood-diversity partition, with equality iff twins. -/
theorem repExec_class_exact {α : Type} [DecidableEq α] (A : α → α → Bool)
    (sym : ∀ u v, A u v=A v u) (V : List α) (hnd : V.Nodup)
    (x y : α) (hx : x∈V) (hy : y∈V) :
    let R := repExec A V V
    (∃ r∈R, classOf A V R x=some r) ∧
    (classOf A V R x=classOf A V R y ↔ Twin A V x y) := by
  obtain ⟨hsub,_,hsep,hcov⟩ := repExec_correct A V V hnd
  obtain ⟨r,hr,he,_⟩ := classOf_defined A V _ hcov x hx
  exact ⟨⟨r,hr,he⟩,classOf_same_iff_twin A sym V _ hsub hcov hsep x y hx hy⟩

#print axioms classOf_defined
#print axioms classOf_same_iff_twin
#print axioms cross_homogeneous
#print axioms internal_homogeneous
#print axioms repExec_class_exact
end LinearTwinAnchors
