import Lean
namespace NeighborhoodObstruction
variable {α : Type}

def IsTwin (A : α→α→Bool) (vs : List α) (u v : α) : Prop :=
  ∀ w∈vs, w≠u → w≠v → A u w=A v w

theorem twin_refl (A : α→α→Bool) (vs : List α) (u : α) : IsTwin A vs u u := by
  intro w _ _ _
  rfl

theorem twin_symm {A : α→α→Bool} {vs : List α} {u v : α}
    (h : IsTwin A vs u v) : IsTwin A vs v u := by
  intro w hw hne1 hne2
  exact (h w hw hne2 hne1).symm

theorem twin_trans {A : α→α→Bool} {vs : List α} {u v z : α}
    (hs : ∀ a b, A a b=A b a) (hu : u∈vs) (hz : z∈vs)
    (h1 : IsTwin A vs u v) (h2 : IsTwin A vs v z) : IsTwin A vs u z := by
  classical
  intro w hw hwu hwz
  by_cases hwv : w=v
  · subst w
    by_cases huz : u=z
    · subst z
      rfl
    · have h1' : A u z=A v z := h1 z hz (Ne.symm huz) (Ne.symm hwz)
      have h2' : A v u=A z u := h2 u hu (Ne.symm hwu) huz
      calc
        A u v = A v u := hs u v
        _ = A z u := h2'
        _ = A u z := hs z u
        _ = A v z := h1'
        _ = A z v := hs v z
  · exact (h1 w hw hwu hwv).trans (h2 w hw hwv hwz)

theorem notTwin_witness {A : α→α→Bool} {vs : List α} {u v : α}
    (h : ¬ IsTwin A vs u v) :
    ∃ w∈vs, w≠u ∧ w≠v ∧ A u w≠A v w := by
  classical
  by_cases he : ∃ w∈vs, w≠u ∧ w≠v ∧ A u w≠A v w
  · exact he
  · exfalso
    apply h
    intro w hw hwu hwv
    by_cases hE : A u w=A v w
    · exact hE
    · exact False.elim (he ⟨w,hw,hwu,hwv,hE⟩)

theorem notTwin_mono {A : α→α→Bool} {xs ys : List α} {u v : α}
    (hsub : ∀ x∈xs, x∈ys) (h : ¬ IsTwin A xs u v) :
    ¬ IsTwin A ys u v := by
  intro he
  apply h
  intro w hw hwu hwv
  exact he w (hsub w hw) hwu hwv

#print axioms twin_refl
#print axioms twin_symm
#print axioms twin_trans
#print axioms notTwin_witness
#print axioms notTwin_mono
end NeighborhoodObstruction
