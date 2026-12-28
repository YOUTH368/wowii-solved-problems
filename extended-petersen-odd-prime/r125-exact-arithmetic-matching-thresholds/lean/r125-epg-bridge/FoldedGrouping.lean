/- SPDX-License-Identifier: MIT -/
import PartnerGrouping
import ExplicitGcdThreshold
namespace FoldedGrouping
open Finset SimpleGraph FoldedHost PrimeSupportCounts ActualGcdThreshold
open CompositeVariablePairCapacity PartnerGrouping
noncomputable section
variable {P:Finset ℕ} {m:ℕ}
def liftSet (X : Finset ℕ) : Set (V P m) := {x | x.val∈X}
def liftEquiv (X:Finset ℕ) (hX:X⊆vertices P m) : X ≃ (liftSet X : Set (V P m)) where
  toFun a := ⟨⟨a.val,hX a.prop⟩,a.prop⟩
  invFun a := ⟨a.val.val,a.prop⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem lift_card (X:Finset ℕ) (hX:X⊆vertices P m) : (liftSet X : Set (V P m)).ncard=X.card := by
  rw [←Nat.card_coe_set_eq,←Nat.card_congr (liftEquiv X hX),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem lift_diff (X R:Finset ℕ) : (liftSet (X\R) : Set (V P m))=liftSet X\liftSet R := by
  ext x
  simp [liftSet]

theorem lift_singleton (u:V P m) : (liftSet {u.val} : Set (V P m))={u} := by
  ext x
  change x.val∈({u.val}:Finset ℕ) ↔ x=u
  rw [mem_singleton]
  exact ⟨Subtype.ext,congrArg Subtype.val⟩

theorem matching_grouping (X R:Finset ℕ) (hX:X⊆vertices P m) (hR:R⊆X)
    (hc:R.card=X.card%2) (hu:∀a∈R,(prodP P*m).Coprime a)
    (M:((gcdGraph P m).induce (liftSet (X\R))).Subgraph) (hM:M.IsPerfectMatching) :
    CoprimeGrouping (prodP P*m) X := by
  classical
  let Y:=X\R
  let W : Set (V P m):=liftSet Y
  have hY : Y⊆vertices P m:= (sdiff_subset).trans hX
  let e:=liftEquiv Y hY
  have hmatch : ∀ x:W,∃! y,M.Adj x y:=Subgraph.isPerfectMatching_iff.mp hM
  let f : W→W:=fun x=>(hmatch x).choose
  have hf (x:W) : M.Adj x (f x):=(hmatch x).choose_spec.1
  have hff (x:W) : f (f x)=x:=hM.1.eq_of_adj_left (hf (f x)) (M.adj_symm (hf x))
  have hfd (x:W) : f x≠x:=by
    intro hh
    have h:=hf x
    rw [hh] at h
    exact M.loopless.irrefl x h
  let p : ℕ→ℕ:=fun a=>if h:a∈Y then (e.symm (f (e ⟨a,h⟩))).val else a
  apply grouping_of_partner (prodP P*m) X R hR hc hu p
  intro a ha
  change a∈Y at ha
  let x : Y:=⟨a,ha⟩
  let b : Y:=e.symm (f (e x))
  have hpa:p a=b.val:=by simp [p,ha,x,b]
  have hpba:p b.val=a:=by
    rw [show p b.val=(e.symm (f (e b))).val by simp only [p,dif_pos b.prop]]
    change (e.symm (f (e (e.symm (f (e x)))))).val=a
    rw [Equiv.apply_symm_apply,hff,Equiv.symm_apply_apply]
  have hg := M.adj_sub (hf (e x))
  change (e x).val≠(f (e x)).val ∧ (prodP P*m).gcd ((e x).val.val.gcd (f (e x)).val.val)=1 at hg
  have hv:(f (e x)).val.val=b.val:=rfl
  have ha' : (e x).val.val=a:=rfl
  refine ⟨hpa.symm ▸ b.prop,by rw [hpa,hpba],?_,?_⟩
  · intro hne
    exact hfd (e x) (Subtype.ext (Subtype.ext (by rw [hv,ha',←hpa,hne])))
  · rw [hv,ha'] at hg
    rw [hpa]
    exact hg.2

theorem coprime_of_threshold (X:Finset ℕ) (hX:X⊆vertices P m)
    (hP:∀ p, p ∈ P ↔ p.Prime ∧ p∣prodP P*m) (hPn : P.Nonempty)
    (ho:Odd (prodP P*m)) (hm : 2^P.card+1 ≤ m) (hX0:0 < X.card)
    (hthreshold : ExplicitGcdThreshold.threshold P m hPn ≤ X.card-X.card%2) :
    CoprimeGrouping (prodP P*m) X := by
  have hcard : X.card ≤ prodP P*m/2 := by
    have h:=card_le_card hX
    simpa [vertices,Nat.card_Icc] using h
  have hLift:=lift_card X hX
  by_cases he:Even X.card
  · have hmod:X.card%2=0:=Nat.even_iff.mp he
    obtain ⟨M,hM⟩:=(ExplicitGcdThreshold.universal_even hP hPn ho hm he hX0 hcard).mpr
      (by omega) (liftSet X) hLift
    have hM' : ∃ N:((gcdGraph P m).induce (liftSet (X\∅))).Subgraph,N.IsPerfectMatching := by
      rw [sdiff_empty]
      exact ⟨M,hM⟩
    obtain ⟨N,hN⟩:=hM'
    exact matching_grouping X ∅ hX (empty_subset _) (by rw [card_empty,hmod])
      (by simp) N hN
  · have hod:Odd X.card:=Nat.not_even_iff_odd.mp he
    have hmod:X.card%2=1:=Nat.odd_iff.mp hod
    obtain ⟨u,hu,huunit,M,hM⟩:=(ExplicitGcdThreshold.universal_odd hP hPn ho hm hod hcard).mpr
      (by omega) (liftSet X) hLift
    have huX:u.val∈X:=hu
    have hM':∃ N:((gcdGraph P m).induce (liftSet (X\{u.val}))).Subgraph,N.IsPerfectMatching:=by
      rw [lift_diff,lift_singleton]
      exact ⟨M,hM⟩
    obtain ⟨N,hN⟩:=hM'
    exact matching_grouping X {u.val} hX (singleton_subset_iff.mpr huX)
      (by rw [card_singleton,hmod]) (by simpa [gcdNonunits] using huunit) N hN

#print axioms lift_card
#print axioms lift_diff
#print axioms lift_singleton
#print axioms matching_grouping
#print axioms coprime_of_threshold
end
end FoldedGrouping
