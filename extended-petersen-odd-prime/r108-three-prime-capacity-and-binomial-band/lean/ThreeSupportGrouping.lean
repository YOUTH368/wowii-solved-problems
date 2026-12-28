/- SPDX-License-Identifier: MIT -/
import ThreeSupportInventory
set_option maxHeartbeats 2000000

namespace ThreeSupportGrouping
open Finset ThreeSupportPeel ThreeSupportInventory ThreeSupportCounts
open CompositeReserveCompletion CompositePairingAssembly

theorem peel_types (s : ℕ → Finset ℕ) (X : Finset ℕ) (p q r : ℕ)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (i j : Fin 8) (hij : i≠j) (hd : Disjoint (supportTypes p q r i) (supportTypes p q r j)) :
    ∃ Y ⊆ X, Pairing s Y ∧
      Y.card=2*min (C s X p q r i) (C s X p q r j) ∧
      (∀ w, C s (X\Y) p q r w =
        C s X p q r w - (if w=i ∨ w=j then min (C s X p q r i) (C s X p q r j) else 0)) := by
  obtain ⟨Y,hY,hp,hc,hinv⟩ := peel_complement s X _ _
    (fun he=>hij (supportTypes_injective p q r hpq hpr hqr he)) hd
  refine ⟨Y,hY,hp,hc,?_⟩
  intro w
  unfold C
  rw [hinv]
  have he : (supportTypes p q r w = supportTypes p q r i ∨
      supportTypes p q r w = supportTypes p q r j) ↔ w=i ∨ w=j :=
    or_congr (supportTypes_injective p q r hpq hpr hqr).eq_iff
      (supportTypes_injective p q r hpq hpr hqr).eq_iff
  by_cases hh : w=i ∨ w=j
  · rw [if_pos (he.mpr hh),if_pos hh]
  · rw [if_neg (fun hc=>hh (he.mp hc)),if_neg hh]

/-- Exact sufficient three-support criterion, with a parity reserve of units. -/
theorem three_support_sufficient (s : ℕ → Finset ℕ) (X : Finset ℕ) (p q r : ℕ)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) (hs : ∀ a∈X,s a⊆{p,q,r})
    (hprime : ∀ w∈({p,q,r}:Finset ℕ), (X.filter (fun a=>w∈s a)).card≤X.card/2)
    (hmulti : (multis s X).card≤X.card/2)
    (hu : C s X p q r 7 + X.card%2≤(units s X).card) :
    Grouping s X (X.card%2) := by
  classical
  let a := C s X p q r 1
  let b := C s X p q r 2
  let c := C s X p q r 3
  let d := C s X p q r 4
  let e := C s X p q r 5
  let f := C s X p q r 6
  let g := C s X p q r 7
  let u := C s X p q r 0
  let eps := X.card%2
  have htot : X.card=total a b c d e f g u :=
    inventory_total s X p q r hpq hpr hqr hs
  have hM : (multis s X).card=Multi d e f g :=
    inventory_multis s X p q r hpq hpr hqr hs
  have hU : (units s X).card=u := inventory_units s X p q r
  obtain ⟨hpa,hpb,hpc⟩ := inventory_primes s X p q r hpq hpr hqr hs
  have hcA : 2*(a+d+e+g)+eps≤total a b c d e f g u := by
    have hh := hprime p (by simp)
    change (X.filter (fun x=>p∈s x)).card=a+d+e+g at hpa
    dsimp [eps]
    omega
  have hcB : 2*(b+d+f+g)+eps≤total a b c d e f g u := by
    have hh := hprime q (by simp)
    change (X.filter (fun x=>q∈s x)).card=b+d+f+g at hpb
    dsimp [eps]
    omega
  have hcC : 2*(c+e+f+g)+eps≤total a b c d e f g u := by
    have hh := hprime r (by simp)
    change (X.filter (fun x=>r∈s x)).card=c+e+f+g at hpc
    dsimp [eps]
    omega
  have hcM : 2*Multi d e f g+eps≤total a b c d e f g u := by
    dsimp [eps]
    omega
  change g+eps≤(units s X).card at hu
  have hdef : Deficit a b c d e f g+eps≤u :=
    deficit_le_units _ _ _ _ _ _ _ _ _ hcA hcB hcC hcM (by omega)
  obtain ⟨hcapA,hcapB,hcapC⟩ := residual_class_caps _ _ _ _ _ _ _ _ _ hcA hcB hcC hcM
  let r1 := min d c
  let r2 := min e b
  let r3 := min f a
  obtain ⟨Y1,hY1,hp1,hY1c,hInv1⟩ := peel_types s X p q r hpq hpr hqr 4 3 (by decide)
    (by simp [supportTypes,Finset.disjoint_left,hpr,hqr])
  let X1 := X\Y1
  obtain ⟨Y2,hY2,hp2,hY2c,hInv2⟩ := peel_types s X1 p q r hpq hpr hqr 5 2 (by decide)
    (by simp [supportTypes,Finset.disjoint_left,hpq,Ne.symm hqr])
  let X2 := X1\Y2
  obtain ⟨Y3,hY3,hp3,hY3c,hInv3⟩ := peel_types s X2 p q r hpq hpr hqr 6 1 (by decide)
    (by simp [supportTypes,Finset.disjoint_left,Ne.symm hpq,Ne.symm hpr])
  let X3 := X2\Y3
  have h1c : Y1.card=2*r1 := hY1c
  have h2c : Y2.card=2*r2 := by
    rw [hY2c]
    dsimp only [X1]
    rw [hInv1 5,hInv1 2]
    simp [r2,e,b]
  have h3c : Y3.card=2*r3 := by
    rw [hY3c]
    dsimp only [X2]
    rw [hInv2 6,hInv2 1]
    dsimp only [X1]
    rw [hInv1 6,hInv1 1]
    simp [r3,f,a]
  have hX1c : X1.card+Y1.card=X.card := card_sdiff_add_card_eq_card hY1
  have hX2c : X2.card+Y2.card=X1.card := card_sdiff_add_card_eq_card hY2
  have hX3c : X3.card+Y3.card=X2.card := card_sdiff_add_card_eq_card hY3
  have hs3 : ∀ x∈X3, s x⊆{p,q,r} := fun x hx => hs x
    (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hx).1).1).1
  have hC0 : C s X3 p q r 0=u := by
    dsimp only [X3]
    rw [hInv3 0]
    dsimp only [X2]
    rw [hInv2 0]
    dsimp only [X1]
    rw [hInv1 0]
    simp [u]
  have hC1 : C s X3 p q r 1=a-r3 := by
    dsimp only [X3]
    rw [hInv3 1]
    dsimp only [X2]
    rw [hInv2 1,hInv2 6]
    dsimp only [X1]
    rw [hInv1 1,hInv1 6]
    simp [r3,f,a]
  have hC2 : C s X3 p q r 2=b-r2 := by
    dsimp only [X3]
    rw [hInv3 2]
    dsimp only [X2]
    rw [hInv2 2]
    dsimp only [X1]
    rw [hInv1 2,hInv1 5]
    simp [r2,e,b]
  have hC3 : C s X3 p q r 3=c-r1 := by
    dsimp only [X3]
    rw [hInv3 3]
    dsimp only [X2]
    rw [hInv2 3]
    dsimp only [X1]
    rw [hInv1 3]
    simp [r1,d,c]
  have hC4 : C s X3 p q r 4=d-r1 := by
    dsimp only [X3]
    rw [hInv3 4]
    dsimp only [X2]
    rw [hInv2 4]
    dsimp only [X1]
    rw [hInv1 4]
    simp [r1,d,c]
  have hC5 : C s X3 p q r 5=e-r2 := by
    dsimp only [X3]
    rw [hInv3 5]
    dsimp only [X2]
    rw [hInv2 5]
    dsimp only [X1]
    rw [hInv1 5,hInv1 2]
    simp [r2,e,b]
  have hC6 : C s X3 p q r 6=f-r3 := by
    dsimp only [X3]
    rw [hInv3 6]
    dsimp only [X2]
    rw [hInv2 6,hInv2 1]
    dsimp only [X1]
    rw [hInv1 6,hInv1 1]
    simp [r3,f,a]
  have hC7 : C s X3 p q r 7=g := by
    dsimp only [X3]
    rw [hInv3 7]
    dsimp only [X2]
    rw [hInv2 7]
    dsimp only [X1]
    rw [hInv1 7]
    simp [g]
  have hM3 := inventory_multis s X3 p q r hpq hpr hqr hs3
  have hU3 := inventory_units s X3 p q r
  rw [hC4,hC5,hC6,hC7] at hM3
  rw [hC0] at hU3
  have hM3d : (multis s X3).card=Deficit a b c d e f g := by
    rw [hM3]
    unfold Multi Deficit
    dsimp only [r1,r2,r3]
    omega
  have hM3eq : (multis s X3).card+r1+r2+r3=Multi d e f g := by
    rw [hM3]
    unfold Multi
    dsimp only [r1,r2,r3]
    omega
  have hrescap : ∀ w : ℕ,2*((X3.filter (fun x=>s x={w})).card+(multis s X3).card)≤X3.card-eps := by
    intro w
    by_cases hwp : w=p
    · subst w
      have h := hC1
      change (X3.filter (fun x=>s x={p})).card=a-r3 at h
      rw [h]
      dsimp only [r3]
      dsimp only [r3] at hM3eq
      omega
    · by_cases hwq : w=q
      · subst w
        have h := hC2
        change (X3.filter (fun x=>s x={q})).card=b-r2 at h
        rw [h]
        dsimp only [r2]
        dsimp only [r2] at hM3eq
        omega
      · by_cases hwr : w=r
        · subst w
          have h := hC3
          change (X3.filter (fun x=>s x={r})).card=c-r1 at h
          rw [h]
          dsimp only [r1]
          dsimp only [r1] at hM3eq
          omega
        · have h : X3.filter (fun x=>s x={w})=∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro x hx
            have hh := hs3 x (mem_filter.mp hx).1
            rw [(mem_filter.mp hx).2] at hh
            have hw := hh (mem_singleton_self w)
            simp [hwp,hwq,hwr] at hw
          rw [h,card_empty,zero_add]
          omega
  have hparity : ∃ t,X3.card=2*t+eps := by
    refine ⟨X3.card/2,?_⟩
    dsimp [eps]
    omega
  have hR : eps≤(units s X3).card := by omega
  have hRep : (multis s X3).card-2*0≤(units s X3).card-eps := by omega
  have hp3g : Grouping s X3 eps :=
    complete_from_repair s X3 ∅ ∅ eps 0 (empty_subset _) (empty_subset _) (by simp)
      (by simp) (by simp) (Equiv.refl (↑(∅:Finset ℕ))) (by intro x; exact (notMem_empty _ x.property).elim)
      hR hRep hparity hrescap
  exact prepend_pairing s X Y1 hY1 hp1 eps
    (prepend_pairing s X1 Y2 hY2 hp2 eps
      (prepend_pairing s X2 Y3 hY3 hp3 eps hp3g))

#print axioms peel_types
#print axioms three_support_sufficient
end ThreeSupportGrouping
