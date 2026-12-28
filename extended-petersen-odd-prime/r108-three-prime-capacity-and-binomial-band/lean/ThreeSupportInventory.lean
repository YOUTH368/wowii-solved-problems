/- SPDX-License-Identifier: MIT -/
import ThreeSupportPeel
set_option maxHeartbeats 800000

namespace ThreeSupportInventory
open Finset ThreeSupportPeel CompositeReserveCompletion
open scoped BigOperators

def supportTypes (p q r : ℕ) : Fin 8 → Finset ℕ :=
  ![∅,{p},{q},{r},{p,q},{p,r},{q,r},{p,q,r}]

theorem supportTypes_values (p q r : ℕ) (T : Finset ℕ) (hT : T⊆{p,q,r}) :
    ∃ i : Fin 8, supportTypes p q r i=T := by
  classical
  have hh (x : ℕ) (hx : x∈T) : x=p ∨ x=q ∨ x=r := by
    simpa only [mem_insert,mem_singleton] using hT hx
  by_cases hp : p∈T <;> by_cases hq : q∈T <;> by_cases hr : r∈T
  · refine ⟨7,?_⟩
    ext x
    change x∈({p,q,r}:Finset ℕ) ↔ x∈T
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl) <;> assumption
    · exact hh x
  · refine ⟨4,?_⟩
    ext x
    change x∈({p,q}:Finset ℕ) ↔ x∈T
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro (rfl|rfl) <;> assumption
    · intro hx
      rcases hh x hx with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · contradiction
  · refine ⟨5,?_⟩
    ext x
    change x∈({p,r}:Finset ℕ) ↔ x∈T
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro (rfl|rfl) <;> assumption
    · intro hx
      rcases hh x hx with rfl|rfl|rfl
      · exact Or.inl rfl
      · contradiction
      · exact Or.inr rfl
  · refine ⟨1,?_⟩
    ext x
    change x∈({p}:Finset ℕ) ↔ x∈T
    simp only [mem_singleton]
    constructor
    · rintro rfl; exact hp
    · intro hx
      rcases hh x hx with rfl|rfl|rfl
      · rfl
      · contradiction
      · contradiction
  · refine ⟨6,?_⟩
    ext x
    change x∈({q,r}:Finset ℕ) ↔ x∈T
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro (rfl|rfl) <;> assumption
    · intro hx
      rcases hh x hx with rfl|rfl|rfl
      · contradiction
      · exact Or.inl rfl
      · exact Or.inr rfl
  · refine ⟨2,?_⟩
    ext x
    change x∈({q}:Finset ℕ) ↔ x∈T
    simp only [mem_singleton]
    constructor
    · rintro rfl; exact hq
    · intro hx
      rcases hh x hx with rfl|rfl|rfl
      · contradiction
      · rfl
      · contradiction
  · refine ⟨3,?_⟩
    ext x
    change x∈({r}:Finset ℕ) ↔ x∈T
    simp only [mem_singleton]
    constructor
    · rintro rfl; exact hr
    · intro hx
      rcases hh x hx with rfl|rfl|rfl
      · contradiction
      · contradiction
      · rfl
  · refine ⟨0,?_⟩
    ext x
    change x∈(∅:Finset ℕ) ↔ x∈T
    simp only [notMem_empty,false_iff]
    intro hx
    rcases hh x hx with rfl|rfl|rfl <;> contradiction

theorem supportTypes_injective (p q r : ℕ) (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) :
    Function.Injective (supportTypes p q r) := by
  intro i j h
  have hp := congrArg (fun T:Finset ℕ => p∈T) h
  have hq := congrArg (fun T:Finset ℕ => q∈T) h
  have hr := congrArg (fun T:Finset ℕ => r∈T) h
  fin_cases i <;> fin_cases j <;> simp [supportTypes, hpq,hpr,hqr,Ne.symm hpq,Ne.symm hpr,Ne.symm hqr] at hp hq hr ⊢

theorem inventory_filter (s : ℕ → Finset ℕ) (X : Finset ℕ) (p q r : ℕ)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) (hs : ∀ a∈X,s a⊆{p,q,r})
    (Q : Finset ℕ → Prop) [DecidablePred Q] :
    (X.filter (fun a=>Q (s a))).card =
      ∑ i : Fin 8, if Q (supportTypes p q r i) then (cls s X (supportTypes p q r i)).card else 0 := by
  classical
  let F := fun i : Fin 8 => if Q (supportTypes p q r i) then cls s X (supportTypes p q r i) else ∅
  have hd : ((univ : Finset (Fin 8)) : Set (Fin 8)).PairwiseDisjoint F := by
    intro i _ j _ hij
    change Disjoint (F i) (F j)
    dsimp [F]
    split <;> split <;> try simp
    exact cls_disjoint s X _ _ (fun he=>hij (supportTypes_injective p q r hpq hpr hqr he))
  have he : (univ : Finset (Fin 8)).biUnion F = X.filter (fun a=>Q (s a)) := by
    ext a
    simp only [mem_biUnion,mem_univ,true_and,mem_filter]
    constructor
    · rintro ⟨i,hi⟩
      dsimp [F] at hi
      split at hi
      · have h := mem_filter.mp hi
        exact ⟨h.1,h.2.symm ▸ ‹Q (supportTypes p q r i)›⟩
      · exact (notMem_empty a hi).elim
    · rintro ⟨ha,hQ⟩
      obtain ⟨i,hi⟩ := supportTypes_values p q r (s a) (hs a ha)
      refine ⟨i,?_⟩
      dsimp [F]
      rw [if_pos (hi.symm ▸ hQ)]
      exact mem_filter.mpr ⟨ha,hi.symm⟩
  rw [←he,card_biUnion hd]
  apply sum_congr rfl
  intro i _
  dsimp [F]
  split <;> simp

def C (s : ℕ → Finset ℕ) (X : Finset ℕ) (p q r : ℕ) (i : Fin 8) : ℕ :=
  (cls s X (supportTypes p q r i)).card

theorem inventory_total (s : ℕ → Finset ℕ) (X : Finset ℕ) (p q r : ℕ)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) (hs : ∀ a∈X,s a⊆{p,q,r}) :
    X.card = ThreeSupportCounts.total (C s X p q r 1) (C s X p q r 2) (C s X p q r 3)
       (C s X p q r 4) (C s X p q r 5) (C s X p q r 6) (C s X p q r 7) (C s X p q r 0) := by
  have h := inventory_filter s X p q r hpq hpr hqr hs (fun _=>True)
  simp only [filter_true,if_true,Fin.sum_univ_succ] at h
  unfold C ThreeSupportCounts.total
  simp [supportTypes] at h ⊢
  omega

theorem inventory_multis (s : ℕ → Finset ℕ) (X : Finset ℕ) (p q r : ℕ)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) (hs : ∀ a∈X,s a⊆{p,q,r}) :
    (multis s X).card = ThreeSupportCounts.Multi (C s X p q r 4) (C s X p q r 5)
      (C s X p q r 6) (C s X p q r 7) := by
  have h := inventory_filter s X p q r hpq hpr hqr hs (fun T=>2≤T.card)
  simp only [Fin.sum_univ_succ] at h
  unfold multis C ThreeSupportCounts.Multi
  simpa [supportTypes, hpq,hpr,hqr,Ne.symm hpq,Ne.symm hpr,Ne.symm hqr,card_insert_of_notMem,Nat.add_assoc] using h

theorem inventory_units (s : ℕ → Finset ℕ) (X : Finset ℕ) (p q r : ℕ) :
    (units s X).card = C s X p q r 0 := rfl

theorem inventory_primes (s : ℕ → Finset ℕ) (X : Finset ℕ) (p q r : ℕ)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) (hs : ∀ a∈X,s a⊆{p,q,r}) :
    (X.filter (fun a=>p∈s a)).card = C s X p q r 1+C s X p q r 4+C s X p q r 5+C s X p q r 7 ∧
    (X.filter (fun a=>q∈s a)).card = C s X p q r 2+C s X p q r 4+C s X p q r 6+C s X p q r 7 ∧
    (X.filter (fun a=>r∈s a)).card = C s X p q r 3+C s X p q r 5+C s X p q r 6+C s X p q r 7 := by
  have h1 := inventory_filter s X p q r hpq hpr hqr hs (fun T=>p∈T)
  have h2 := inventory_filter s X p q r hpq hpr hqr hs (fun T=>q∈T)
  have h3 := inventory_filter s X p q r hpq hpr hqr hs (fun T=>r∈T)
  simp only [Fin.sum_univ_succ] at h1 h2 h3
  unfold C
  simp [supportTypes,hpq,hpr,hqr,Ne.symm hpq,Ne.symm hpr,Ne.symm hqr,Nat.add_assoc] at h1 h2 h3 ⊢
  exact ⟨h1,h2,h3⟩

#print axioms inventory_total
#print axioms inventory_multis
#print axioms inventory_units
#print axioms inventory_primes
#print axioms supportTypes_values
#print axioms supportTypes_injective
#print axioms inventory_filter
end ThreeSupportInventory
