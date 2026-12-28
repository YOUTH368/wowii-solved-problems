/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic
import Mathlib.Data.Finset.Prod

namespace TranslationDegrees
open Finset
open scoped BigOperators
variable {G T : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T]

/-- Edge occurrences are indexed by tag × translation. Equal geometric
supports from different translations retain their multiplicity. -/
def shifted (U : Finset G) (g : G) : Finset G := U.image (g+·)

def hit (U : Finset G) (x : G) : Finset G :=
  univ.filter (fun g=>x∈shifted U g)

def hitPair (U : Finset G) (x y : G) : Finset G :=
  univ.filter (fun g=>x∈shifted U g ∧ y∈shifted U g)

/-- There is one translation containing a prescribed vertex for each
point of the original support. -/
theorem hit_eq_image (U : Finset G) (x : G) : hit U x=U.image (x-·) := by
  ext g
  simp only [hit,shifted,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨u,hu,by rw [←he];abel⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,by abel⟩

theorem hit_card (U : Finset G) (x : G) : (hit U x).card=U.card := by
  rw [hit_eq_image,card_image_of_injective]
  intro a b h
  exact sub_right_inj.mp h

theorem hitPair_subset (U : Finset G) (x y : G) : hitPair U x y⊆hit U x := by
  intro g hg
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2.1⟩

def HasDifference (U : Finset G) (δ : G) : Prop :=
  ∃ a∈U,∃ b∈U,b-a=δ

instance (U : Finset G) (δ : G) : Decidable (HasDifference U δ) := by
  unfold HasDifference
  infer_instance

theorem hitPair_active (U : Finset G) (x y g : G) (hg : g∈hitPair U x y) :
    HasDifference U (y-x) := by
  obtain ⟨hx,hy⟩:=(mem_filter.mp hg).2
  obtain ⟨a,ha,he⟩:=mem_image.mp hx
  obtain ⟨b,hb,hf⟩:=mem_image.mp hy
  exact ⟨a,ha,b,hb,by rw [←he,←hf];abel⟩

theorem hitPair_empty_of_inactive (U : Finset G) (x y : G)
    (h : ¬HasDifference U (y-x)) : hitPair U x y=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro g hg
  exact h (hitPair_active U x y g hg)

/-- Exact count of occurrences when retaining disjoint tag fibers. -/
def tagged (F : T→Finset G) : Finset (T×G) :=
  univ.biUnion (fun t=> (F t).image (Prod.mk t))

omit [AddCommGroup G] [Fintype G] in
theorem tagged_mem (F : T→Finset G) (p : T×G) :
    p∈tagged F ↔ p.2∈F p.1 := by
  rcases p with ⟨t,g⟩
  simp [tagged]

omit [AddCommGroup G] [Fintype G] in
theorem tagged_card (F : T→Finset G) : (tagged F).card=∑ t,(F t).card := by
  unfold tagged
  rw [card_biUnion]
  · apply sum_congr rfl
    intro t _
    exact card_image_of_injective _ (fun a b he=>congrArg Prod.snd he)
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,_,hea⟩:=mem_image.mp hp
    obtain ⟨b,_,heb⟩:=mem_image.mp hq
    exact hij (congrArg Prod.fst (hea.trans heb.symm))

def tagDegree (_U : T→Finset G) (t : T) : ℕ := (univ : Finset (T×G)).filter (fun p=>p.1=t) |>.card

def pointDegree (U : T→Finset G) (x : G) : ℕ := (tagged (fun t=>hit (U t) x)).card

def tagPointCodegree (U : T→Finset G) (t : T) (x : G) : ℕ := (hit (U t) x).card

def pointCodegree (U : T→Finset G) (x y : G) : ℕ := (tagged (fun t=>hitPair (U t) x y)).card

def active (U : T→Finset G) (δ : G) : Finset T :=
  univ.filter (fun t=>HasDifference (U t) δ)

omit [AddCommGroup G] in
theorem tagDegree_eq (U : T→Finset G) (t : T) : tagDegree U t=Fintype.card G := by
  have he : ((univ : Finset (T×G)).filter (fun p=>p.1=t))=(univ : Finset G).image (Prod.mk t) := by
    ext p
    rcases p with ⟨u,g⟩
    simp [eq_comm]
  unfold tagDegree
  rw [he,card_image_of_injective _ (fun a b h=>congrArg Prod.snd h),card_univ]

theorem pointDegree_eq (U : T→Finset G) (x : G) :
    pointDegree U x=∑ t,(U t).card := by
  unfold pointDegree
  rw [tagged_card]
  exact sum_congr rfl (fun t _=>hit_card (U t) x)

omit [Fintype T] [DecidableEq T] in
theorem tagPointCodegree_eq (U : T→Finset G) (t : T) (x : G) :
    tagPointCodegree U t x=(U t).card := hit_card _ _

/-- Pair codegree is controlled by the number of blocks exhibiting the
target difference. This is a deterministic bridge from difference
sparsity to the translated multihypergraph hypotheses. -/
theorem pointCodegree_le (U : T→Finset G) (M : ℕ) (hM : ∀ t,(U t).card≤M) (x y : G) :
    pointCodegree U x y≤M*(active U (y-x)).card := by
  unfold pointCodegree
  rw [tagged_card]
  have hone (t : T) : (hitPair (U t) x y).card ≤ (if t∈active U (y-x) then M else 0) := by
    by_cases ha : t∈active U (y-x)
    · rw [if_pos ha]
      exact (card_le_card (hitPair_subset _ _ _)).trans ((hit_card _ _).trans_le (hM t))
    · rw [if_neg ha]
      have hn : ¬HasDifference (U t) (y-x) := by
        intro h
        exact ha (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [hitPair_empty_of_inactive _ _ _ hn,card_empty]
  calc
    _ ≤ ∑ t,if t∈active U (y-x) then M else 0 := sum_le_sum (fun t _=>hone t)
    _ = ∑ t∈active U (y-x),M := by simp
    _ = M*(active U (y-x)).card := by simp [Nat.mul_comm]

#print axioms hit_eq_image
#print axioms hit_card
#print axioms hitPair_active
#print axioms hitPair_empty_of_inactive
#print axioms tagged_mem
#print axioms tagged_card
#print axioms tagDegree_eq
#print axioms pointDegree_eq
#print axioms tagPointCodegree_eq
#print axioms pointCodegree_le
end TranslationDegrees
