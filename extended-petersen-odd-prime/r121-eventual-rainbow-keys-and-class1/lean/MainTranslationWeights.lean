/- SPDX-License-Identifier: MIT -/
import TranslationDegrees

namespace MainTranslationWeights
open Finset TranslationDegrees

variable {G T : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T]

/-- All original block translates that avoid the reserved vertex set. -/
def allowed (U R : Finset G) : Finset G := univ.filter (fun g=>Disjoint R (shifted U g))

def blocked (U R : Finset G) : Finset G := R.biUnion (fun x=>hit U x)

theorem allowed_mem (U R : Finset G) (g : G) :
    g∈allowed U R ↔ shifted U g⊆Rᶜ := by
  rw [allowed,mem_filter]
  constructor
  · rintro ⟨_,hd⟩
    intro x hx
    exact mem_compl.mpr (fun hr=>(disjoint_left.mp hd) hr hx)
  · intro h
    exact ⟨mem_univ _,disjoint_left.mpr (fun x hr hx=>(mem_compl.mp (h hx)) hr)⟩

theorem allowed_compl (U R : Finset G) : allowed U R=(blocked U R)ᶜ := by
  ext g
  rw [allowed,mem_filter,mem_compl]
  constructor
  · rintro ⟨_,hd⟩ h
    obtain ⟨x,hx,hg⟩:=mem_biUnion.mp h
    exact (disjoint_left.mp hd) hx ((mem_filter.mp hg).2)
  · intro h
    refine ⟨mem_univ _,disjoint_left.mpr ?_⟩
    intro x hx hg
    exact h (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hg⟩⟩)

theorem blocked_card_le (U R : Finset G) : (blocked U R).card≤R.card*U.card := by
  unfold blocked
  apply card_biUnion_le_card_mul
  intro x _
  rw [hit_card]

theorem allowed_card_lower (U R : Finset G) :
    Fintype.card G ≤ (allowed U R).card+R.card*U.card := by
  rw [allowed_compl,card_compl]
  have hb:=blocked_card_le U R
  omega

theorem allowed_three_quarters (U R : Finset G) (hU : U.card≤8) (hR : 32*R.card≤Fintype.card G) :
    3*Fintype.card G≤4*(allowed U R).card := by
  have hL:=allowed_card_lower U R
  have hM:=Nat.mul_le_mul_left R.card hU
  omega

theorem allowed_three_quarters_real (U R : Finset G) (hU : U.card≤8)
    (hR : (R.card:ℝ)≤(Fintype.card G:ℝ)/32) :
    3*Fintype.card G≤4*(allowed U R).card := by
  apply allowed_three_quarters U R hU
  exact_mod_cast (show (32:ℝ)*R.card≤Fintype.card G by linarith)

def weight (U R : Finset G) : ℚ := 1/(allowed U R).card

theorem weight_nonneg (U R : Finset G) : 0≤weight U R := by
  unfold weight
  positivity

theorem allowed_positive (U R : Finset G) (hn : 0<Fintype.card G) (hU : U.card≤8)
    (hR : 32*R.card≤Fintype.card G) : 0<(allowed U R).card := by
  have := allowed_three_quarters U R hU hR
  omega

theorem weight_upper (U R : Finset G) (_hn : 0<Fintype.card G) (hU : U.card≤8)
    (hR : 32*R.card≤Fintype.card G) : weight U R≤4/(3*(Fintype.card G:ℚ)) := by
  have hL:=allowed_three_quarters U R hU hR
  have hPos : 0<((allowed U R).card:ℚ) := by exact_mod_cast allowed_positive U R _hn hU hR
  have hn' : 0<3*(Fintype.card G:ℚ) := by positivity
  unfold weight
  apply (div_le_div_iff₀ hPos hn').mpr
  have hh : (3:ℚ)*Fintype.card G≤4*(allowed U R).card := by exact_mod_cast hL
  simpa using hh

/-- Each tag receives exactly unit total weight across its allowed main
translations. -/
theorem tag_weight (U R : Finset G) (hn : 0<Fintype.card G) (hU : U.card≤8)
    (hR : 32*R.card≤Fintype.card G) :
    ∑ _g∈allowed U R,weight U R=1 := by
  have hpos : ((allowed U R).card:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt (allowed_positive U R hn hU hR))
  rw [sum_const, nsmul_eq_mul]
  unfold weight
  field_simp

def hitAllowed (U R : Finset G) (x : G) : Finset G := (allowed U R)∩hit U x

def pairAllowed (U R : Finset G) (x y : G) : Finset G := (allowed U R)∩hitPair U x y

theorem hitAllowed_card (U R : Finset G) (x : G) : (hitAllowed U R x).card≤U.card :=
  (card_le_card inter_subset_right).trans_eq (hit_card U x)

theorem pairAllowed_card (U R : Finset G) (x y : G) :
    (pairAllowed U R x y).card≤(hitPair U x y).card := card_le_card inter_subset_right

/-- Actual weighted incidence sum over allowed translation occurrences. -/
theorem hit_weight_sum (U R : Finset G) (x : G) :
    ∑ g∈allowed U R,(if x∈shifted U g then weight U R else 0)=
      ((hitAllowed U R x).card:ℚ)*weight U R := by
  have hEq : (allowed U R).filter (fun g=>x∈shifted U g)=hitAllowed U R x := by
    ext g
    simp [hitAllowed,hit]
  rw [←sum_filter,hEq,sum_const,nsmul_eq_mul]

theorem pair_weight_sum (U R : Finset G) (x y : G) :
    ∑ g∈allowed U R,(if x∈shifted U g ∧ y∈shifted U g then weight U R else 0)=
      ((pairAllowed U R x y).card:ℚ)*weight U R := by
  have hEq : (allowed U R).filter (fun g=>x∈shifted U g ∧ y∈shifted U g)=pairAllowed U R x y := by
    ext g
    simp [pairAllowed,hitPair]
  rw [←sum_filter,hEq,sum_const,nsmul_eq_mul]

def pointLoad (U : T→Finset G) (R : Finset G) (x : G) : ℚ :=
  ∑ t,((hitAllowed (U t) R x).card:ℚ)*weight (U t) R

def pairLoad (U : T→Finset G) (R : Finset G) (x y : G) : ℚ :=
  ∑ t,((pairAllowed (U t) R x y).card:ℚ)*weight (U t) R

omit [DecidableEq T] in
theorem pointLoad_sum (U : T→Finset G) (R : Finset G) (x : G) :
    pointLoad U R x=∑ t,∑ g∈allowed (U t) R,
      (if x∈shifted (U t) g then weight (U t) R else 0) := by
  unfold pointLoad
  apply sum_congr rfl
  intro t _
  exact (hit_weight_sum _ _ _).symm

omit [DecidableEq T] in
theorem pairLoad_sum (U : T→Finset G) (R : Finset G) (x y : G) :
    pairLoad U R x y=∑ t,∑ g∈allowed (U t) R,
      (if x∈shifted (U t) g ∧ y∈shifted (U t) g then weight (U t) R else 0) := by
  unfold pairLoad
  apply sum_congr rfl
  intro t _
  exact (pair_weight_sum _ _ _ _).symm

omit [DecidableEq T] in
theorem pointLoad_upper (U : T→Finset G) (R : Finset G) (x : G)
    (hn : 0<Fintype.card G) (hU : ∀ t,(U t).card≤8)
    (hR : 32*R.card≤Fintype.card G) (hSum : 2*(∑ t,(U t).card)≤Fintype.card G) :
    pointLoad U R x≤2/3 := by
  have hn' : 0<(Fintype.card G:ℚ) := by exact_mod_cast hn
  have hsum' : 2*(∑ t,((U t).card:ℚ))≤Fintype.card G := by exact_mod_cast hSum
  calc
    _ ≤ ∑ t,((U t).card:ℚ)*(4/(3*(Fintype.card G:ℚ))) := by
      apply sum_le_sum
      intro t _
      apply mul_le_mul
      · exact_mod_cast hitAllowed_card (U t) R x
      · exact weight_upper _ _ hn (hU t) hR
      · exact weight_nonneg _ _
      · positivity
    _ = (∑ t,((U t).card:ℚ))*(4/(3*(Fintype.card G:ℚ))) := (sum_mul _ _ _).symm
    _ ≤ 2/3 := by
      field_simp
      linarith

theorem pairLoad_codegree (U : T→Finset G) (R : Finset G) (x y : G)
    (hn : 0<Fintype.card G) (hU : ∀ t,(U t).card≤8)
    (hR : 32*R.card≤Fintype.card G) :
    pairLoad U R x y≤(pointCodegree U x y:ℚ)*(4/(3*(Fintype.card G:ℚ))) := by
  unfold pairLoad pointCodegree
  rw [tagged_card,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro t _
  apply mul_le_mul
  · exact_mod_cast pairAllowed_card (U t) R x y
  · exact weight_upper _ _ hn (hU t) hR
  · exact weight_nonneg _ _
  · positivity

theorem pairLoad_active (U : T→Finset G) (R : Finset G) (x y : G)
    (hn : 0<Fintype.card G) (hU : ∀ t,(U t).card≤8)
    (hR : 32*R.card≤Fintype.card G) :
    pairLoad U R x y≤(32*(active U (y-x)).card:ℚ)/(3*(Fintype.card G:ℚ)) := by
  have hc : (pointCodegree U x y:ℚ)≤8*(active U (y-x)).card := by exact_mod_cast pointCodegree_le U 8 hU x y
  calc
    _ ≤ (pointCodegree U x y:ℚ)*(4/(3*(Fintype.card G:ℚ))) := pairLoad_codegree U R x y hn hU hR
    _ ≤ (8*(active U (y-x)).card:ℚ)*(4/(3*(Fintype.card G:ℚ))) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem tagPointLoad_upper (U R : Finset G) (x : G)
    (hn : 0<Fintype.card G) (hU : U.card≤8) (hR : 32*R.card≤Fintype.card G) :
    ((hitAllowed U R x).card:ℚ)*weight U R≤32/(3*(Fintype.card G:ℚ)) := by
  have hc : ((hitAllowed U R x).card:ℚ)≤8 := by exact_mod_cast (hitAllowed_card U R x).trans hU
  calc
    _ ≤ 8*(4/(3*(Fintype.card G:ℚ))) :=
      mul_le_mul hc (weight_upper U R hn hU hR) (weight_nonneg U R) (by norm_num)
    _ = _ := by ring

#print axioms allowed_mem
#print axioms allowed_compl
#print axioms blocked_card_le
#print axioms allowed_card_lower
#print axioms allowed_three_quarters
#print axioms allowed_three_quarters_real
#print axioms allowed_positive
#print axioms weight_upper
#print axioms tag_weight
#print axioms hitAllowed_card
#print axioms pairAllowed_card
#print axioms hit_weight_sum
#print axioms pair_weight_sum
#print axioms pointLoad_sum
#print axioms pairLoad_sum
#print axioms pointLoad_upper
#print axioms pairLoad_codegree
#print axioms pairLoad_active
#print axioms tagPointLoad_upper
end MainTranslationWeights
