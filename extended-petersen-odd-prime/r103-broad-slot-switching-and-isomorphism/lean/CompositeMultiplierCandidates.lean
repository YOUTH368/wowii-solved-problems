/- SPDX-License-Identifier: MIT -/
import CompositeMixedGraphCount
import Mathlib.Data.Nat.Totient

namespace CompositeMultiplierCandidates
open Finset EPGOrbit EPGGraph
variable {n : ℕ} [NeZero n]

def foldLength (z : ZMod n) : ZMod n := if z∈positiveLengths n then z else -z

theorem fold_neg (hn:n%2=1) (z : ZMod n) : foldLength (-z)=foldLength z := by
  by_cases hz : z=0
  · subst z; simp
  · rcases positiveLengths_one_orientation hn hz with h|h
    · have hneg := positiveLengths_noOpposite z h
      simp [foldLength,h,hneg]
    · have hpos : z∉positiveLengths n := fun hp=>positiveLengths_noOpposite z hp h
      simp [foldLength,h,hpos]

def positiveUnits (n:ℕ) [NeZero n] : Finset (ZMod n)ˣ :=
  univ.filter fun u=>(u:ZMod n)∈positiveLengths n

theorem positiveUnits_card (h1:1 < n) (hn:n%2=1) :
    2*(positiveUnits n).card=n.totient := by
  classical
  let : Fact (1<n) := ⟨h1⟩
  let U:=positiveUnits n
  let N:=U.image (fun u=> -u)
  have hdis : Disjoint U N := by
    apply disjoint_left.mpr
    intro u hu he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    have hpos : (v:ZMod n)∈positiveLengths n := (mem_filter.mp hv).2
    exact positiveLengths_noOpposite (v:ZMod n) hpos (by simpa only [Units.val_neg] using (mem_filter.mp hu).2)
  have hcov : U∪N=univ := by
    ext u
    simp only [mem_univ,iff_true]
    rcases positiveLengths_one_orientation hn u.ne_zero with h|h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨-u,mem_filter.mpr ⟨mem_univ _,by simpa only [Units.val_neg] using h⟩,neg_neg _⟩))
  have hc : N.card=U.card := card_image_of_injective U neg_injective
  have h := card_union_of_disjoint hdis
  rw [hcov,card_univ,ZMod.card_units_eq_totient,hc] at h
  change 2*U.card=n.totient
  omega

def multiplierSet (u : (ZMod n)ˣ) (R : Finset (ZMod n)) : Finset (ZMod n) :=
  R.image fun x=>foldLength ((u:ZMod n)*x)

theorem multiplier_neg (hn:n%2=1) (u : (ZMod n)ˣ) (R : Finset (ZMod n)) :
    multiplierSet (-u) R=multiplierSet u R := by
  unfold multiplierSet
  simp only [Units.val_neg,neg_mul,fold_neg hn]

def candidateOf (u : (ZMod n)ˣ) (b : Bool) (R : Finset (ZMod n)) : Finset (ZMod n) :=
  if b then positiveLengths n \ multiplierSet u R else multiplierSet u R

def multiplierCandidates (R : Finset (ZMod n)) : Finset (Finset (ZMod n)) :=
  ((positiveUnits n).product (univ : Finset Bool)).image (fun x=>candidateOf x.1 x.2 R)

theorem multiplierCandidates_card (h1:1 < n) (hn:n%2=1) (R : Finset (ZMod n)) :
    (multiplierCandidates R).card ≤ n.totient := by
  unfold multiplierCandidates
  apply card_image_le.trans
  change ((positiveUnits n) ×ˢ (univ : Finset Bool)).card ≤ n.totient
  rw [card_product,card_univ,Fintype.card_bool,mul_comm,positiveUnits_card h1 hn]

theorem multiplierCandidates_mem (h1:1 < n) (hn:n%2=1) (R : Finset (ZMod n))
    (u : (ZMod n)ˣ) (b : Bool) : candidateOf u b R∈multiplierCandidates R := by
  let : Fact (1<n) := ⟨h1⟩
  rcases positiveLengths_one_orientation hn u.ne_zero with h|h
  · exact mem_image.mpr ⟨(u,b),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,mem_univ _⟩,rfl⟩
  · refine mem_image.mpr ⟨(-u,b),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩,?_⟩
    · simpa only [Units.val_neg] using h
    · change candidateOf (-u) b R=candidateOf u b R
      unfold candidateOf
      rw [multiplier_neg hn]

#print axioms fold_neg
#print axioms positiveUnits_card
#print axioms multiplier_neg
#print axioms multiplierCandidates_card
#print axioms multiplierCandidates_mem
end CompositeMultiplierCandidates
