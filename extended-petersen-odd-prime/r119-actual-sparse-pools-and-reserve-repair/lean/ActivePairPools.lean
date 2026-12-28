/- SPDX-License-Identifier: MIT -/
import OddLocalDecomposition

namespace ActivePairPools
open Finset AdjPairPartition AdjPairGrouping OddAbsorberActual OddAbsorberMatching OddAbsorberResidual

def bucket {k : ℕ} (P : Finset (Fin k)) (color : Fin k→Bool→Bool) (r : ℕ) : Finset (Fin k) :=
  P.filter (fun i=>score color i=r)

theorem mem_bucket {k : ℕ} {P : Finset (Fin k)} {color : Fin k→Bool→Bool} {r : ℕ} {i : Fin k} :
    i∈bucket P color r ↔ i∈P ∧ score color i=r := by
  simp [bucket]

theorem bucket_counts {k : ℕ} (P : Finset (Fin k)) (color : Fin k→Bool→Bool)
    (hbal : ∑ i∈P,score color i=P.card) :
    (bucket P color 0).card=(bucket P color 2).card ∧
      (bucket P color 0).card+(bucket P color 1).card+(bucket P color 2).card=P.card := by
  have hcount : ∑ i∈P,
      ((if score color i=0 then 1 else 0)+(if score color i=1 then 1 else 0)+(if score color i=2 then 1 else 0) : ℕ) = P.card := by
    calc
      _ = ∑ _i∈P, (1:ℕ) := by
        apply sum_congr rfl
        intro i _
        have hi := score_le color i
        split <;> split <;> split <;> omega
      _ = P.card := by simp
  simp only [sum_add_distrib,sum_boole] at hcount
  change (bucket P color 0).card+(bucket P color 1).card+(bucket P color 2).card=P.card at hcount
  have hsum : ∑ i∈P, score color i =
      ∑ i∈P, ((if score color i=1 then 1 else 0)+2*(if score color i=2 then 1 else 0) : ℕ) := by
    apply sum_congr rfl
    intro i _
    have hi := score_le color i
    split <;> split <;> omega
  simp only [sum_add_distrib,←mul_sum,sum_boole] at hsum
  change (∑ i∈P, score color i)=(bucket P color 1).card+2*(bucket P color 2).card at hsum
  rw [hbal] at hsum
  exact ⟨by omega,hcount⟩

theorem mixed_even {k : ℕ} (P : Finset (Fin k)) (color : Fin k→Bool→Bool)
    (hbal : ∑ i∈P,score color i=P.card) (he : Even P.card) :
    Even (bucket P color 1).card := by
  obtain ⟨ha,hb⟩:=bucket_counts P color hbal
  obtain ⟨n,hn⟩:=he
  exact ⟨n-(bucket P color 0).card,by omega⟩

theorem bucket_disjoint {k : ℕ} (P : Finset (Fin k)) (color : Fin k→Bool→Bool)
    (r s : ℕ) (hne : r≠s) : Disjoint (bucket P color r) (bucket P color s) := by
  rw [disjoint_left]
  intro i hi hj
  exact hne ((mem_bucket.mp hi).2.symm.trans (mem_bucket.mp hj).2)

theorem bucket_union {k : ℕ} (P : Finset (Fin k)) (color : Fin k→Bool→Bool) :
    bucket P color 0∪bucket P color 1∪bucket P color 2=P := by
  ext i
  simp only [mem_union,mem_bucket]
  constructor
  · rintro ((⟨hi,_⟩|⟨hi,_⟩)|⟨hi,_⟩) <;> exact hi
  · intro hi
    have hh:score color i=0 ∨ score color i=1 ∨ score color i=2 := by have := score_le color i; omega
    rcases hh with h|h|h
    · exact Or.inl (Or.inl ⟨hi,h⟩)
    · exact Or.inl (Or.inr ⟨hi,h⟩)
    · exact Or.inr ⟨hi,h⟩

def poolDir {k : ℕ} (P : Finset (Fin k)) : Finset (Fin (2*k)) :=
  (P ×ˢ (univ : Finset Bool)).image (fun q=>label q.1 q.2)

theorem mem_poolDir_label {k : ℕ} (P : Finset (Fin k)) (i : Fin k) (b : Bool) :
    label i b∈poolDir P ↔ i∈P := by
  constructor
  · intro h
    obtain ⟨⟨j,c⟩,hj,he⟩:=mem_image.mp h
    obtain ⟨hP,_⟩:=mem_product.mp hj
    have he':j=i := (label_inj _ _ _ _ he).1
    exact he' ▸ hP
  · intro hi
    exact mem_image.mpr ⟨(i,b),mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩

theorem poolDir_card {k : ℕ} (P : Finset (Fin k)) : (poolDir P).card=2*P.card := by
  unfold poolDir
  rw [card_image_of_injective _ (fun a b he=>Prod.ext (label_inj _ _ _ _ he).1 (label_inj _ _ _ _ he).2),card_product]
  simp [Nat.mul_comm]

theorem poolDir_union {k : ℕ} (P Q : Finset (Fin k)) : poolDir (P∪Q)=poolDir P∪poolDir Q := by
  ext a
  obtain ⟨i,b,rfl⟩:=label_onto a
  simp [mem_poolDir_label]

theorem poolDir_disjoint {k : ℕ} (P Q : Finset (Fin k)) (hd : Disjoint P Q) :
    Disjoint (poolDir P) (poolDir Q) := by
  rw [disjoint_left] at hd ⊢
  intro a ha hb
  obtain ⟨i,b,rfl⟩:=label_onto a
  exact hd ((mem_poolDir_label P i b).mp ha) ((mem_poolDir_label Q i b).mp hb)

theorem poolDir_compl {k : ℕ} (P : Finset (Fin k)) : poolDir Pᶜ=(poolDir P)ᶜ := by
  ext a
  obtain ⟨i,b,rfl⟩:=label_onto a
  simp [mem_poolDir_label]

theorem removed_pool {k : ℕ} (top x y : Fin k) :
    poolDir (removedPairs top x y)=removedLabels top x y := by
  ext a
  obtain ⟨i,b,rfl⟩:=label_onto a
  rw [mem_poolDir_label,removedLabel_iff]

theorem remaining_pool {k : ℕ} (top x y : Fin k) :
    poolDir (remainingPairs top x y)=(removedLabels top x y)ᶜ := by
  rw [remainingPairs,poolDir_compl,removed_pool]

/-- The total color score over any pool equals the number of actual
selected labels among the original directions of that pool. -/
theorem score_sum_pool {k : ℕ} (P : Finset (Fin k)) (S : Finset (Fin (2*k))) :
    ∑ i∈P, score (colorOf S) i = ((poolDir P).filter (·∈S)).card := by
  have hEq : (poolDir P).filter (·∈S) =
      ((P ×ˢ (univ : Finset Bool)).filter (fun q=>label q.1 q.2∈S)).image (fun q=>label q.1 q.2) := by
    ext z
    simp only [mem_filter,poolDir,mem_image]
    aesop
  rw [hEq,card_image_of_injective _ (fun a b he=>Prod.ext (label_inj _ _ _ _ he).1 (label_inj _ _ _ _ he).2)]
  have hC : ((P ×ˢ (univ : Finset Bool)).filter (fun q=>label q.1 q.2∈S)).card =
      ∑ q∈(P ×ˢ (univ : Finset Bool)), if label q.1 q.2∈S then (1:ℕ) else 0 :=
    natCast_card_filter (R:=ℕ) _ _
  rw [hC,sum_product]
  simp only [Fintype.sum_bool]
  apply sum_congr rfl
  intro i _
  simp [score,colorOf,add_comm]

theorem remaining_balance {k : ℕ} (top x y : Fin k) (hxy : x < y) (hyt : y < top)
    (p : Fin 6→Fin 6) (hp : Function.Bijective p) (S : Finset (Fin (2*k))) (hS : S.card=k)
    (hc : ∀ i,localLabel top x y (p i)∈S ↔ i.val%2=0) :
    ∑ i∈remainingPairs top x y, score (colorOf S) i=(remainingPairs top x y).card := by
  rw [score_sum_pool,remaining_pool,remainingPairs_card top x y hxy hyt]
  have he : ((removedLabels top x y)ᶜ).filter (·∈S)=S\removedLabels top x y := by
    ext a
    simp [and_comm]
  rw [he]
  have hs := card_sdiff_add_card_inter S (removedLabels top x y)
  rw [removed_color_card top x y hxy hyt p hp S hc,hS] at hs
  omega

theorem remaining_pool_counts {k : ℕ} (hk : Odd k) (top x y : Fin k) (hxy : x < y) (hyt : y < top)
    (p : Fin 6→Fin 6) (hp : Function.Bijective p) (S : Finset (Fin (2*k))) (hS : S.card=k)
    (hc : ∀ i,localLabel top x y (p i)∈S ↔ i.val%2=0) :
    let P:=remainingPairs top x y
    (bucket P (colorOf S) 0).card=(bucket P (colorOf S) 2).card ∧
      Even (bucket P (colorOf S) 1).card ∧
      bucket P (colorOf S) 0∪bucket P (colorOf S) 1∪bucket P (colorOf S) 2=P := by
  have hb:=remaining_balance top x y hxy hyt p hp S hS hc
  have he : Even (remainingPairs top x y).card := by
    rw [remainingPairs_card top x y hxy hyt]
    obtain ⟨n,hn⟩:=hk
    have hlt : x.val < y.val := hxy
    have hlt' : y.val < top.val := hyt
    have ht:=top.isLt
    exact ⟨n-1,by omega⟩
  exact ⟨(bucket_counts _ _ hb).1,mixed_even _ _ hb he,bucket_union _ _⟩

#print axioms bucket_counts
#print axioms mixed_even
#print axioms bucket_disjoint
#print axioms bucket_union
#print axioms mem_poolDir_label
#print axioms poolDir_card
#print axioms poolDir_union
#print axioms poolDir_disjoint
#print axioms poolDir_compl
#print axioms removed_pool
#print axioms remaining_pool
#print axioms score_sum_pool
#print axioms remaining_balance
#print axioms remaining_pool_counts
end ActivePairPools
