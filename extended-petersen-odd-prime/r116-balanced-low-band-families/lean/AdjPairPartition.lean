/- SPDX-License-Identifier: MIT -/
import AdjPairGrouping

namespace AdjPairPartition
open Finset AdjPairGrouping

def label {k : ℕ} (i : Fin k) (b : Bool) : Fin (2*k) :=
    ⟨2*i.val+(if b then 1 else 0),by cases b <;> simp; omega⟩

theorem label_inj {k : ℕ} (i j : Fin k) (b c : Bool)
    (he : label i b=label j c) : i=j ∧ b=c := by
  have hv := congrArg Fin.val he
  dsimp [label] at hv
  cases b <;> cases c <;> simp at hv ⊢ <;> first | exact Fin.ext (by omega) | omega

theorem label_onto {k : ℕ} (a : Fin (2*k)) : ∃ i b, label i b=a := by
  let i : Fin k := ⟨a.val/2,by omega⟩
  let b := decide (a.val%2=1)
  refine ⟨i,b,Fin.ext ?_⟩
  dsimp [label,i,b]
  split <;> simp_all <;> omega

noncomputable def labelEquiv (k : ℕ) : (Fin k × Bool) ≃ Fin (2*k) :=
    Equiv.ofBijective (fun p => label p.1 p.2)
      ⟨fun p q he => Prod.ext (label_inj _ _ _ _ he).1 (label_inj _ _ _ _ he).2,
        fun a => by obtain ⟨i,b,h⟩:=label_onto a;exact ⟨(i,b),h⟩⟩

def colorOf {k : ℕ} (S : Finset (Fin (2*k))) (i : Fin k) (b : Bool) : Bool :=
    decide (label i b ∈ S)

theorem score_balance {k : ℕ} (S : Finset (Fin (2*k))) (hS : S.card=k) :
    ∑ i,score (colorOf S) i=k := by
  have h := Fintype.sum_equiv (labelEquiv k)
    (fun p => if label p.1 p.2 ∈ S then (1:ℕ) else 0)
    (fun a => if a ∈ S then (1:ℕ) else 0) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool] at h
  have hR : (∑ a : Fin (2*k), if a∈S then (1:ℕ) else 0)=k := by rw [← card_eq_sum_ite (subset_univ S),hS]
  rw [hR] at h
  simpa [score,colorOf,add_comm] using h

def reps {k : ℕ} (p : Fin k→Fin k) : Finset (Fin k) :=
    univ.filter (fun i => i<p i)

def block {k : ℕ} (p : Fin k→Fin k) (i : Fin k) : Finset (Fin (2*k)) :=
    ({i,p i} ×ˢ (univ : Finset Bool)).image (fun q => label q.1 q.2)

theorem mem_block {k : ℕ} (p : Fin k→Fin k) (i j : Fin k) (b : Bool) :
    label j b ∈ block p i ↔ j=i ∨ j=p i := by
  constructor
  · intro h
    obtain ⟨⟨l,c⟩,hl,he⟩:=mem_image.mp h
    obtain ⟨hlt,_⟩:=mem_product.mp hl
    have hej := (label_inj l j c b he).1
    subst l
    simpa using hlt
  · intro h
    exact mem_image.mpr ⟨(j,b),mem_product.mpr ⟨by simpa using h,mem_univ _⟩,rfl⟩

theorem block_card {k : ℕ} (p : Fin k→Fin k) (i : Fin k) (hi : p i≠i) :
    (block p i).card=4 := by
  unfold block
  rw [card_image_of_injective _ (fun a b he=>Prod.ext (label_inj _ _ _ _ he).1 (label_inj _ _ _ _ he).2)]
  rw [card_product,card_insert_of_notMem (by simpa [mem_singleton] using Ne.symm hi)]
  simp

theorem block_balance {k : ℕ} (p : Fin k→Fin k) (i : Fin k) (hi : p i≠i)
    (S : Finset (Fin (2*k))) (hs : score (colorOf S) i + score (colorOf S) (p i)=2) :
    ((block p i).filter (·∈S)).card=2 := by
  have hEq : (block p i).filter (·∈S) =
      (({i,p i} ×ˢ (univ : Finset Bool)).filter (fun q => label q.1 q.2∈S)).image (fun q=>label q.1 q.2) := by
    ext x
    simp only [mem_filter,block,mem_image]
    aesop
  rw [hEq,card_image_of_injective _ (fun a b he=>Prod.ext (label_inj _ _ _ _ he).1 (label_inj _ _ _ _ he).2)]
  have hC : (({i,p i} ×ˢ (univ : Finset Bool)).filter (fun q=>label q.1 q.2∈S)).card =
      ∑ q ∈ ({i,p i} ×ˢ (univ : Finset Bool)), if label q.1 q.2∈S then (1:ℕ) else 0 := by
    exact natCast_card_filter (R:=ℕ) _ _
  rw [hC]
  rw [sum_product]
  simp only [Fintype.sum_bool, sum_insert (show i∉({p i}:Finset (Fin k)) by simpa using Ne.symm hi), sum_singleton]
  simpa [score,colorOf,add_comm,add_left_comm,add_assoc] using hs

theorem block_disjoint {k : ℕ} (p : Fin k→Fin k) (hinv : Function.Involutive p)
    (i j : Fin k) (hi : i∈reps p) (hj : j∈reps p) (hne : i≠j) :
    Disjoint (block p i) (block p j) := by
  rw [disjoint_left]
  intro a ha hb
  obtain ⟨l,c,rfl⟩:=label_onto a
  have hI := (mem_block p i l c).mp ha
  have hJ := (mem_block p j l c).mp hb
  have hli : i<p i := (mem_filter.mp hi).2
  have hlj : j<p j := (mem_filter.mp hj).2
  rcases hI with hI|hI <;> rcases hJ with hJ|hJ
  · exact hne (hI.symm.trans hJ)
  · have he : i=p j := hI.symm.trans hJ
    have he' : p i=j := by rw [he,hinv j]
    rw [he'] at hli
    exact lt_asymm hli (he ▸ hlj)
  · have he : j=p i := hJ.symm.trans hI
    have he' : p j=i := by rw [he,hinv i]
    rw [he'] at hlj
    exact lt_asymm hlj (he ▸ hli)
  · exact hne (hinv.injective (hI.symm.trans hJ))

theorem rep_cover {k : ℕ} (p : Fin k→Fin k) (hinv : Function.Involutive p)
    (hn : ∀ i,p i≠i) (a : Fin (2*k)) : ∃ i∈reps p, a∈block p i := by
  obtain ⟨i,b,rfl⟩:=label_onto a
  rcases lt_or_gt_of_ne (Ne.symm (hn i)) with h|h
  · exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,(mem_block p i i b).mpr (Or.inl rfl)⟩
  · exact ⟨p i,mem_filter.mpr ⟨mem_univ _,by rw [hinv i];exact h⟩,
      (mem_block p (p i) i b).mpr (Or.inr (hinv i).symm)⟩

/-- Concrete partition of every balanced direction set into adjacent-pair
quartets (0-based labels; actual cyclic lengths are label.val+1). -/
theorem balanced_partition {k : ℕ} (hk : Even k) (S : Finset (Fin (2*k))) (hS:S.card=k) :
    ∃ p : Fin k→Fin k, Function.Involutive p ∧ (∀ i,p i≠i) ∧
      (∀ i∈reps p,(block p i).card=4 ∧ ((block p i).filter (·∈S)).card=2) ∧
      (∀ i∈reps p, ∀ j∈reps p, i≠j → Disjoint (block p i) (block p j)) ∧
      ∀ a,∃ i∈reps p,a∈block p i := by
  obtain ⟨p,hinv,hn,hs⟩:=pairing hk (colorOf S) (score_balance S hS)
  exact ⟨p,hinv,hn,fun i _=>⟨block_card p i (hn i),block_balance p i (hn i) S (hs i)⟩,
    fun i hi j hj hne=>block_disjoint p hinv i j hi hj hne,rep_cover p hinv hn⟩

#print axioms label_inj
#print axioms label_onto
#print axioms score_balance
#print axioms mem_block
#print axioms block_card
#print axioms block_balance
#print axioms block_disjoint
#print axioms rep_cover
#print axioms balanced_partition
end AdjPairPartition
