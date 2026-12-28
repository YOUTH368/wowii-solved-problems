/- SPDX-License-Identifier: MIT -/
import PrimaryInventory
import Mathlib.Algebra.BigOperators.Ring.Nat
namespace PrimarySelected
open Finset ThreeMClassCount PrimaryInventory
def D' (t:ℕ) (X:Finset ℕ):=X∩D t
def A' (t m:ℕ) (X:Finset ℕ):=X∩A t m
def C' (t m:ℕ) (X:Finset ℕ):=X∩C t m
def B' (t:ℕ) (X:Finset ℕ):=X∩B t
def U' (t:ℕ) (X:Finset ℕ):=X∩U t
def cf (t:ℕ) (X:Finset ℕ) (d:ℕ):=X∩cl t d
def oddSel (t:ℕ) (X:Finset ℕ):=(J t).filter (fun d=>(cf t X d).card%2=1)
def fullOdd (t:ℕ) (X:Finset ℕ):=(oddSel t X).filter (fun d=>cl t d⊆X)
def hostOdd (t:ℕ):=(J t).filter (fun d=>(cl t d).card%2=1)
def Q (t:ℕ):=((J t).filter (fun d=>((t/d).totient/2)%2=1)).card
theorem cf_disjoint {m : ℕ} {X : Finset ℕ} {d e : ℕ} (he : d≠e) :
    Disjoint (cf m X d) (cf m X e) :=
  (cls_disjoint (by omega : 3*d≠3*e)).mono (inter_subset_right) inter_subset_right

theorem cl_disjoint {m d e : ℕ} (he : d≠e) :
    Disjoint (cl m d) (cl m e) :=
  cls_disjoint (by omega)

theorem D_sum {m : ℕ} (ht:0<m) : (D m).card = ∑ d∈J m,(cl m d).card := by
  rw [D_classes ht]
  apply card_biUnion
  intro d _ e _ he
  exact cl_disjoint he

theorem D'_sum {m : ℕ} (ht:0<m) (X : Finset ℕ) : (D' m X).card = ∑ d∈J m,(cf m X d).card := by
  have he : D' m X = (J m).biUnion (cf m X) := by
    ext x
    simp only [D',D_classes ht,cf,mem_inter,mem_biUnion]
    constructor
    · rintro ⟨hx,d,hd,hy⟩;exact ⟨d,hd,hx,hy⟩
    · rintro ⟨d,hd,hx,hy⟩;exact ⟨hx,d,hd,hy⟩
  rw [he,card_biUnion]
  intro d _ e _ he
  exact cf_disjoint he

theorem selected_Q_eq {m : ℕ} (ho : Odd m) (hm : 0<m) :
    (hostOdd m).card=Q m := by
  unfold hostOdd Q
  congr 1
  ext d
  simp only [mem_filter]
  constructor
  · rintro ⟨hd,h⟩
    have h' := class_count hm ho hd
    exact ⟨hd,by omega⟩
  · rintro ⟨hd,h⟩
    have h' := class_count hm ho hd
    exact ⟨hd,by omega⟩

theorem omission_sum {m : ℕ} (ht:0<m) (X : Finset ℕ) :
    ∑ d∈J m,((cl m d).card-(cf m X d).card) = (D m).card-(D' m X).card := by
  have h1 := D_sum ht
  have h2 := D'_sum ht X
  -- use additive sum equality with nonnegative terms
  have h (d:ℕ) (_ : d∈J m) :
      (cl m d).card-(cf m X d).card + (cf m X d).card=(cl m d).card :=
    Nat.sub_add_cancel (card_le_card inter_subset_right)
  have he := sum_congr rfl h
  rw [sum_add_distrib,←h1,←h2] at he
  omega

theorem fullOdd_sub (m : ℕ) (X : Finset ℕ) : fullOdd m X⊆oddSel m X :=
  filter_subset _ _

theorem fullOdd_host (m : ℕ) (X : Finset ℕ) : fullOdd m X⊆hostOdd m := by
  intro d hd
  obtain ⟨ho,hc⟩:=mem_filter.mp hd
  obtain ⟨hj,hp⟩:=mem_filter.mp ho
  have he : cf m X d=cl m d := inter_eq_right.mpr hc
  exact mem_filter.mpr ⟨hj,he ▸ hp⟩

theorem omitted_odd_bound {m : ℕ} (ht:0<m) (X : Finset ℕ) :
    (oddSel m X).card-(fullOdd m X).card≤(D m).card-(D' m X).card := by
  rw [←card_sdiff_of_subset (fullOdd_sub m X),←omission_sum ht]
  have hsub : oddSel m X \ fullOdd m X ⊆ J m := fun d hd =>
    (mem_filter.mp (mem_sdiff.mp hd).1).1
  calc
    (oddSel m X \ fullOdd m X).card = ∑ d∈oddSel m X \ fullOdd m X,1 := by simp
    _ ≤ ∑ d∈oddSel m X \ fullOdd m X,((cl m d).card-(cf m X d).card) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨h1,h2⟩:=mem_sdiff.mp hd
      have hnot : ¬cl m d⊆X := fun h => h2 (mem_filter.mpr ⟨h1,h⟩)
      have hproper : cf m X d ⊂ cl m d := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,?_⟩
        intro he
        apply hnot
        rw [← he]
        exact inter_subset_left
      have hh := card_lt_card hproper
      omega
    _ ≤ ∑ d∈J m,((cl m d).card-(cf m X d).card) :=
      sum_le_sum_of_subset hsub

theorem parity_oddSel {m : ℕ} (ht:0<m) (X : Finset ℕ) :
    (D' m X).card%2=(oddSel m X).card%2 := by
  rw [D'_sum ht]
  have h := odd_sum_iff_odd_card_odd (s:=J m) (fun d=>(cf m X d).card)
  simp only [Nat.odd_iff] at h
  change _=_
  unfold oddSel
  omega

theorem oddSel_le_D {m : ℕ} (ht:0<m) (X : Finset ℕ) :
    (oddSel m X).card≤(D' m X).card := by
  rw [D'_sum ht]
  unfold oddSel
  calc
    ((J m).filter (fun d => (cf m X d).card%2=1)).card =
      ∑ d∈(J m).filter (fun d => (cf m X d).card%2=1),1 := by simp
    _ ≤ ∑ d∈(J m).filter (fun d => (cf m X d).card%2=1),(cf m X d).card := by
      apply sum_le_sum
      intro d hd
      have := (mem_filter.mp hd).2
      omega
    _ ≤ ∑ d∈J m,(cf m X d).card := sum_le_sum_of_subset (filter_subset _ _)

#print axioms D_sum
#print axioms D'_sum
#print axioms selected_Q_eq
#print axioms omission_sum
#print axioms fullOdd_host
#print axioms omitted_odd_bound
#print axioms parity_oddSel
#print axioms oddSel_le_D
end PrimarySelected
