/- SPDX-License-Identifier: MIT -/
import ThreeMInventory
import Mathlib.Algebra.BigOperators.Ring.Nat
namespace ThreeMSelected
open Finset ThreeMClassCount ThreeMInventory

def A' (m : ℕ) (X : Finset ℕ) := X∩A m
def B' (m : ℕ) (X : Finset ℕ) := X∩B m
def U' (m : ℕ) (X : Finset ℕ) := X∩U m
def C' (m : ℕ) (X : Finset ℕ) := X∩C m
def cf (m : ℕ) (X : Finset ℕ) (d : ℕ) := X∩Cclass m d
def oddSel (m : ℕ) (X : Finset ℕ) := (J m).filter (fun d => (cf m X d).card%2=1)
def fullOdd (m : ℕ) (X : Finset ℕ) := (oddSel m X).filter (fun d => Cclass m d⊆X)
def hostOdd (m : ℕ) := (J m).filter (fun d => (Cclass m d).card%2=1)
def Q (m : ℕ) := ((J m).filter (fun d => ((m/d).totient/2)%2=1)).card

theorem cf_disjoint {m : ℕ} {X : Finset ℕ} {d e : ℕ} (he : d≠e) :
    Disjoint (cf m X d) (cf m X e) :=
  (cls_disjoint (by omega : 3*d≠3*e)).mono (inter_subset_right) inter_subset_right

theorem Cclass_disjoint {m d e : ℕ} (he : d≠e) :
    Disjoint (Cclass m d) (Cclass m e) :=
  cls_disjoint (by omega)

theorem C_sum (m : ℕ) : (C m).card = ∑ d∈J m,(Cclass m d).card := by
  unfold C
  apply card_biUnion
  intro d _ e _ he
  exact Cclass_disjoint he

theorem C'_sum (m : ℕ) (X : Finset ℕ) : (C' m X).card = ∑ d∈J m,(cf m X d).card := by
  have he : C' m X = (J m).biUnion (cf m X) := by
    ext x
    simp [C',C,cf]
    tauto
  rw [he,card_biUnion]
  intro d _ e _ he
  exact cf_disjoint he

theorem selected_card_eq {m : ℕ} {X : Finset ℕ} (hX : X⊆host (n m)) :
    (A' m X).card+(B' m X).card+(C' m X).card+(U' m X).card=X.card := by
  have hd : Disjoint (A' m X) (C' m X) := (A_C_disjoint m).mono inter_subset_right inter_subset_right
  have hUAC : Disjoint (A' m X ∪ C' m X) (U' m X) := by
    rw [disjoint_left]
    intro x hx hu
    have hu' := (mem_inter.mp hu).2
    rcases mem_union.mp hx with ha|hc
    · have h1 := (mem_filter.mp (mem_inter.mp ha).2).2
      have h2 := (mem_filter.mp hu').2
      omega
    · obtain ⟨d,hd,h⟩:=mem_biUnion.mp (mem_inter.mp hc).2
      have h1 := (mem_filter.mp h).2
      have h2 := (mem_filter.mp hu').2
      omega
  have hB : Disjoint (A' m X ∪ C' m X ∪ U' m X) (B' m X) := by
    rw [disjoint_left]
    intro x hx hb
    have hh := (mem_sdiff.mp (mem_inter.mp hb).2).2
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with ha|hc
      · exact hh (mem_union_left _ (mem_union_left _ (mem_inter.mp ha).2))
      · exact hh (mem_union_left _ (mem_union_right _ (mem_inter.mp hc).2))
    · exact hh (mem_union_right _ (mem_inter.mp h).2)
  have he : A' m X ∪ C' m X ∪ U' m X ∪ B' m X=X := by
    ext x
    simp only [A',B',C',U',B,mem_union,mem_inter,mem_sdiff]
    constructor
    · tauto
    · intro hx
      have hh:=hX hx
      tauto
  have hcard := congrArg Finset.card he
  rw [card_union_of_disjoint hB,card_union_of_disjoint hUAC,card_union_of_disjoint hd] at hcard
  omega

theorem selected_Q_eq {m : ℕ} (ho : Odd m) (hm : 0<m) :
    (hostOdd m).card=Q m := by
  unfold hostOdd Q
  congr 1
  ext d
  simp only [mem_filter]
  constructor
  · rintro ⟨hd,h⟩
    have h' := class_count ho hm hd
    exact ⟨hd,by omega⟩
  · rintro ⟨hd,h⟩
    have h' := class_count ho hm hd
    exact ⟨hd,by omega⟩

theorem omission_sum (m : ℕ) (X : Finset ℕ) :
    ∑ d∈J m,((Cclass m d).card-(cf m X d).card) = (C m).card-(C' m X).card := by
  have h1 := C_sum m
  have h2 := C'_sum m X
  -- use additive sum equality with nonnegative terms
  have h (d:ℕ) (_ : d∈J m) :
      (Cclass m d).card-(cf m X d).card + (cf m X d).card=(Cclass m d).card :=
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
  have he : cf m X d=Cclass m d := inter_eq_right.mpr hc
  exact mem_filter.mpr ⟨hj,he ▸ hp⟩

theorem omitted_odd_bound (m : ℕ) (X : Finset ℕ) :
    (oddSel m X).card-(fullOdd m X).card≤(C m).card-(C' m X).card := by
  rw [←card_sdiff_of_subset (fullOdd_sub m X),←omission_sum]
  have hsub : oddSel m X \ fullOdd m X ⊆ J m := fun d hd =>
    (mem_filter.mp (mem_sdiff.mp hd).1).1
  calc
    (oddSel m X \ fullOdd m X).card = ∑ d∈oddSel m X \ fullOdd m X,1 := by simp
    _ ≤ ∑ d∈oddSel m X \ fullOdd m X,((Cclass m d).card-(cf m X d).card) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨h1,h2⟩:=mem_sdiff.mp hd
      have hnot : ¬Cclass m d⊆X := fun h => h2 (mem_filter.mpr ⟨h1,h⟩)
      have hproper : cf m X d ⊂ Cclass m d := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,?_⟩
        intro he
        apply hnot
        rw [← he]
        exact inter_subset_left
      have hh := card_lt_card hproper
      omega
    _ ≤ ∑ d∈J m,((Cclass m d).card-(cf m X d).card) :=
      sum_le_sum_of_subset hsub

theorem parity_oddSel (m : ℕ) (X : Finset ℕ) :
    (C' m X).card%2=(oddSel m X).card%2 := by
  rw [C'_sum]
  have h := odd_sum_iff_odd_card_odd (s:=J m) (fun d=>(cf m X d).card)
  simp only [Nat.odd_iff] at h
  change _=_
  unfold oddSel
  omega

theorem oddSel_le_C (m : ℕ) (X : Finset ℕ) :
    (oddSel m X).card≤(C' m X).card := by
  rw [C'_sum]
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

#print axioms C_sum
#print axioms C'_sum
#print axioms selected_card_eq
#print axioms selected_Q_eq
#print axioms omission_sum
#print axioms fullOdd_host
#print axioms omitted_odd_bound
#print axioms parity_oddSel
#print axioms oddSel_le_C
end ThreeMSelected
