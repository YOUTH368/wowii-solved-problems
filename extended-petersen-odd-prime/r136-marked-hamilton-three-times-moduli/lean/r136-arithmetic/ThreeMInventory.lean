/- SPDX-License-Identifier: MIT -/
import ThreeMClassCount
import Mathlib.Data.Nat.Totient
namespace ThreeMInventory
open Finset ThreeMClassCount

def n (m : ℕ) := 3*m
def A (m : ℕ) := cls (n m) 3
def U (m : ℕ) := cls (n m) 1
def J (m : ℕ) := (m.divisors.erase 1).erase m
def Cclass (m d : ℕ) := cls (n m) (3*d)
def C (m : ℕ) := (J m).biUnion (Cclass m)
def B (m : ℕ) := host (n m) \ (A m ∪ C m ∪ U m)
def div3 (m : ℕ) := (host (n m)).filter (fun x => 3∣x)

theorem mem_J {m d : ℕ} :
    d∈J m ↔ d∣m ∧ d≠1 ∧ d≠m ∧ m≠0 := by
  simp only [J,mem_erase,Nat.mem_divisors]
  tauto

theorem cls_sub {n d : ℕ} : cls n d ⊆ host n := filter_subset _ _

theorem A_sub (m : ℕ) : A m⊆host (n m) := cls_sub
theorem U_sub (m : ℕ) : U m⊆host (n m) := cls_sub

theorem C_sub (m : ℕ) : C m⊆host (n m) := by
  intro x hx
  obtain ⟨d,_,hd⟩:=mem_biUnion.mp hx
  exact cls_sub hd

theorem div3_eq {m : ℕ} (hm : 0<m) : div3 m=A m∪C m := by
  ext x
  simp only [div3,A,C,mem_filter,mem_union,mem_biUnion]
  constructor
  · rintro ⟨hx,h3⟩
    have hg : 3∣(n m).gcd x:=Nat.dvd_gcd (dvd_mul_right _ _) h3
    obtain ⟨d,hd⟩:=hg
    have hdx : 3*d∣n m := hd ▸ Nat.gcd_dvd_left (n m) x
    have hdv : d∣m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) hdx
    by_cases he : d=1
    · left
      exact mem_filter.mpr ⟨hx,by simp [hd,he]⟩
    · right
      refine ⟨d,mem_J.mpr ⟨hdv,he,?_,hm.ne'⟩,mem_filter.mpr ⟨hx,hd⟩⟩
      intro heq
      have hxle := (mem_Icc.mp hx).2
      have hx0 := (mem_Icc.mp hx).1
      have hh : (n m).gcd x≤x:=Nat.gcd_le_right _ (by omega)
      rw [hd,heq] at hh
      unfold n at *
      omega
  · rintro (ha|⟨d,hd,hc⟩)
    · have h3 : 3∣x := (mem_filter.mp ha).2 ▸ Nat.gcd_dvd_right (n m) x
      exact ⟨cls_sub ha,h3⟩
    · have h3 : 3*d∣x := (mem_filter.mp hc).2 ▸ Nat.gcd_dvd_right (n m) x
      exact ⟨cls_sub hc,(dvd_mul_right 3 d).trans h3⟩

theorem A_C_disjoint (m : ℕ) : Disjoint (A m) (C m) := by
  rw [disjoint_left]
  intro x ha hc
  obtain ⟨d,hd,h⟩:=mem_biUnion.mp hc
  have h1 := (mem_filter.mp ha).2
  have h2 := (mem_filter.mp h).2
  have he := h1.symm.trans h2
  exact (mem_J.mp hd).2.1 (by omega)

theorem U_div3_disjoint (m : ℕ) : Disjoint (U m) (div3 m) := by
  rw [disjoint_left]
  intro x hu hd
  have h := Nat.dvd_gcd (dvd_mul_right 3 m) (mem_filter.mp hd).2
  change 3 ∣ (n m).gcd x at h
  rw [(mem_filter.mp hu).2] at h
  omega

theorem B_not3 {m x : ℕ} (hm : 0<m) (hx : x∈B m) : ¬3∣x := by
  intro h3
  apply (mem_sdiff.mp hx).2
  have hh : x∈div3 m:=mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h3⟩
  rw [div3_eq hm] at hh
  exact mem_union_left _ hh

theorem div3_card (m : ℕ) : (div3 m).card=m/2 := by
  have he : div3 m = (Icc 1 (m/2)).image (fun x=>3*x) := by
    ext x
    simp only [div3,host,n,mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hx0,hx⟩,⟨a,rfl⟩⟩
      exact ⟨a,⟨by omega,by omega⟩,rfl⟩
    · rintro ⟨a,⟨ha0,ha⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,dvd_mul_right _ _⟩
  rw [he,card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro a _ b _ he
    change 3*a=3*b at he
    omega

theorem A_count {m : ℕ} (ho : Odd m) (hm : 1<m) :
    2*(A m).card=m.totient := cls_count (by decide) hm ho

theorem U_count {m : ℕ} (ho : Odd m) (hm : 1<m) (h3 : ¬3∣m) :
    (U m).card=m.totient := by
  have hoo : Odd (n m) := Nat.odd_mul.mpr ⟨by decide,ho⟩
  have h := cls_count (d:=1) (q:=n m) (by decide) (by unfold n;omega) hoo
  have he : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr h3
  rw [Nat.one_mul] at h
  change 2*(U m).card=(3*m).totient at h
  rw [Nat.totient_mul he,Nat.totient_prime Nat.prime_three] at h
  omega

theorem C_count {m : ℕ} (ho : Odd m) (hm : 1<m) :
    2*(C m).card+m.totient+1=m := by
  have h := div3_card m
  rw [div3_eq (by omega),card_union_of_disjoint (A_C_disjoint m)] at h
  have ha := A_count ho hm
  obtain ⟨r,hr⟩:=ho
  omega

theorem B_count {m : ℕ} (ho : Odd m) (hm : 1<m) (h3 : ¬3∣m) :
    (B m).card+m.totient=m := by
  unfold B
  have he : A m∪C m∪U m⊆host (n m) := union_subset (union_subset (A_sub m) (C_sub m)) (U_sub m)
  rw [card_sdiff_of_subset he,← div3_eq (by omega : 0<m),
    card_union_of_disjoint (U_div3_disjoint m).symm,div3_card,U_count ho hm h3]
  simp only [host,n,Nat.card_Icc]
  have hsub := card_le_card he
  rw [← div3_eq (by omega : 0<m),card_union_of_disjoint (U_div3_disjoint m).symm,div3_card,U_count ho hm h3] at hsub
  simp only [host,n,Nat.card_Icc] at hsub
  obtain ⟨r,hr⟩:=ho
  omega

theorem class_count {m d : ℕ} (ho : Odd m) (hm : 0<m) (hd : d∈J m) :
    2*(Cclass m d).card=(m/d).totient := by
  obtain ⟨hdm,hd1,hdne,_⟩:=mem_J.mp hd
  obtain ⟨q,rfl⟩:=hdm
  have hd0 : 0<d := by
    by_contra! hh
    have : d=0 := by omega
    simp [this] at hm
  have hq : 1<q := by
    by_contra! hh
    have : q=0∨q=1:=by omega
    rcases this with rfl|rfl <;> simp_all
  have hoq := (Nat.odd_mul.mp ho).2
  unfold Cclass n
  rw [←Nat.mul_assoc,cls_count (by omega) hq hoq,Nat.mul_div_cancel_left _ hd0]

#print axioms div3_eq
#print axioms A_C_disjoint
#print axioms U_div3_disjoint
#print axioms B_not3
#print axioms div3_card
#print axioms A_count
#print axioms U_count
#print axioms C_count
#print axioms B_count
#print axioms class_count
end ThreeMInventory
