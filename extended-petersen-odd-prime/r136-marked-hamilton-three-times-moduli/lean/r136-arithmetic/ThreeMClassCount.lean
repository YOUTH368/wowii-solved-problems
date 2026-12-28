/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Ring.Parity
namespace ThreeMClassCount
open Finset

-- Local reuse of the folded reflection proof from FoldedCompatibilityCounts.
theorem coprime_reflect {d n x : ℕ} (hd : d ∣ n) (hx : x≤n) :
    d.Coprime (n-x) ↔ d.Coprime x := by
  have hg : d.gcd (n-x) = d.gcd x := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have ha := Nat.dvd_trans (Nat.gcd_dvd_left d (n-x)) hd
      have hb := Nat.dvd_sub ha (Nat.gcd_dvd_right d (n-x))
      simpa only [Nat.sub_sub_self hx] using hb
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      exact Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_left d x) hd) (Nat.gcd_dvd_right d x)
  simp only [Nat.coprime_iff_gcd_eq_one, hg]

theorem folded_count {d m : ℕ} (hd : d ∣ (2*m+1)) (hd1 : 1<d) :
    2 * ((Icc 1 m).filter (fun a => d.Coprime a)).card =
      ((range (2*m+1)).filter (fun a => d.Coprime a)).card := by
  let n := 2*m+1
  let A := (Icc 1 m).filter (fun a => d.Coprime a)
  let B := A.image (fun a => n-a)
  have hB : B.card=A.card := by
    apply card_image_of_injOn
    intro a ha b hb he
    have ha' := (mem_Icc.mp (mem_filter.mp ha).1).2
    have hb' := (mem_Icc.mp (mem_filter.mp hb).1).2
    dsimp [n] at he
    omega
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨b,hb,he⟩ := mem_image.mp hb
    have ha' := (mem_Icc.mp (mem_filter.mp ha).1).2
    have hb' := (mem_Icc.mp (mem_filter.mp hb).1).2
    dsimp [n] at he
    omega
  have hun : A∪B = (range n).filter (fun a => d.Coprime a) := by
    ext a
    simp only [mem_union,mem_filter,mem_range]
    constructor
    · rintro (ha|ha)
      · have hh := (mem_Icc.mp (mem_filter.mp ha).1)
        exact ⟨by dsimp [n]; omega, (mem_filter.mp ha).2⟩
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        have hh := (mem_Icc.mp (mem_filter.mp hb).1)
        exact ⟨by dsimp [n]; omega, (coprime_reflect hd (by omega)).mpr (mem_filter.mp hb).2⟩
    · rintro ⟨ha,hc⟩
      have ha0 : 0<a := by
        by_contra! hh
        have hzero : a=0 := by omega
        subst a
        simp at hc
        omega
      by_cases hm : a ≤ m
      · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha0,hm⟩,hc⟩)
      · right
        apply mem_image.mpr
        refine ⟨n-a, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩, (coprime_reflect hd (by omega)).mpr hc⟩, ?_⟩
        · omega
        · dsimp [n] at *
          omega
        · omega
  have hsum := card_union_of_disjoint hdis
  rw [hun,hB] at hsum
  change 2*A.card = _
  exact (by omega : 2*A.card = ((range n).filter (fun a => d.Coprime a)).card)


def host (n : ℕ) := Icc 1 (n/2)
def cls (n d : ℕ) := (host n).filter (fun x => n.gcd x=d)

theorem cls_image {d q : ℕ} (hd : 0<d) :
    cls (d*q) d = ((Icc 1 (q/2)).filter (fun x => q.Coprime x)).image (fun x=>d*x) := by
  ext x
  simp only [cls,host,mem_filter,mem_Icc,mem_image]
  constructor
  · rintro ⟨⟨hx0,hx⟩,hg⟩
    have hdiv : d∣x := hg ▸ Nat.gcd_dvd_right (d*q) x
    obtain ⟨a,rfl⟩ := hdiv
    have h1 : 1≤a := by
      by_contra! h
      have : a=0 := by omega
      simp [this] at hx0
    have h2 : a≤ q/2 := by
      have h' : 2*(d*a) ≤ d*q := by omega
      rw [← Nat.mul_assoc,Nat.mul_comm 2 d,Nat.mul_assoc] at h'
      have := Nat.le_of_mul_le_mul_left h' hd
      omega
    rw [Nat.gcd_mul_left] at hg
    have hcop : q.Coprime a := Nat.coprime_iff_gcd_eq_one.mpr <|
      Nat.eq_of_mul_eq_mul_left hd (hg.trans (Nat.mul_one d).symm)
    exact ⟨a,⟨⟨h1,h2⟩,hcop⟩,rfl⟩
  · rintro ⟨a,⟨⟨ha0,ha⟩,hc⟩,rfl⟩
    have h1 : 1≤d*a := Nat.mul_pos hd ha0
    have h2 : d*a≤d*q/2 := by
      have h' : 2*a≤q := by omega
      have h'' := Nat.mul_le_mul_left d h'
      rw [← Nat.mul_assoc,Nat.mul_comm d 2,Nat.mul_assoc] at h''
      omega
    exact ⟨⟨h1,h2⟩,by rw [Nat.gcd_mul_left,hc.gcd_eq_one,Nat.mul_one]⟩

theorem cls_count {d q : ℕ} (hd : 0<d) (hq : 1<q) (ho : Odd q) :
    2*(cls (d*q) d).card=q.totient := by
  rw [cls_image hd,card_image_of_injOn]
  swap
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hd he
  obtain ⟨u,hu⟩ := ho
  have hu' : q=2*u+1 := by omega
  have h := folded_count (d:=q) (m:=u) (by rw [←hu']) hq
  rw [←hu',← Nat.totient_eq_card_coprime] at h
  have hhalf : q/2=u := by omega
  rw [hhalf]
  exact h

theorem cls_count_div {n d : ℕ} (hn : Odd n) (hd : 0<d) (hdn : d∣n) (hlt : d<n) :
    2*(cls n d).card=(n/d).totient := by
  obtain ⟨q,rfl⟩ := hdn
  have hq : 1<q := by
    by_contra! hh
    have : q=0 ∨ q=1 := by omega
    rcases this with rfl|rfl <;> simp at hlt
  rw [Nat.mul_div_cancel_left _ hd]
  exact cls_count hd hq (Nat.odd_mul.mp hn).2

theorem cls_disjoint {n d e : ℕ} (h : d≠e) : Disjoint (cls n d) (cls n e) := by
  rw [disjoint_left]
  intro x hx hy
  exact h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

theorem cls_gcd_mem {n : ℕ} {x : ℕ} (hx : x∈host n) : x∈cls n (n.gcd x) :=
  mem_filter.mpr ⟨hx,rfl⟩

#print axioms coprime_reflect
#print axioms folded_count
#print axioms cls_image
#print axioms cls_count
#print axioms cls_count_div
#print axioms cls_disjoint
#print axioms cls_gcd_mem
end ThreeMClassCount
