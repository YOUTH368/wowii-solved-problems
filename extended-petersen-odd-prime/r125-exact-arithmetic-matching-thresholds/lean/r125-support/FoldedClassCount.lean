/- SPDX-License-Identifier: MIT -/
import FoldedCompatibilityCounts
namespace FoldedClassCount
open Finset FoldedCompatibilityCounts

def cls (d q m : ℕ) : Finset ℕ :=
  (Icc 1 (d*(q*m)/2)).filter (fun a => d ∣ a ∧ q.Coprime a)

theorem cls_image {d q m : ℕ} (hd : 0<d) (hc : q.Coprime d) :
    cls d q m =
      ((Icc 1 (q*m/2)).filter (fun a => q.Coprime a)).image (fun a => d*a) := by
  ext x
  simp only [cls, mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨hx0,hx⟩, ⟨a,rfl⟩, hca⟩
    have h1 : 1≤a := by
      by_contra! h
      have : a=0 := by omega
      simp [this] at hx0
    have h2 : a≤ q*m/2 := by
      have h' : 2*(d*a) ≤ d*(q*m) := by omega
      rw [← Nat.mul_assoc, Nat.mul_comm 2 d, Nat.mul_assoc] at h'
      have := Nat.le_of_mul_le_mul_left h' hd
      omega
    exact ⟨a, ⟨⟨h1,h2⟩,(Nat.coprime_mul_iff_right.mp hca).2⟩,rfl⟩
  · rintro ⟨a,⟨⟨ha0,ha⟩,hca⟩,rfl⟩
    have h1 : 1≤d*a := Nat.mul_pos hd ha0
    have h2 : d*a ≤ d*(q*m)/2 := by
      have h' : 2*a≤q*m := by omega
      have h'' := Nat.mul_le_mul_left d h'
      rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc] at h''
      omega
    exact ⟨⟨h1,h2⟩,dvd_mul_right d a,Nat.coprime_mul_iff_right.mpr ⟨hc,hca⟩⟩

theorem cls_count {d q m : ℕ} (hd : 0<d) (hq : 0<q)
    (hc : q.Coprime d) (ho : Odd (q*m)) :
    2*(cls d q m).card = m*q.totient - (if q=1 then 1 else 0) := by
  rw [cls_image hd hc, card_image_of_injOn]
  swap
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hd he
  by_cases he : q=1
  · subst q
    simp only [Nat.one_mul, Nat.totient_one, Nat.mul_one, if_true]
    have hfilter : (Icc 1 (m/2)).filter (fun a => Nat.Coprime 1 a) = Icc 1 (m/2) := by
      ext a
      simp
    rw [hfilter]
    rw [Nat.card_Icc]
    obtain ⟨u,hu⟩ := ho
    simp only [Nat.one_mul] at hu
    omega
  · have hq1 : 1<q := by omega
    obtain ⟨u,hu⟩ := ho
    have hu' : q*m=2*u+1 := by omega
    have hdiv : q ∣ 2*u+1 := by rw [← hu']; exact dvd_mul_right q m
    have h := folded_totient hdiv hq1
    rw [← hu', Nat.mul_div_cancel_left _ hq] at h
    have hhalf : q*m/2=u := by omega
    rw [hhalf,if_neg he,Nat.sub_zero]
    exact h

#print axioms cls_image
#print axioms cls_count
end FoldedClassCount
