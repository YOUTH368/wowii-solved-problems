/- SPDX-License-Identifier: MIT -/
import ThreeMInventory
import Mathlib.Algebra.BigOperators.Ring.Nat
namespace PrimaryInventory
open Finset ThreeMClassCount
abbrev n := ThreeMInventory.n
abbrev U := ThreeMInventory.U
abbrev D := ThreeMInventory.div3

def J (t:ℕ):Finset ℕ := t.divisors.erase t
def cl (t d:ℕ):Finset ℕ := cls (n t) (3*d)
def JA (t m:ℕ):Finset ℕ := (J t).filter (fun d=>d.Coprime m)
def JC (t m:ℕ):Finset ℕ := (J t).filter (fun d=>¬d.Coprime m)
def A (t m:ℕ):Finset ℕ := (JA t m).biUnion (cl t)
def C (t m:ℕ):Finset ℕ := (JC t m).biUnion (cl t)
def B (t:ℕ):Finset ℕ := host (n t)\(D t∪U t)

theorem mem_J {t d:ℕ} : d∈J t↔d∣t∧d≠t∧t≠0 := by
  simp only [J,mem_erase,Nat.mem_divisors];tauto

theorem J_split (t m:ℕ) : JA t m∪JC t m=J t := by
  ext x; simp only [JA,JC,mem_filter,mem_union];tauto

theorem J_dis (t m:ℕ) : Disjoint (JA t m) (JC t m) := by
  rw [disjoint_left]
  intro x h hx
  exact (mem_filter.mp hx).2 (mem_filter.mp h).2

theorem cl_dis {t d e:ℕ} (h:d≠e) : Disjoint (cl t d) (cl t e) := cls_disjoint (by omega)

theorem D_classes {t:ℕ} (ht:0<t) : D t=(J t).biUnion (cl t) := by
  ext x
  constructor
  · intro hx
    have hg:3∣(n t).gcd x:=Nat.dvd_gcd (dvd_mul_right 3 t) (mem_filter.mp hx).2
    obtain ⟨d,hd⟩:=hg
    have hdt: d∣t:=Nat.dvd_of_mul_dvd_mul_left (by decide :0<3)
      (hd ▸ Nat.gcd_dvd_left (n t) x)
    refine mem_biUnion.mpr ⟨d,mem_J.mpr ⟨hdt,?_,ht.ne'⟩,mem_filter.mpr ⟨(mem_filter.mp hx).1,hd⟩⟩
    intro h
    have hle:=Nat.gcd_le_right (n t) (show 0<x from by have:1≤x:=(mem_Icc.mp (mem_filter.mp hx).1).1;omega)
    have hupper: x≤n t/2:=(mem_Icc.mp (mem_filter.mp hx).1).2
    rw [hd,h] at hle
    change 3*t≤x at hle
    change x≤3*t/2 at hupper
    omega
  · intro hx
    obtain ⟨d,_,hd⟩:=mem_biUnion.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hd).1,(dvd_mul_right 3 d).trans ((mem_filter.mp hd).2 ▸ Nat.gcd_dvd_right (n t) x)⟩

theorem A_C_eq {t m:ℕ} (ht:0<t) : A t m∪C t m=D t := by
  rw [A,C,D_classes ht,←J_split t m]
  ext x
  simp only [mem_union,mem_biUnion]
  constructor
  · rintro (⟨a,h,hx⟩|⟨a,h,hx⟩)
    · exact ⟨a,Or.inl h,hx⟩
    · exact ⟨a,Or.inr h,hx⟩
  · rintro ⟨a,h|h,hx⟩
    · exact Or.inl ⟨a,h,hx⟩
    · exact Or.inr ⟨a,h,hx⟩

theorem A_C_dis (t m:ℕ) : Disjoint (A t m) (C t m) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨d,hd,hxd⟩:=mem_biUnion.mp hx
  obtain ⟨e,he,hxe⟩:=mem_biUnion.mp hy
  by_cases h:d=e
  · exact disjoint_left.mp (J_dis t m) hd (h.symm ▸ he)
  · exact disjoint_left.mp (cl_dis h) hxd hxe

theorem B_non3 {t x:ℕ} (hx:x∈B t) : ¬3∣x := by
  intro h
  exact (mem_sdiff.mp hx).2 (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))

theorem class_count {t d:ℕ} (ht:0<t) (ho:Odd t) (hd:d∈J t) :
    2*(cl t d).card=(t/d).totient := by
  obtain ⟨hdv,hdn,_⟩:=mem_J.mp hd
  obtain ⟨r,hr⟩:=hdv
  have hd0:0<d:=by
    by_contra! h
    have he:d=0:=by omega
    simp [he,hr] at ht
  have hr1:1<r:=by
    by_contra! h
    have he:r=0∨r=1:=by omega
    rcases he with h|h
    · simp [h,hr] at ht
    · exact hdn (by simpa [h] using hr.symm)
  have hro:Odd r:= (Nat.odd_mul.mp (hr ▸ ho)).2
  change 2*(cls (3*t) (3*d)).card=(t/d).totient
  rw [hr,←Nat.mul_assoc,cls_count (by omega) hr1 hro,Nat.mul_div_cancel_left _ hd0]

theorem gcd_class_A {r m d v:ℕ} (h3:¬3∣v)
    (hd:d∈JA (3^r*m) m) : (3*d).Coprime v := by
  obtain ⟨hj,hcop⟩:=mem_filter.mp hd
  have hdiv:d∣3^r*m:=(mem_J.mp hj).1
  have hd3:d∣3^r:=hcop.dvd_of_dvd_mul_right hdiv
  have hp:Nat.Coprime 3 v:= Nat.prime_three.coprime_iff_not_dvd.mpr h3
  have hv:(3^r).Coprime v:=hp.pow_left _
  exact hp.mul_left (hv.of_dvd_left hd3)

#print axioms D_classes
#print axioms A_C_eq
#print axioms class_count
#print axioms gcd_class_A
end PrimaryInventory
