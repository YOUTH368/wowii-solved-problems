/- SPDX-License-Identifier: MIT -/
import ThreeMInventory
import ThreeMBlocks
namespace ThreeMCross
open Finset ThreeMClassCount ThreeMInventory ThreeMBlocks

theorem gcd_reflect {n a : ℕ} (ha : a≤n) : n.gcd (n-a)=n.gcd a := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have h := Nat.dvd_sub (Nat.gcd_dvd_left n (n-a)) (Nat.gcd_dvd_right n (n-a))
    rwa [Nat.sub_sub_self ha] at h
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

theorem fold_gcd (n x : ℕ) (hn : 0<n) : n.gcd (ThreeMBlocks.fold n x)=n.gcd x := by
  have hx := (Nat.mod_lt x hn).le
  have hh : n.gcd (x%n)=n.gcd x := by
    rw [Nat.gcd_comm n (x%n),←Nat.gcd_rec]
  unfold ThreeMBlocks.fold
  by_cases h : x%n≤n-x%n
  · simpa only [min_eq_left h] using hh
  · rw [min_eq_right (by omega),gcd_reflect hx,hh]

theorem folded_member {n x d : ℕ} (hn : 0<n) (hd : n.gcd x=d) (hlt : d<n) :
    ThreeMBlocks.fold n x∈cls n d := by
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨?_,?_⟩,(fold_gcd n x hn).trans hd⟩
  · by_contra! h
    have he : ThreeMBlocks.fold n x=0 := by omega
    have hg := fold_gcd n x hn
    rw [he,Nat.gcd_zero_right,hd] at hg
    omega
  · unfold ThreeMBlocks.fold
    have hx := Nat.mod_lt x hn
    omega

theorem unit_fold_class {n u d : ℕ} (hn : 0<n) (hu : n.Coprime u)
    (hd : d∣n) (hlt : d<n) : ThreeMBlocks.fold n (u*d)∈cls n d := by
  apply folded_member hn _ hlt
  rw [Nat.gcd_comm]
  exact Nat.gcd_mul_of_coprime_of_dvd hu.symm hd

theorem five_totient_bound {m : ℕ} (h5 : 5∣m) : 5*m.totient≤4*m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases h0 : m=0
      · simp [h0]
      obtain ⟨q,rfl⟩:=h5
      have hq : q<5*q := by omega
      by_cases hd : 5∣q
      · rw [Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 5) hd]
        have h := ih q hq hd
        omega
      · rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) hd]
        have := Nat.totient_le q
        omega

theorem nofive {m : ℕ} (hF : 4*m<5*m.totient) : ¬5∣m :=
  fun hd => (not_le_of_gt hF) (five_totient_bound hd)

theorem quotient_properties {m d : ℕ} (ho : Odd m) (hm : 0<m)
    (h3 : ¬3∣m) (h5 : ¬5∣m) (hd : d∈J m) :
    7≤m/d ∧ (m/d<11→m/d=7) ∧ d*(m/d)=m ∧ Odd d := by
  obtain ⟨hdm,hd1,hdne,_⟩:=mem_J.mp hd
  obtain ⟨r,rfl⟩:=hdm
  have hd0 : 0<d := by
    by_contra! hh
    have : d=0:=by omega
    simp [this] at hm
  rw [Nat.mul_div_cancel_left _ hd0]
  have ⟨hod,hor⟩:=Nat.odd_mul.mp ho
  have h3r : ¬3∣r := fun h=>h3 (dvd_mul_of_dvd_right h d)
  have h5r : ¬5∣r := fun h=>h5 (dvd_mul_of_dvd_right h d)
  have hr1 : r≠1 := by intro h; exact hdne (by simp [h])
  have hr3 : r≠3 := fun h=>h3r (h ▸ dvd_rfl)
  have hr5 : r≠5 := fun h=>h5r (h ▸ dvd_rfl)
  have hr9 : r≠9 := by intro h; exact h3r (h ▸ (by decide : 3∣9))
  obtain ⟨a,ha⟩:=hor
  refine ⟨by omega,fun _=>by omega,rfl,hod⟩

theorem cross_sizes {m d e : ℕ} (ho : Odd m) (hm : 0<m)
    (h3 : ¬3∣m) (hF : 4*m<5*m.totient) (hd : d∈J m) (he : e∈J m) (hne : d≠e) :
    3≤3*d ∧ 3≤3*e ∧ Odd (3*d) ∧ Odd (3*e) ∧
      3*d≠3*e ∧ 3*d∣n m ∧ 3*e∣n m ∧
      3*(3*d)+3*(3*e)-2<n m ∧ 4*(3*d+3*e-2)<n m := by
  obtain ⟨hd7,hd11,hdmul,hod⟩:=quotient_properties ho hm h3 (nofive hF) hd
  obtain ⟨he7,he11,hemul,hoe⟩:=quotient_properties ho hm h3 (nofive hF) he
  have hqne : m/d≠m/e := by
    intro h
    have heq : d*(m/d)=e*(m/d) := by rw [hdmul,h,hemul]
    exact hne (Nat.eq_of_mul_eq_mul_right (by omega) heq)
  have hsplit : 11≤m/d ∨ 11≤m/e := by
    by_contra! hh
    exact hqne ((hd11 hh.1).trans (he11 hh.2).symm)
  have hD : 7*d≤m := by
    have hh := Nat.mul_le_mul_left d hd7
    rwa [hdmul,Nat.mul_comm d 7] at hh
  have hE : 7*e≤m := by
    have hh := Nat.mul_le_mul_left e he7
    rwa [hemul,Nat.mul_comm e 7] at hh
  have hS : 77*(d+e)≤18*m := by
    rcases hsplit with h|h
    · have hh := Nat.mul_le_mul_left d h
      rw [hdmul,Nat.mul_comm d 11] at hh
      omega
    · have hh := Nat.mul_le_mul_left e h
      rw [hemul,Nat.mul_comm e 11] at hh
      omega
  have hdpos := hod.pos
  have hepos := hoe.pos
  unfold n
  refine ⟨by omega,by omega,Nat.odd_mul.mpr ⟨by decide,hod⟩,
    Nat.odd_mul.mpr ⟨by decide,hoe⟩,by omega,mul_dvd_mul_left _ (mem_J.mp hd).1,
    mul_dvd_mul_left _ (mem_J.mp he).1,by omega,by omega⟩

#print axioms fold_gcd
#print axioms folded_member
#print axioms unit_fold_class
#print axioms five_totient_bound
#print axioms quotient_properties
#print axioms cross_sizes
end ThreeMCross
