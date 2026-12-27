/- SPDX-License-Identifier: MIT -/
import CompositeSemiprimePartner

namespace CompositeThreeSemiprimePartner
open Finset CompositeSemiprimePartner

/-- Same-parity unit matching at n=3q. The p-class partner generally
lies two below its nonunit; repair the single partner equal to q. -/
def threeSemiprimePartner (q a : ℕ) : ℕ :=
  if 3∣a then if a-2=q then a+2 else a-2
  else if q%3=1 then q-2 else q-6

theorem not_dvd_two_interval {q b : ℕ} (_hq : 0<q) (hb : 0<b)
    (hB : b<2*q) (hneq : b≠q) : ¬q∣b := by
  rintro ⟨j,hj⟩
  have hj0 : 0<j := by
    by_contra! he
    have hz : j=0 := by omega
    rw [hz,mul_zero] at hj
    omega
  have hj2 : j<2 := by
    by_contra! he
    have hm := Nat.mul_le_mul_left q he
    omega
  have h1 : j=1 := by omega
  rw [h1,mul_one] at hj
  exact hneq hj

theorem three_nonunit_q_eq (k q a : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (ha : a∈Icc 1 (2*k)) (hnu : ¬(4*k+1).Coprime a)
    (hn3 : ¬3∣a) : a=q := by
  have hnu' : ¬(3*q).Coprime a := by rwa [hn] at hnu
  have hd := (semiprime_nonunit_classes 3 q a (by decide) hq hnu').resolve_left hn3
  have ha' := mem_Icc.mp ha
  obtain ⟨he,hv0,hv⟩ := folded_quotient_bounds q 3 a hq.pos (by
    have h : q*3=3*q := by ring
    omega) hd
  have h1 : a/q=1 := by omega
  rw [he,h1,mul_one]

theorem threeSemiprimePartner_spec (k q a : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (hq11 : 11≤q) (ha : a∈Icc 1 (2*k))
    (hnu : ¬(4*k+1).Coprime a) :
    let b := threeSemiprimePartner q a
    b∈Icc 1 (2*k) ∧ (4*k+1).Coprime b ∧ b%2=a%2 := by
  dsimp only
  let b := threeSemiprimePartner q a
  have ha' := mem_Icc.mp ha
  have hq3 : q%3=1 ∨ q%3=2 := by
    have hnd : ¬3∣q := fun hd => ((Nat.Prime.dvd_iff_not_coprime (by decide : Nat.Prime 3)).mp hd)
      ((Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega))
    have hm : q%3≠0 := fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hunit (c : ℕ) (h3 : ¬3∣c) (hq' : ¬q∣c) : (4*k+1).Coprime c := by
    rw [hn]
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).mul_left
      (hq.coprime_iff_not_dvd.mpr hq')
  by_cases hd : 3∣a
  · have ha3 : 3≤a := Nat.le_of_dvd (by omega) hd
    have ham := Nat.mod_eq_zero_of_dvd hd
    by_cases he : a-2=q
    · have hb : b=a+2 := by simp [b,threeSemiprimePartner,hd,he]
      rw [show threeSemiprimePartner q a=b from rfl,hb]
      have hmod : (a+2)%3=2 := by omega
      have hb0 : 0<a+2 := by omega
      have hB : a+2<2*q := by omega
      have h3 : ¬3∣a+2 := by intro h; have := Nat.mod_eq_zero_of_dvd h; omega
      exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hunit _ h3
        (not_dvd_two_interval hq.pos hb0 hB (by omega)),by omega⟩
    · have hb : b=a-2 := by simp [b,threeSemiprimePartner,hd,he]
      rw [show threeSemiprimePartner q a=b from rfl,hb]
      have hmod : (a-2)%3=1 := by omega
      have h3 : ¬3∣a-2 := by intro h; have := Nat.mod_eq_zero_of_dvd h; omega
      exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hunit _ h3
        (not_dvd_two_interval hq.pos (by omega) (by omega) he),by omega⟩
  · have haq : a=q := three_nonunit_q_eq k q a hn hq ha hnu hd
    by_cases h1 : q%3=1
    · have hb : b=q-2 := by simp [b,threeSemiprimePartner,hd,h1]
      rw [show threeSemiprimePartner q a=b from rfl,hb]
      have h3 : ¬3∣q-2 := by intro hh; have := Nat.mod_eq_zero_of_dvd hh; omega
      exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hunit _ h3
        (not_dvd_two_interval hq.pos (by omega) (by omega) (by omega)),by omega⟩
    · have hb : b=q-6 := by simp [b,threeSemiprimePartner,hd,h1]
      rw [show threeSemiprimePartner q a=b from rfl,hb]
      have h3 : ¬3∣q-6 := by intro hh; have := Nat.mod_eq_zero_of_dvd hh; omega
      exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hunit _ h3
        (not_dvd_two_interval hq.pos (by omega) (by omega) (by omega)),by omega⟩

theorem threeSemiprimePartner_shape (k q a : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (hq11 : 11≤q) (ha : a∈Icc 1 (2*k))
    (hnu : ¬(4*k+1).Coprime a) :
    let b := threeSemiprimePartner q a
    (b=a-2 ∧ 3≤a ∧ b%3=1) ∨ (b=a+2 ∧ b%3=2 ∧ q<b) ∨
      (a=q ∧ b%3=2 ∧ b<q) := by
  dsimp only
  have ha' := mem_Icc.mp ha
  by_cases hd : 3∣a
  · have ha3 : 3≤a := Nat.le_of_dvd (by omega) hd
    have ham := Nat.mod_eq_zero_of_dvd hd
    by_cases he : a-2=q
    · right; left
      simp [threeSemiprimePartner,hd,he]
      omega
    · left
      simp [threeSemiprimePartner,hd,he,ha3]
      omega
  · have haq := three_nonunit_q_eq k q a hn hq ha hnu hd
    right; right
    have hq3 : q%3≠0 := by
      intro hz
      have hd := Nat.dvd_of_mod_eq_zero hz
      have hcop := (Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega)
      exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp hcop) hd
    have hndq : ¬3∣q := by simpa [haq] using hd
    by_cases h1 : q%3=1 <;> simp [threeSemiprimePartner,hndq,h1,haq] <;> omega

theorem threeSemiprimePartner_injOn (k q : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (hq11 : 11≤q) :
    Set.InjOn (threeSemiprimePartner q) {a | a∈Icc 1 (2*k) ∧ ¬(4*k+1).Coprime a} := by
  intro a ha b hb he
  have ha' := threeSemiprimePartner_shape k q a hn hq hq11 ha.1 ha.2
  have hb' := threeSemiprimePartner_shape k q b hn hq hq11 hb.1 hb.2
  dsimp only at ha' hb'
  rcases ha' with ⟨ha1,ha2,ha3⟩|⟨ha1,ha2,ha3⟩|⟨ha1,ha2,ha3⟩ <;>
    rcases hb' with ⟨hb1,hb2,hb3⟩|⟨hb1,hb2,hb3⟩|⟨hb1,hb2,hb3⟩ <;> omega

#print axioms not_dvd_two_interval
#print axioms three_nonunit_q_eq
#print axioms threeSemiprimePartner_spec
#print axioms threeSemiprimePartner_shape
#print axioms threeSemiprimePartner_injOn
end CompositeThreeSemiprimePartner
