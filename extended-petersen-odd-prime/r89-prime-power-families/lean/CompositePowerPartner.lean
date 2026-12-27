/- SPDX-License-Identifier: MIT -/
import Mathlib

namespace CompositePowerPartner
open Finset

/-- Partner for a positive nonunit a of a prime power p^e. With valuation
t, put m=p^(e-t), B=p^(e-1), v=a/p^t. This formula is B-m+v. -/
def powerPartner (p e a : ℕ) : ℕ :=
  let t := padicValNat p a
  p^(e-t)*(p^(t-1)-1)+a/p^t

theorem powerPartner_aux (p e a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (ha : 0<a ∧ 2*a<p^e) (hnu : ¬(p^e).Coprime a) :
    let t := padicValNat p a
    let A := p^t
    let M := p^(e-t)
    let v := a/A
    let B := p^(e-1)
    let b := powerPartner p e a
    1≤t ∧ t<e ∧ 3≤A ∧ 3≤M ∧ p^e=A*M ∧ a=A*v ∧ 0<v ∧ 2*v<M ∧
      b+M=B+v ∧ (p^e).Coprime b ∧ b%2=a%2 ∧ ∃ j, A*b=a+j*p^e := by
  dsimp only
  let t := padicValNat p a
  let A := p^t
  let M := p^(e-t)
  let v := a/A
  let B := p^(e-1)
  let b := powerPartner p e a
  let : Fact p.Prime := ⟨hp⟩
  have ha0 : a≠0 := by omega
  have he : 0<e := by
    by_contra! he
    have hz : e=0 := by omega
    simp [hz] at hnu
  have hpd : p∣a := by
    rw [Nat.coprime_pow_left_iff he] at hnu
    exact hp.dvd_iff_not_coprime.mpr hnu
  have ht1 : 1≤t := one_le_padicValNat_of_dvd ha0 hpd
  have ht2 : t<e := by
    by_contra! ht
    have hd : p^e∣a := (padicValNat_dvd_iff_le ha0).mpr ht
    have h := Nat.le_of_dvd ha.1 hd
    omega
  have hA0 : 0<A := pow_pos hp.pos _
  have hM0 : 0<M := pow_pos hp.pos _
  have hA3 : 3≤A := by
    have h : p^1≤p^t := Nat.pow_le_pow_right hp.pos ht1
    simpa [A] using hp3.trans (by simpa using h)
  have hM3 : 3≤M := by
    have h : p^1≤p^(e-t) := Nat.pow_le_pow_right hp.pos (by omega)
    simpa [M] using hp3.trans (by simpa using h)
  have hAM : p^e=A*M := by
    dsimp [A,M]
    rw [←pow_add,show t+(e-t)=e by omega]
  have hdA : A∣a := pow_padicValNat_dvd
  have hav : a=A*v := (Nat.mul_div_cancel' hdA).symm
  have hv0 : 0<v := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,mul_zero] at hav
    exact ha0 hav
  have hvlt : 2*v<M := by
    by_contra! hv
    have h := Nat.mul_le_mul_left A hv
    have heq : A*(2*v)=2*a := by rw [hav]; ring
    rw [←hAM,heq] at h
    omega
  have hvnd : ¬p∣v := by
    rintro ⟨z,hz⟩
    have h : p^(t+1)∣a := by
      refine ⟨z,?_⟩
      rw [hav,hz]
      change p^t*(p*z)=p^(t+1)*z
      rw [pow_succ,mul_assoc]
    exact (pow_succ_padicValNat_not_dvd ha0) h
  have hB : B=M*p^(t-1) := by
    dsimp [B,M]
    rw [←pow_add,show e-t+(t-1)=e-1 by omega]
  have hJ : 1≤p^(t-1) := Nat.one_le_pow _ _ hp.pos
  have hbeq : b=M*(p^(t-1)-1)+v := rfl
  have hbSum : b+M=B+v := by
    rw [hbeq,hB]
    have heq : M*(p^(t-1)-1)+M=M*p^(t-1) := by
      calc
        M*(p^(t-1)-1)+M=M*((p^(t-1)-1)+1) := by ring
        _=M*p^(t-1) := by rw [show p^(t-1)-1+1=p^(t-1) by omega]
    omega
  have hMdiv : p∣M := by
    change p∣p^(e-t)
    exact dvd_pow_self _ (by omega)
  have hbmod : b%p=v%p := by
    obtain ⟨z,hz⟩ := hMdiv
    rw [hbeq,hz]
    have heq : p*z*(p^(t-1)-1)+v = v+p*(z*(p^(t-1)-1)) := by ring
    rw [heq,Nat.add_mul_mod_self_left]
  have hbunit : (p^e).Coprime b := by
    rw [Nat.coprime_pow_left_iff he]
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact hvnd (Nat.dvd_of_mod_eq_zero (by rw [←hbmod]; exact Nat.mod_eq_zero_of_dvd hd))
  have hpodd : p%2=1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hpowodd (x : ℕ) : (p^x)%2=1 := by
    rw [Nat.pow_mod,hpodd,one_pow]
    decide
  have hAodd : A%2=1 := hpowodd t
  have hModd : M%2=1 := hpowodd (e-t)
  have hBodd : B%2=1 := hpowodd (e-1)
  have hapar : a%2=v%2 := by
    rw [hav,Nat.mul_mod,hAodd,one_mul,Nat.mod_mod]
  have hbpar : b%2=v%2 := by omega
  have hcover : A*b=a+(p^(t-1)-1)*p^e := by
    rw [hbeq,hav,hAM]
    ring
  exact ⟨ht1,ht2,hA3,hM3,hAM,hav,hv0,hvlt,hbSum,hbunit,
    hbpar.trans hapar.symm,⟨_,hcover⟩⟩

theorem powerPartner_spec (k p e a : ℕ)
    (hn : 4*k+1=p^e) (hp : p.Prime) (hp3 : 3≤p)
    (ha : a∈Icc 1 (2*k)) (hnu : ¬(4*k+1).Coprime a) :
    let b := powerPartner p e a
    b∈Icc 1 (2*k) ∧ (4*k+1).Coprime b ∧ b%2=a%2 ∧
      ∃ A M j, 3≤A ∧ 3≤M ∧ 4*k+1=A*M ∧ A*b=a+j*(4*k+1) := by
  dsimp only
  have ha' := mem_Icc.mp ha
  have hapos : 0<a ∧ 2*a<p^e := by omega
  have hnu' : ¬(p^e).Coprime a := by rwa [hn] at hnu
  obtain ⟨ht1,ht2,hA,hM,hAM,hav,hv,hvlt,hbSum,hunit,hpar,j,hcover⟩ :=
    powerPartner_aux p e a hp hp3 hapos hnu'
  let t := padicValNat p a
  let A := p^t
  let M := p^(e-t)
  let v := a/A
  let B := p^(e-1)
  let b := powerPartner p e a
  change b+M=B+v at hbSum
  change 0<v at hv
  change 2*v<M at hvlt
  have hB : p^e=p*B := by
    dsimp [B]
    rw [←pow_succ',show e-1+1=e by omega]
  have hB0 : 0<B := pow_pos hp.pos _
  have hBsmall : 2*B < p^e := by
    rw [hB]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hB0
  have hb0 : 0<b := by
    have heq : b=M*(p^(t-1)-1)+v := rfl
    omega
  have hbLe : b≤2*k := by omega
  refine ⟨mem_Icc.mpr ⟨by omega,hbLe⟩,by rwa [hn],hpar, A,M,j,hA,hM,?_,?_⟩
  · exact hn.trans hAM
  · rw [hn]
    exact hcover

theorem powerPartner_injOn (k p e : ℕ) (hn : 4*k+1=p^e)
    (hp : p.Prime) (hp3 : 3≤p) :
    Set.InjOn (powerPartner p e) {a | a∈Icc 1 (2*k) ∧ ¬(4*k+1).Coprime a} := by
  intro a ha b hb he
  have haP := mem_Icc.mp ha.1
  have hbP := mem_Icc.mp hb.1
  have haNu : ¬(p^e).Coprime a := by simpa [←hn] using ha.2
  have hbNu : ¬(p^e).Coprime b := by simpa [←hn] using hb.2
  obtain ⟨hta1,hta2,haA,haM,haAM,hav,hva,hvaLt,haSum,_,_,_,_⟩ :=
    powerPartner_aux p e a hp hp3 (by omega) haNu
  obtain ⟨htb1,htb2,hbA,hbM,hbAM,hbv,hvb,hvbLt,hbSum,_,_,_,_⟩ :=
    powerPartner_aux p e b hp hp3 (by omega) hbNu
  let ta := padicValNat p a
  let tb := padicValNat p b
  let Ma := p^(e-ta)
  let Mb := p^(e-tb)
  let va := a/p^ta
  let vb := b/p^tb
  let B := p^(e-1)
  change 1≤ta at hta1
  change ta<e at hta2
  change 1≤tb at htb1
  change tb<e at htb2
  change powerPartner p e a+Ma=B+va at haSum
  change powerPartner p e b+Mb=B+vb at hbSum
  change 0<va at hva
  change 0<vb at hvb
  change 2*va<Ma at hvaLt
  change 2*vb<Mb at hvbLt
  change a=p^ta*va at hav
  change b=p^tb*vb at hbv
  have hsep (x y : ℕ) (hx : x<y) (hy : y<e) :
      3*p^(e-y)≤p^(e-x) := by
    calc
      3*p^(e-y)≤p*p^(e-y) := Nat.mul_le_mul_right _ hp3
      _=p^(e-y+1) := by rw [pow_succ']
      _≤p^(e-x) := Nat.pow_le_pow_right hp.pos (by omega)
  rcases lt_trichotomy ta tb with hlt | heq | hgt
  · have hh := hsep ta tb hlt htb2
    change 3*Mb≤Ma at hh
    omega
  · have hM : Ma=Mb := by simp [Ma,Mb,heq]
    have hv : va=vb := by omega
    rw [hav,hbv,heq,hv]
  · have hh := hsep tb ta hgt hta2
    change 3*Ma≤Mb at hh
    omega

#print axioms powerPartner_aux
#print axioms powerPartner_spec
#print axioms powerPartner_injOn
end CompositePowerPartner
