/- SPDX-License-Identifier: MIT -/
import CompositeSemiprimeBand

namespace CompositeSignedSemiprimePartner
open Finset CompositeSemiprimePartner

def signedPPartner (p q v : ℕ) : ℕ := if p∣v then 2*q-v else v

def signedSemiprimePartner (p q a : ℕ) : ℕ :=
  if p∣a then signedPPartner p q (a/p) else qPartner p q (a/q)

theorem signedPPartner_spec (p q v : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5≤p) (hpq : p<q) (hv0 : 0<v) (hv : 2*v<q) :
    let b := signedPPartner p q v
    0<b ∧ 2*b<p*q ∧ 2*b<4*q ∧ (b=v ∨ b+v=2*q) ∧ (p*q).Coprime b ∧
      b%2=(p*v)%2 ∧ ∃ j, (p*b=p*v+j*(p*q) ∨ p*b+p*v=j*(p*q)) := by
  dsimp only
  let b := signedPPartner p q v
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  have hpnq : ¬ p∣q := hp.coprime_iff_not_dvd.mp hcop
  have hpn2 : ¬ p∣2 := fun hd=> (by omega : ¬p≤2) (Nat.le_of_dvd (by decide) hd)
  have hpn2q : ¬ p∣2*q := fun hd => (hp.dvd_mul.mp hd).elim hpn2 hpnq
  have hvq : v<q := by omega
  have hqv : ¬q∣v := fun hd => (not_lt_of_ge (Nat.le_of_dvd hv0 hd)) hvq
  have hb0 : 0<b := by unfold b signedPPartner; split <;> omega
  have hb4 : 2*b<4*q := by unfold b signedPPartner; split <;> omega
  have hbPQ : 2*b<p*q := hb4.trans (Nat.mul_lt_mul_of_pos_right (by omega) hq.pos)
  have hrel : b=v ∨ b+v=2*q := by unfold b signedPPartner; split <;> omega
  have hqn : ¬ q∣b := by
    intro hd
    rcases hrel with he | he
    · rw [he] at hd; exact hqv hd
    · have hh : q∣2*q := dvd_mul_left q 2
      rw [←he] at hh
      have h := Nat.dvd_sub hh hd
      rw [Nat.add_sub_cancel_left] at h
      exact hqv h
  have hpn : ¬ p∣b := by
    unfold b signedPPartner
    split
    · rename_i hd
      intro he
      have hh := Nat.dvd_add he hd
      have hz : 2*q-v+v=2*q := by omega
      rw [hz] at hh
      exact hpn2q hh
    · assumption
  have hunit : (p*q).Coprime b :=
    (hp.coprime_iff_not_dvd.mpr hpn).mul_left (hq.coprime_iff_not_dvd.mpr hqn)
  have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hpar : b%2=(p*v)%2 := by
    rw [Nat.mul_mod,hpodd,one_mul,Nat.mod_mod]
    unfold b signedPPartner
    split <;> omega
  have hcong : ∃ j, (p*b=p*v+j*(p*q) ∨ p*b+p*v=j*(p*q)) := by
    rcases hrel with he | he
    · use 0
      exact Or.inl (by simp [he])
    · use 2
      right
      calc
        p*b+p*v=p*(b+v) := by ring
        _=2*(p*q) := by rw [he]; ring
  exact ⟨hb0,hbPQ,hb4,hrel,hunit,hpar,hcong⟩

theorem qPartner_shift_bounds (p q w t : ℕ) (hp5 : 5≤p) (hpq : p<q) (hband : 4*q<p*(q-11))
    (hw0 : 0<w) (hw : 2*w<p) (htlo : q/4-2≤t) (hthi : t≤q/4-1) :
    0<w+2*p*t ∧ 4*q<2*(w+2*p*t) ∧
      2*(w+2*p*t)<p*q ∧ p*(q-11)<2*(w+2*p*t) := by
  have hq12 : 12≤q := by
    by_contra! h
    have hz : q-11=0 := by omega
    rw [hz,mul_zero] at hband
    omega
  have hqlo : q≤4*t+11 := by omega
  have hqhi : 4*t+4≤q := by omega
  have hmulhi := Nat.mul_le_mul_left p hqhi
  have heHi : p*(4*t+4)=4*p*t+4*p := by ring
  rw [heHi] at hmulhi
  have hprod : p*(q-11)≤p*(4*t) := Nat.mul_le_mul_left p (by omega)
  have hpeq : p*(4*t)=4*p*t := by ring
  rw [hpeq] at hprod
  have hex : 2*(w+2*p*t)=2*w+4*p*t := by ring
  rw [hex]
  omega

theorem qPartner_spec (p q w : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5≤p) (hpq : p<q) (hband : 4*q<p*(q-11)) (hw0 : 0<w) (hw : 2*w<p) :
    let b := qPartner p q w
    0<b ∧ 2*b<p*q ∧ 4*q<2*b ∧ p*(q-11)<2*b ∧
      b%p=w ∧ (p*q).Coprime b ∧ b%2=(q*w)%2 ∧
      ∃ j, q*b=q*w+j*(p*q) := by
  dsimp only
  let b1 := w+2*p*(q/4-1)
  let b2 := w+2*p*(q/4-2)
  let b := qPartner p q w
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  have hqnp : ¬q∣p := hq.coprime_iff_not_dvd.mp hcop.symm
  have hqn2 : ¬q∣2 := fun hd=> (by omega : ¬q≤2) (Nat.le_of_dvd (by decide) hd)
  have hqnd : ¬ q∣2*p := fun hd => (hq.dvd_mul.mp hd).elim hqn2 hqnp
  have hq12 : 12≤q := by
    by_contra! h
    have hz : q-11=0 := by omega
    rw [hz,mul_zero] at hband
    omega
  have hstep : b1=b2+2*p := by
    dsimp [b1,b2]
    have heq : q/4-1=q/4-2+1 := by omega
    rw [heq,Nat.mul_add]
    simp
    ring
  have hqavoid : ¬q∣b := by
    change ¬q∣(if q∣b1 then b2 else b1)
    split
    · rename_i hd
      intro he
      have h := Nat.dvd_sub hd he
      rw [hstep,Nat.add_sub_cancel_left] at h
      exact hqnd h
    · assumption
  have ht1 := qPartner_shift_bounds p q w (q/4-1) hp5 hpq hband hw0 hw (by omega) le_rfl
  have ht2 := qPartner_shift_bounds p q w (q/4-2) hp5 hpq hband hw0 hw le_rfl (by omega)
  have hb : 0<b ∧ 4*q<2*b ∧ 2*b<p*q ∧ p*(q-11)<2*b := by
    change 0<(if q∣b1 then b2 else b1) ∧
      4*q<2*(if q∣b1 then b2 else b1) ∧ 2*(if q∣b1 then b2 else b1)<p*q ∧
      p*(q-11)<2*(if q∣b1 then b2 else b1)
    split <;> assumption
  have hmodt (t : ℕ) : (w+2*p*t)%p=w := by
    have heq : w+2*p*t=w+p*(2*t) := by ring
    rw [heq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : w<p)]
  have hmod : b%p=w := by
    change (if q∣b1 then b2 else b1)%p=w
    split <;> exact hmodt _
  have hpavoid : ¬p∣b := by
    intro hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    omega
  have hunit : (p*q).Coprime b :=
    (hp.coprime_iff_not_dvd.mpr hpavoid).mul_left (hq.coprime_iff_not_dvd.mpr hqavoid)
  have hqodd := hq.eq_two_or_odd.resolve_left (by omega)
  have hpart (t : ℕ) : (w+2*p*t)%2=(q*w)%2 := by
    rw [Nat.mul_mod,hqodd,one_mul,Nat.mod_mod]
    have heq : w+2*p*t=w+2*(p*t) := by ring
    rw [heq,Nat.add_mul_mod_self_left]
  have hpar : b%2=(q*w)%2 := by
    change (if q∣b1 then b2 else b1)%2=(q*w)%2
    split <;> exact hpart _
  have hcong : ∃ j, q*b=q*w+j*(p*q) := by
    change ∃ j, q*(if q∣b1 then b2 else b1)=q*w+j*(p*q)
    split
    · exact ⟨2*(q/4-2),by dsimp [b2]; ring⟩
    · exact ⟨2*(q/4-1),by dsimp [b1]; ring⟩
  exact ⟨hb.1,hb.2.2.1,hb.2.1,hb.2.2.2,hmod,hunit,hpar,hcong⟩

theorem signedSemiprimePartner_spec (k p q a : ℕ)
    (hn : 4*k+1=p*q) (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5≤p) (hpq : p<q) (hband : 4*q<p*(q-11))
    (ha : a∈Icc 1 (2*k)) (hnu : ¬(4*k+1).Coprime a) :
    let b := signedSemiprimePartner p q a
    b∈Icc 1 (2*k) ∧ (4*k+1).Coprime b ∧ b%2=a%2 ∧
      ∃ A M j, 3≤A ∧ 3≤M ∧ 4*k+1=A*M ∧ (A*b=a+j*(4*k+1) ∨ A*b+a=j*(4*k+1)) := by
  dsimp only
  have ha' := mem_Icc.mp ha
  have hapos : 0<a ∧ 2*a<p*q := by omega
  have hnu' : ¬(p*q).Coprime a := by rwa [hn] at hnu
  unfold signedSemiprimePartner
  split
  · rename_i hd
    obtain ⟨he,hv0,hv⟩ := folded_quotient_bounds p q a hp.pos hapos hd
    obtain ⟨hb0,hbPQ,_,_,hunit,hpar,j,hcong⟩ :=
      signedPPartner_spec p q (a/p) hp hq hp5 hpq hv0 hv
    refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by rwa [hn],?_,p,q,j,by omega,by omega,hn,?_⟩
    · exact hpar.trans (congrArg (fun x:ℕ=>x%2) he.symm)
    · rw [←he] at hcong
      simpa only [hn] using hcong
  · rename_i hnd
    have hd := (semiprime_nonunit_classes p q a hp hq hnu').resolve_left hnd
    obtain ⟨he,hv0,hv⟩ := folded_quotient_bounds q p a hq.pos (by simpa [mul_comm p q] using hapos) hd
    obtain ⟨hb0,hbPQ,_,_,_,hunit,hpar,j,hcong⟩ :=
      qPartner_spec p q (a/q) hp hq hp5 hpq hband hv0 hv
    refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by rwa [hn],?_,q,p,j,by omega,by omega,by simpa [mul_comm] using hn,?_⟩
    · exact hpar.trans (congrArg (fun x:ℕ=>x%2) he.symm)
    · left
      rw [←he] at hcong
      simpa only [hn] using hcong

/-- Sharp separation of the low p-class and high q-class partner bands. -/
theorem signedSemiprimePartner_bands (k p q a : ℕ)
    (hn : 4*k+1=p*q) (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5≤p) (hpq : p<q) (hband : 4*q<p*(q-11))
    (ha : a∈Icc 1 (2*k)) (hnu : ¬(4*k+1).Coprime a) :
    (p∣a → 2*signedSemiprimePartner p q a<4*q) ∧
    (¬p∣a → 4*q<2*signedSemiprimePartner p q a ∧
      p*(q-11)<2*signedSemiprimePartner p q a) := by
  have ha' := mem_Icc.mp ha
  have hapos : 0<a ∧ 2*a<p*q := by omega
  have hnu' : ¬(p*q).Coprime a := by rwa [hn] at hnu
  constructor
  · intro hd
    obtain ⟨_,hv0,hv⟩ := folded_quotient_bounds p q a hp.pos hapos hd
    simpa [signedSemiprimePartner,hd] using (signedPPartner_spec p q (a/p) hp hq hp5 hpq hv0 hv).2.2.1
  · intro hnd
    have hd := (semiprime_nonunit_classes p q a hp hq hnu').resolve_left hnd
    obtain ⟨_,hv0,hv⟩ := folded_quotient_bounds q p a hq.pos (by simpa [mul_comm p q] using hapos) hd
    obtain ⟨_,_,h5,hbig,_,_,_,_⟩ := qPartner_spec p q (a/q) hp hq hp5 hpq hband hv0 hv
    simpa [signedSemiprimePartner,hnd] using And.intro h5 hbig

theorem signedSemiprimePartner_injOn (k p q : ℕ)
    (hn : 4*k+1=p*q) (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5≤p) (hpq : p<q) (hband : 4*q<p*(q-11)) :
    Set.InjOn (signedSemiprimePartner p q) {a | a∈Icc 1 (2*k) ∧ ¬(4*k+1).Coprime a} := by
  intro a ha b hb he
  have ha' := mem_Icc.mp ha.1
  have hb' := mem_Icc.mp hb.1
  have hapos : 0<a ∧ 2*a<p*q := by omega
  have hbpos : 0<b ∧ 2*b<p*q := by omega
  have haNu : ¬(p*q).Coprime a := by simpa [←hn] using ha.2
  have hbNu : ¬(p*q).Coprime b := by simpa [←hn] using hb.2
  have hba := signedSemiprimePartner_bands k p q a hn hp hq hp5 hpq hband ha.1 ha.2
  have hbb := signedSemiprimePartner_bands k p q b hn hp hq hp5 hpq hband hb.1 hb.2
  by_cases hpa : p∣a <;> by_cases hpb : p∣b
  · obtain ⟨haEq,hav0,hav⟩ := folded_quotient_bounds p q a hp.pos hapos hpa
    obtain ⟨hbEq,hbv0,hbv⟩ := folded_quotient_bounds p q b hp.pos hbpos hpb
    have haRel := (signedPPartner_spec p q (a/p) hp hq hp5 hpq hav0 hav).2.2.2.1
    have hbRel := (signedPPartner_spec p q (b/p) hp hq hp5 hpq hbv0 hbv).2.2.2.1
    simp only [signedSemiprimePartner,if_pos hpa,if_pos hpb] at he
    change signedPPartner p q (a/p)=signedPPartner p q (b/p) at he
    have hqEq : a/p=b/p := by
      rcases haRel with haR|haR <;> rcases hbRel with hbR|hbR <;> omega
    rw [haEq,hbEq,hqEq]
  · have hlow := hba.1 hpa
    have hhigh := (hbb.2 hpb).1
    omega
  · have hlow := hbb.1 hpb
    have hhigh := (hba.2 hpa).1
    omega
  · have hqa := (semiprime_nonunit_classes p q a hp hq haNu).resolve_left hpa
    have hqb := (semiprime_nonunit_classes p q b hp hq hbNu).resolve_left hpb
    obtain ⟨haEq,hav0,hav⟩ := folded_quotient_bounds q p a hq.pos (by simpa [mul_comm p q] using hapos) hqa
    obtain ⟨hbEq,hbv0,hbv⟩ := folded_quotient_bounds q p b hq.pos (by simpa [mul_comm p q] using hbpos) hqb
    have haMod := (qPartner_spec p q (a/q) hp hq hp5 hpq hband hav0 hav).2.2.2.2.1
    have hbMod := (qPartner_spec p q (b/q) hp hq hp5 hpq hband hbv0 hbv).2.2.2.2.1
    simp only [signedSemiprimePartner,if_neg hpa,if_neg hpb] at he
    have hqEq : a/q=b/q := haMod.symm.trans ((congrArg (fun x:ℕ=>x%p) he).trans hbMod)
    rw [haEq,hbEq,hqEq]

#print axioms signedPPartner_spec
#print axioms qPartner_shift_bounds
#print axioms qPartner_spec
#print axioms signedSemiprimePartner_spec
#print axioms signedSemiprimePartner_bands
#print axioms signedSemiprimePartner_injOn
end CompositeSignedSemiprimePartner
