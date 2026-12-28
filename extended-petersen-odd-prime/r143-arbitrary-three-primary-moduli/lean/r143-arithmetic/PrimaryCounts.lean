/- SPDX-License-Identifier: MIT -/
import PrimaryInventory
namespace PrimaryCounts
open Finset ThreeMClassCount PrimaryInventory

theorem periodic_count (m s:ℕ) :
    ((range (s*m)).filter fun x=>m.Coprime x).card=s*m.totient := by
  induction s with
  | zero=>simp
  | succ s ih =>
    have he:range ((s+1)*m)=range (s*m)∪Ico (s*m) (s*m+m):=by
      ext x
      simp only [mem_range,mem_union,mem_Ico,Nat.add_mul,Nat.one_mul]
      omega
    have hd:Disjoint (range (s*m)) (Ico (s*m) (s*m+m)):=by
      rw [disjoint_left];intro x hx hy;have :=mem_range.mp hx;have:=mem_Ico.mp hy;omega
    rw [he,filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),ih,Nat.filter_coprime_Ico_eq_totient]
    simp [Nat.add_mul]

theorem A_image {t m:ℕ} (ht:0<t) (hm:m∣t) :
    A t m=((host t).filter (fun x=>m.Coprime x)).image (fun x=>3*x) := by
  ext x
  constructor
  · intro hx
    obtain ⟨d,hd,hx⟩:=mem_biUnion.mp hx
    have hd0:3*d∣x:=(mem_filter.mp hx).2 ▸ Nat.gcd_dvd_right (n t) x
    have h3x:3∣x:=(dvd_mul_right 3 d).trans hd0
    obtain ⟨y,rfl⟩:=h3x
    have hgd:(n t).gcd (3*y)=3*d:=(mem_filter.mp hx).2
    change (3*t).gcd (3*y)=3*d at hgd
    rw [Nat.gcd_mul_left] at hgd
    have he:t.gcd y=d:=Nat.eq_of_mul_eq_mul_left (by decide :0<3) hgd
    have hc:d.Coprime m:=(mem_filter.mp hd).2
    have hcop:m.Coprime y:=by
      have hdiv:m.gcd y∣t.gcd y:=Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hm) (Nat.gcd_dvd_right _ _)
      rw [he] at hdiv
      have h:=hc.of_dvd_left hdiv
      have heq:(m.gcd y).gcd m=m.gcd y:=Nat.gcd_eq_left (Nat.gcd_dvd_left _ _)
      change (m.gcd y).gcd m=1 at h
      rw [heq] at h
      exact h
    have hy:=mem_Icc.mp (mem_filter.mp hx).1
    change 1≤3*y∧3*y≤3*t/2 at hy
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hcop⟩,rfl⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    let d:=t.gcd y
    have hd:d∣t:=Nat.gcd_dvd_left _ _
    have hy':=mem_Icc.mp (mem_filter.mp hy).1
    have hdne:d≠t:=by
      intro h
      have hle:=Nat.gcd_le_right t (show 0<y from by omega)
      change d≤y at hle
      omega
    have hcop:d.Coprime m:=(mem_filter.mp hy).2.symm.of_dvd_left (Nat.gcd_dvd_right _ _)
    refine mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_J.mpr ⟨hd,hdne,ht.ne'⟩,hcop⟩,mem_filter.mpr ⟨?_,?_⟩⟩
    · exact mem_Icc.mpr ⟨by omega,by change 3*y≤3*t/2;omega⟩
    · change (3*t).gcd (3*y)=3*d
      rw [Nat.gcd_mul_left]

theorem A_count {r m:ℕ} (hm:1<m) (ho:Odd m) :
    2*(A (3^r*m) m).card=3^r*m.totient := by
  let t:=3^r*m
  have ht:0<t:=Nat.mul_pos (Nat.pow_pos (by decide :0<3)) (by omega)
  have hto:Odd t:=Nat.odd_mul.mpr ⟨(by decide :Odd 3).pow,ho⟩
  have hd:m∣t:=dvd_mul_left m _
  rw [A_image ht hd,card_image_of_injOn]
  swap
  · intro a _ b _ h;change 3*a=3*b at h;omega
  obtain ⟨q,hq⟩:=hto
  have htq:t=2*q+1:=by omega
  change 2*((host t).filter fun x=>m.Coprime x).card=_
  have hH:host t=Icc 1 q:=by unfold host;rw [htq];congr 1;omega
  rw [hH,folded_count (htq ▸ hd) hm,←htq]
  exact periodic_count m (3^r)

theorem U_count {r m:ℕ} (hm:0<m) (ho:Odd m) (h3:¬3∣m) :
    (U (3^r*m)).card=3^r*m.totient := by
  have hn:n (3^r*m)=3^(r+1)*m:=by change 3*(3^r*m)=_;rw [pow_succ,Nat.mul_comm (3^r) 3,Nat.mul_assoc]
  have hodd:Odd (n (3^r*m)):=by rw [hn];exact Nat.odd_mul.mpr ⟨(by decide :Odd 3).pow,ho⟩
  have hng:1<n (3^r*m):=by change 1<3*(3^r*m);have := Nat.mul_pos (Nat.pow_pos (n:=r) (by decide :0<3)) hm;omega
  have hh:=cls_count (d:=1) (q:=n (3^r*m)) (by decide) hng hodd
  rw [Nat.one_mul] at hh
  change 2*(U (3^r*m)).card=(n (3^r*m)).totient at hh
  have hc:Nat.Coprime (3^(r+1)) m:=(Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left _
  rw [hn,Nat.totient_mul hc,Nat.totient_prime_pow_succ Nat.prime_three] at hh
  have he:3^r*(3-1)*m.totient=2*(3^r*m.totient):=by simp only [show 3-1=2 by decide];ac_rfl
  rw [he] at hh
  omega

theorem C_count {r m:ℕ} (hm:1<m) (ho:Odd m) :
    2*(C (3^r*m) m).card+3^r*m.totient+1=3^r*m := by
  let t:=3^r*m
  have ht:0<t:=Nat.mul_pos (Nat.pow_pos (by decide :0<3)) (by omega)
  have hD:=ThreeMInventory.div3_card t
  change (D t).card=t/2 at hD
  rw [←A_C_eq (m:=m) ht,card_union_of_disjoint (A_C_dis t m)] at hD
  have hA:=A_count (r:=r) hm ho
  change 2*(A t m).card=3^r*m.totient at hA
  have htodd:Odd t:=Nat.odd_mul.mpr ⟨(by decide :Odd 3).pow,ho⟩
  obtain ⟨q,hq⟩:=htodd
  change 2*(C t m).card+3^r*m.totient+1=t
  omega

theorem B_count {r m:ℕ} (hm:0<m) (ho:Odd m) (h3:¬3∣m) :
    (B (3^r*m)).card+3^r*m.totient=3^r*m := by
  let t:=3^r*m
  have hsub:D t∪U t⊆host (n t):=union_subset (filter_subset _ _) (filter_subset _ _)
  have hcard:=card_le_card hsub
  rw [card_union_of_disjoint (ThreeMInventory.U_div3_disjoint t).symm,ThreeMInventory.div3_card,U_count hm ho h3] at hcard
  unfold B
  rw [card_sdiff_of_subset hsub,card_union_of_disjoint (ThreeMInventory.U_div3_disjoint t).symm,
    ThreeMInventory.div3_card,U_count hm ho h3]
  simp only [host,ThreeMInventory.n,Nat.card_Icc] at *
  have htodd:Odd t:=Nat.odd_mul.mpr ⟨(by decide :Odd 3).pow,ho⟩
  obtain ⟨q,hq⟩:=htodd
  change 3*t/2+1-1-(t/2+3^r*m.totient)+3^r*m.totient=t
  omega

#print axioms periodic_count
#print axioms A_count
#print axioms U_count
#print axioms C_count
#print axioms B_count
end PrimaryCounts
