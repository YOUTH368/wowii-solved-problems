/- SPDX-License-Identifier: MIT -/
import FivePathArithmetic
import Mathlib.GroupTheory.OrderOfElement

namespace ThreePathArithmetic
open Finset Relation FiveRowConnectivity FivePathArithmetic

theorem mul_eq_mod (L m : ℕ) (h : ZMod L) (ho : addOrderOf h = m) (u v : ℕ) :
    (u : ZMod L)*h = (v : ZMod L)*h ↔ u%m=v%m := by
  rw [←nsmul_eq_mul,←nsmul_eq_mul,nsmul_eq_nsmul_iff_modEq,ho]
  rfl

theorem order_zero (L m : ℕ) (h : ZMod L) (ho : addOrderOf h=m) :
    (m:ZMod L)*h=0 := by
  have hh : m%m=0%m := by simp
  simpa using (mul_eq_mod L m h ho m 0).mpr hh

theorem span (L a : ℕ) (hL : 0<L) (hg : L.gcd a=3)
    (f : ZMod L →+* ZMod 3) (x : ZMod L) (hx : f x=0) :
    ∃ q:ℕ, q<L/3 ∧ x=(q:ZMod L)*(a:ZMod L) := by
  let : NeZero L := ⟨by omega⟩
  have hval : (x.val : ZMod 3)=0 := by rw [←map_natCast f,ZMod.natCast_zmod_val,hx]
  obtain ⟨s,hs⟩ := (ZMod.natCast_eq_zero_iff x.val 3).mp hval
  have hh : (a:ZMod L)*(a:ZMod L)⁻¹=3 := by
    rw [ZMod.mul_inv_eq_gcd,ZMod.val_natCast,←Nat.gcd_rec, hg]
    norm_num
  let z := ((s:ZMod L)*(a:ZMod L)⁻¹).val
  have he : x = (z:ZMod L)*(a:ZMod L) := by
    dsimp [z]
    rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm ((a:ZMod L)⁻¹), hh]
    rw [←ZMod.natCast_zmod_val x,hs,Nat.cast_mul]
    ring
  have ho : addOrderOf (a:ZMod L)=L/3 := by rw [ZMod.addOrderOf_coe a (by omega),hg]
  have hm : 0<L/3 := by
    have hh := Nat.gcd_dvd_left L a
    rw [hg] at hh
    obtain ⟨v,hv⟩:=hh
    omega
  refine ⟨z%(L/3),Nat.mod_lt _ hm,he.trans ?_⟩
  exact (mul_eq_mod L (L/3) _ ho z (z%(L/3))).mpr (by simp)

def T (L : ℕ) (B C : ZMod L) (i : Fin 5) : ZMod L :=
  if i=0 then 0 else if i=1 then -B else if i=2 then C-B else if i=3 then 2*C-B else 2*(C-B)

def pos (r : ℕ) (i : Fin 5) : ℕ :=
  if i=2 then r else if i=4 then 2*r else 0

def cls (i : Fin 5) : Fin 3 := if i=1 then 1 else if i=3 then 2 else 0

def gap (m r : ℕ) (i : Fin 5) : ℕ :=
  if i=0 then r else if i=2 then r else if i=4 then m-2*r else m

theorem path_positions (L : ℕ) (B C h : ZMod L) (r : ℕ)
    (hr : C-B = (r:ZMod L)*h) (i : Fin 5) :
    T L B C i = (if cls i=1 then -B else if cls i=2 then 2*C-B else 0) + (pos r i:ZMod L)*h := by
  fin_cases i <;> simp [T,cls,pos,hr,mul_assoc]

theorem cls_map (L : ℕ) (f : ZMod L →+* ZMod 3) (B C : ZMod L)
    (hc : f C=f B) (i:Fin 5) :
    f (T L B C i) = (if cls i=1 then -f B else if cls i=2 then f B else 0) := by
  fin_cases i <;> simp [T,cls,hc,map_ofNat]
  ring

theorem cls_values (s : ZMod 3) (hs : s≠0) :
    Function.Injective (fun c : Fin 3 => if c=1 then -s else if c=2 then s else 0) ∧
      Function.Surjective (fun c : Fin 3 => if c=1 then -s else if c=2 then s else 0) := by
  have hm : s≠ -s := ZMod.ne_neg_self (by decide) hs
  have hn : -s≠0 := neg_ne_zero.mpr hs
  have hmn : -s≠s := Ne.symm hm
  constructor
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp at he ⊢ <;>
      exact False.elim (by first | exact hs he | exact hs he.symm | exact hn he | exact hn he.symm | exact hm he | exact hmn he)
  · exact Finite.surjective_of_injective (by
      intro i j he
      -- The codomain and domain have the same finite cardinal, via the canonical ZMod/Fin equivalence.
      fin_cases i <;> fin_cases j <;> simp at he ⊢ <;>
        exact False.elim (by first | exact hs he | exact hs he.symm | exact hn he | exact hn he.symm | exact hm he | exact hmn he))

theorem gap_properties (m r : ℕ) (hr : 0<r) (hrm : 2*r<m) (i : Fin 5) :
    0<gap m r i ∧ cls (nextThree i)=cls i ∧
      (pos r i+gap m r i)%m=pos r (nextThree i) := by
  fin_cases i <;> simp [gap,pos,cls,nextThree] <;>
    first | (rw [Nat.mod_eq_of_lt (by omega)]; omega) | (rw [show 2*r+(m-2*r)=m by omega,Nat.mod_self]; omega) | omega

theorem no_between (m r : ℕ) (hr : 0<r) (hrm : 2*r<m)
    (i j : Fin 5) (hc : cls i=cls j) (s : ℕ) (hs : 0<s) (hst : s<gap m r i) :
    (pos r i+s)%m≠pos r j := by
  have hsmall : pos r i+s<m := by
    fin_cases i <;> simp [pos,gap] at hst ⊢ <;> omega
  rw [Nat.mod_eq_of_lt hsmall]
  fin_cases i <;> fin_cases j <;> simp [cls,pos,gap] at hc hst ⊢ <;> omega

theorem three_core (L m : ℕ) (h B C : ZMod L)
    (f : ZMod L →+* ZMod 3) (hz : f h=0) (hb : f B≠0) (hc : f C=f B)
    (ho : addOrderOf h=m) (r:ℕ) (hr:0<r) (hrm:2*r<m) (hBC:C-B=(r:ZMod L)*h)
    (hspan : ∀ x:ZMod L,f x=0→∃q:ℕ,q<m ∧ x=(q:ZMod L)*h) :
    Function.Injective (T L B C) ∧
      (∀ x, ∃ i:Fin 5,∃ t:ℕ,(fun u : ZMod L=>u+h)^[t] x=T L B C i) ∧
      (∀ i:Fin 5, EqvGen (Adj (fun u : ZMod L=>u+h) (T L B C))
        (T L B C i+h) (T L B C (nextThree i))) := by
  let base := fun i:Fin 5 => if cls i=1 then -B else if cls i=2 then 2*C-B else 0
  have hpos (i:Fin 5) : T L B C i=base i+(pos r i:ZMod L)*h := path_positions L B C h r hBC i
  have hclasses (i j:Fin 5) (he:f (T L B C i)=f (T L B C j)) : cls i=cls j := by
    rw [cls_map L f B C hc i,cls_map L f B C hc j] at he
    exact (cls_values (f B) hb).1 he
  have hposlt (i:Fin 5) : pos r i<m := by fin_cases i <;> simp [pos] <;> omega
  have hbase (i j:Fin 5) (hij:cls i=cls j) : base i=base j := by simp [base,hij]
  refine ⟨?_,?_,?_⟩
  · intro i j he
    have hcl := hclasses i j (congrArg f he)
    rw [hpos i,hpos j,hbase i j hcl,add_left_cancel_iff] at he
    have hh := (mul_eq_mod L m h ho (pos r i) (pos r j)).mp he
    rw [Nat.mod_eq_of_lt (hposlt i),Nat.mod_eq_of_lt (hposlt j)] at hh
    fin_cases i <;> fin_cases j <;> simp [cls,pos] at hcl hh ⊢ <;> omega
  · intro x
    obtain ⟨c,hc'⟩ := (cls_values (f B) hb).2 (f x)
    have he : ∃i:Fin 5, cls i=c := by
      fin_cases c
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨3,rfl⟩
    obtain ⟨i,hi⟩:=he
    have hfx : f (T L B C i - x)=0 := by
      change (if c=1 then -f B else if c=2 then f B else 0)=f x at hc'
      rw [map_sub,cls_map L f B C hc,hi,hc',sub_self]
    obtain ⟨q,_,hq⟩:=hspan _ hfx
    refine ⟨i,q,?_⟩
    rw [iterate_add,←hq]
    ring
  · intro i
    obtain ⟨hgap,hcls,hend⟩:=gap_properties m r hr hrm i
    let q := gap m r i
    apply segment (fun u : ZMod L=>u+h) (T L B C) i (nextThree i) (q-1)
    · rw [iterate_add,hpos i,hpos (nextThree i),hbase (nextThree i) i hcls]
      have he := (mul_eq_mod L m h ho (pos r i+q) (pos r (nextThree i))).mpr
        (by rw [Nat.mod_eq_of_lt (hposlt _)]; exact hend)
      rw [Nat.cast_add] at he
      have hq : ((q-1:ℕ):ZMod L)+1=q := by rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one,sub_add_cancel]
      linear_combination (congrArg (fun x:ZMod L=>x*h) hq)+he
    · intro s hs hm
      obtain ⟨j,_,hj⟩:=mem_image.mp hm
      rw [iterate_add] at hj
      have hj' : f (T L B C j)= f (T L B C i) := by rw [hj,map_add,map_add,map_mul,hz,mul_zero,add_zero,add_zero]
      have hcl := hclasses i j hj'.symm
      rw [hpos j,hpos i,hbase j i hcl.symm] at hj
      have he : ((pos r i+1+s:ℕ):ZMod L)*h = (pos r j:ZMod L)*h := by
        push_cast
        linear_combination -hj
      have he' := (mul_eq_mod L m h ho _ _).mp he
      rw [Nat.mod_eq_of_lt (hposlt j)] at he'
      exact no_between m r hr hrm i j hcl (1+s) (by omega) (by omega)
        (by simpa [Nat.add_assoc] using he')

/-- The actual gcd-three row witness, with independent sign alignment of
the two units and simultaneous reversal when the first gap is long. -/
theorem three_path (L a : ℕ) (hL : 0<L) (hodd : Odd L) (hg : L.gcd a=3)
    (B C : ZMod L) (hb : IsUnit B) (hc : IsUnit C)
    (hne : C≠B) (hne' : C≠-B) :
    ∃ D E : ZMod L, (D=B ∨ D= -B) ∧ (E=C ∨ E= -C) ∧
      ∃ P : Fin 5→ZMod L,
      Function.Injective P ∧ P 1=P 0-D ∧ P 2=P 1+E ∧
      P 3=P 2+E ∧ P 4=P 3-D ∧
      (∀ x, ∃ i:Fin 5, ∃ t:ℕ,(fun u : ZMod L=>u+(a:ZMod L))^[t] x=P i) ∧
      (∀ i:Fin 5,EqvGen (Adj (fun u : ZMod L=>u+(a:ZMod L)) P)
        (P i+(a:ZMod L)) (P (nextThree i))) := by
  have hdiv := Nat.gcd_dvd_left L a
  have hadiv := Nat.gcd_dvd_right L a
  rw [hg] at hdiv hadiv
  let f := ZMod.castHom hdiv (ZMod 3)
  let m := L/3
  have hmul : L=3*m := by dsimp [m]; exact (Nat.mul_div_cancel' hdiv).symm
  have hm : 0<m := by omega
  have hmodd : Odd m := by
    obtain ⟨z,hz⟩:=hodd
    exact Nat.odd_iff.mpr (by omega)
  have hz : f (a:ZMod L)=0 := by rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff a 3).mpr hadiv
  have hfB : f B≠0 := (hb.map f).ne_zero
  have hfC : f C≠0 := (hc.map f).ne_zero
  have ho : addOrderOf (a:ZMod L)=m := by rw [ZMod.addOrderOf_coe a (by omega),hg]
  have hs (x:ZMod L) (hx:f x=0) : ∃q:ℕ,q<m ∧ x=(q:ZMod L)*(a:ZMod L) := span L a hL hg f x hx
  have align : ∃ E:ZMod L, (E=C ∨ E= -C) ∧ f E=f B ∧ E≠B := by
    by_cases hh : f C=f B
    · exact ⟨C,Or.inl rfl,hh,hne⟩
    · obtain ⟨i,hi⟩:=(cls_values (f B) hfB).2 (f C)
      fin_cases i
      · exfalso
        exact hfC (by simpa using hi.symm)
      · refine ⟨-C,Or.inr rfl,?_,?_⟩
        · have he : -f B=f C := by simpa using hi
          rw [map_neg,←he,neg_neg]
        · intro he
          apply hne'
          linear_combination -he
      · exact False.elim (hh (by simpa using hi.symm))
  obtain ⟨E,hE,hEq,hNE⟩:=align
  have hdiff : f (E-B)=0 := by rw [map_sub,hEq,sub_self]
  obtain ⟨r,hrm,hr⟩:=hs _ hdiff
  have hr0 : 0<r := by
    by_contra! h
    have h0:r=0:=by omega
    rw [h0,Nat.cast_zero,zero_mul,sub_eq_zero] at hr
    exact hNE hr
  have finish (D F:ZMod L) (hfD:f D≠0) (hfF:f F=f D) (s:ℕ) (hs0:0<s) (hsm:2*s<m)
      (hsF:F-D=(s:ZMod L)*(a:ZMod L)) :
      ∃ P : Fin 5→ZMod L,
      Function.Injective P ∧ P 1=P 0-D ∧ P 2=P 1+F ∧
      P 3=P 2+F ∧ P 4=P 3-D ∧
      (∀ x, ∃ i:Fin 5, ∃ t:ℕ,(fun u : ZMod L=>u+(a:ZMod L))^[t] x=P i) ∧
      (∀ i:Fin 5,EqvGen (Adj (fun u : ZMod L=>u+(a:ZMod L)) P)
        (P i+(a:ZMod L)) (P (nextThree i))) := by
    obtain ⟨hi,hcov,hseg⟩:=three_core L m (a:ZMod L) D F f hz hfD hfF ho s hs0 hsm hsF hs
    exact ⟨T L D F,hi,by simp [T],by simp [T];ring,by simp [T];ring,by simp [T];ring,hcov,hseg⟩
  by_cases hshort : 2*r<m
  · exact ⟨B,E,Or.inl rfl,hE,finish B E hfB hEq r hr0 hshort hr⟩
  · have hml : m%2=1 := Nat.odd_iff.mp hmodd
    let s := m-r
    have hs0 : 0<s := by omega
    have hsm : 2*s<m := by omega
    have hsF : -E-(-B)=(s:ZMod L)*(a:ZMod L) := by
      dsimp [s]
      rw [Nat.cast_sub (by omega : r≤m),sub_mul, order_zero L m _ ho]
      linear_combination -hr
    have hnegE : -E=C ∨ -E= -C := by rcases hE with he|he <;> simp [he]
    exact ⟨-B,-E,Or.inr rfl,hnegE,
      finish (-B) (-E) (by simpa using hfB)
        (by simp [hEq]) s hs0 hsm hsF⟩

#print axioms span
#print axioms three_core
#print axioms three_path
end ThreePathArithmetic
