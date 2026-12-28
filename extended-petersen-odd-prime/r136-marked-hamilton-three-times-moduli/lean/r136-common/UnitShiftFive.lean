/- SPDX-License-Identifier: MIT -/
import FivePathKeyed
import GridReorient
import FivePathArithmetic
namespace UnitShiftFive
open GridKeyedAssembly GridDirectionSign GridReorient
open FiveRowConnectivity FivePathArithmetic FiveCutSystem
open ThreeRectangleTransport
variable {d L:ℕ} [NeZero L]

theorem folded (hodd:L%2=1) (x:ZMod L) (hx:x≠0) :
    ∃ B:ℕ,0<B ∧ 2*B<L ∧ ((B:ZMod L)=x∨(B:ZMod L)=-x) := by
  have hv:=x.val_lt
  have hpos:0<x.val:=by
    by_contra! h
    apply hx
    exact ZMod.val_injective L (by rw [ZMod.val_zero];omega)
  by_cases h:2*x.val<L
  · exact ⟨x.val,hpos,h,Or.inl (ZMod.natCast_zmod_val x)⟩
  · refine ⟨L-x.val,by omega,by omega,Or.inr ?_⟩
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val]

theorem scaled_fold (hodd:L%2=1) (u:(ZMod L)ˣ) (x:ZMod L) (hx:x≠0) :
    ∃ B:ℕ,0<B ∧ 2*B<L ∧ ((B:ZMod L)*u=x∨(B:ZMod L)*u=-x) := by
  have hne:x*(↑u⁻¹:ZMod L)≠0:=by
    intro he
    have hh:=congrArg (fun z:ZMod L=>z*(u:ZMod L)) he
    simp [mul_assoc] at hh
    exact hx hh
  obtain ⟨B,hB,hb,h⟩:=folded hodd (x*(↑u⁻¹:ZMod L)) hne
  refine ⟨B,hB,hb,?_⟩
  rcases h with h|h
  · left;rw [h,mul_assoc,Units.inv_mul,mul_one]
  · right;rw [h,neg_mul,mul_assoc,Units.inv_mul,mul_one]

set_option maxHeartbeats 1000000 in
theorem ordered (k a b c:ℕ) (hk:0<k) (hn:d*L=4*k+1)
    (hd:3≤d) (hdo:d%2=1) (hL:5≤L) (ha:d.Coprime a) (hb:b.Coprime L) (hc:c.Coprime L)
    (hinj:Function.Injective (actDir k d a b c)) (hno:∀i j,actDir k d a b c i≠-actDir k d a b c j)
    (u:(ZMod L)ˣ) (hu:(u:ZMod L)=a) (B C:ℕ) (hB:0<B) (hBC:B<C) (hC:2*C<L)
    (hbs:(B:ZMod L)*u=b∨(B:ZMod L)*u=-(b:ZMod L))
    (hcs:(C:ZMod L)*u=c∨(C:ZMod L)*u=-(c:ZMod L)) :
    ∀x y z:W k,KeyedTriple k a (d*b:ℕ) (d*c:ℕ) x y z := by
  let b':ℕ:=((B:ZMod L)*u).val
  let c':ℕ:=((C:ZMod L)*u).val
  have hbc:(b':ZMod L)=(B:ZMod L)*u:=ZMod.natCast_zmod_val _
  have hcc:(c':ZMod L)=(C:ZMod L)*u:=ZMod.natCast_zmod_val _
  have hb':(b':ZMod L)=b∨(b':ZMod L)=-(b:ZMod L):=by rw [hbc];exact hbs
  have hc':(c':ZMod L)=c∨(c':ZMod L)=-(c:ZMod L):=by rw [hcc];exact hcs
  have hbU:IsUnit (b:ZMod L):=(ZMod.isUnit_iff_coprime b L).mpr hb
  have hcU:IsUnit (c:ZMod L):=(ZMod.isUnit_iff_coprime c L).mpr hc
  have hb'cop:b'.Coprime L:=by
    apply (ZMod.isUnit_iff_coprime b' L).mp
    rcases hb' with h|h <;> rw [h]
    · exact hbU
    · exact hbU.neg
  have hc'cop:c'.Coprime L:=by
    apply (ZMod.isUnit_iff_coprime c' L).mp
    rcases hc' with h|h <;> rw [h]
    · exact hcU
    · exact hcU.neg
  obtain ⟨T,hT,h01,h12,h23,h34,hcover,hseg⟩:=unit_path L B C hB hBC hC u
  have hsteps:Steps (b':ZMod L) (c':ZMod L) T:=by
    intro p b
    cases p <;> cases b
    · right
      change T 0 = T 1 + (b':ZMod L)
      rw [hbc,h01];ring
    · left
      change T 3 = T 2 + (c':ZMod L)
      rwa [hcc]
    · right
      change T 3 = T 4 + (b':ZMod L)
      rw [hbc,h34];ring
    · left
      change T 2 = T 1 + (c':ZMod L)
      rwa [hcc]
  have hrow:=FiveRowConnectivity.connected (fun r:ZMod L=>r+u) T hcover (cut_connected_one _ _ hseg)
  have hrow' : ∀x y:ZMod L,Relation.EqvGen (FiveRowConnectivity.Adj (fun r=>r+(a:ZMod L)) T) x y := by
    simpa only [hu] using hrow
  exact signs_suffice k d L a b c b' c' hn hinj hno hb' hc' (fun hi hn' x y z=>
    FivePathKeyed.keyed k a b' c' hk hn hd hdo hL ha hb'cop hc'cop hi hn' T hT hsteps hrow' x y z)

theorem keyed (k a b c:ℕ) (hk:0<k) (hn:d*L=4*k+1)
    (hd:3≤d) (hdo:d%2=1) (hL:5≤L) (hodd:L%2=1)
    (ha:d.Coprime a) (haL:a.Coprime L) (hb:b.Coprime L) (hc:c.Coprime L)
    (hinj:Function.Injective (actDir k d a b c)) (hno:∀i j,actDir k d a b c i≠-actDir k d a b c j)
    (x y z:W k) : KeyedTriple k a (d*b:ℕ) (d*c:ℕ) x y z := by
  let : Fact (1<L):=⟨by omega⟩
  obtain ⟨u,hu⟩:=(ZMod.isUnit_iff_coprime a L).mpr haL
  have hb0:IsUnit (b:ZMod L):=(ZMod.isUnit_iff_coprime b L).mpr hb
  have hc0:IsUnit (c:ZMod L):=(ZMod.isUnit_iff_coprime c L).mpr hc
  obtain ⟨B,hB,hBL,hBs⟩:=scaled_fold hodd u (b:ZMod L) hb0.ne_zero
  obtain ⟨C,hC,hCL,hCs⟩:=scaled_fold hodd u (c:ZMod L) hc0.ne_zero
  have hne:B≠C:=by
    intro he
    subst C
    have hbc:(b:ZMod L)=c∨(b:ZMod L)=-(c:ZMod L):=by
      rcases hBs with h|h <;> rcases hCs with h'|h'
      · exact Or.inl (h.symm.trans h')
      · exact Or.inr (h.symm.trans h')
      · exact Or.inr (by rw [←neg_neg (b:ZMod L),←h,h'])
      · exact Or.inl (neg_injective (h.symm.trans h'))
    rcases hbc with he|he
    · have hh:=lifted_equal hn b c he
      exact (by decide : (1:Fin 3)≠2) (hinj (by simpa [actDir] using hh))
    · have hh:=lifted_neg hn b c he
      exact hno 1 2 (by simpa [actDir] using hh)
  by_cases hlt:B<C
  · exact ordered k a b c hk hn hd hdo hL ha hb hc hinj hno u hu B C hB hlt hCL hBs hCs x y z
  · exact swap_suffices k d a b c hinj hno (fun hi hn' =>
      ordered k a c b hk hn hd hdo hL ha hc hb hi hn' u hu C B hC (by omega) hBL hCs hBs) x y z

#print axioms folded
#print axioms scaled_fold
#print axioms ordered
#print axioms keyed
end UnitShiftFive
