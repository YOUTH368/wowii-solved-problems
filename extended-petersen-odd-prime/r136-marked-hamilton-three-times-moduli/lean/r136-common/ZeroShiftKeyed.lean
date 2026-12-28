/- SPDX-License-Identifier: MIT -/
import GridKeyedAssembly
import ZeroShiftBudget
import ZeroShiftHorizontalLift
import ZeroShiftVerticals
namespace ZeroShiftKeyed
open GridKeyedAssembly GridKeyPreservation GridLabelRect
open GridThreeExchange VerticalActualLift ThreeRectangleTransport
variable {d L t:ℕ}

set_option maxHeartbeats 1000000 in
/-- The full normalized zero-wrap subcase, not merely connected factors:
all three prescribed edges appear in distinct Hamilton cycles. -/
theorem normalized (k a:ℕ) (hk:0<k) (hn:d*L=4*k+1)
    (hd:3≤d) (hdo:d%2=1) (hodd:L%2=1) (ht:3≤t) (hL:t+1<L) (ho:t%2=1)
    (htcop:L.Coprime t) (hac:d.Coprime a) (hshift:L∣a)
    (hinj:Function.Injective (actDir k d a 1 t))
    (hno:∀i j,actDir k d a 1 t i≠-actDir k d a 1 t j)
    (x y w:GridKeyedAssembly.W k) :
    KeyedTriple k (a:GridKeyedAssembly.W k) (d:GridKeyedAssembly.W k) ((d*t:ℕ):GridKeyedAssembly.W k) x y w := by
  let : NeZero L := ⟨by omega⟩
  let l:ℕ:=(L-3)/2
  have hl:L=2*l+3:=by dsimp [l];omega
  let : NeZero l := ⟨by omega⟩
  let K:=ZeroShiftCutSystem.cuts L t
  let e:=ZMod.ringEquivCongr hn
  have h0:(a:ZMod L)=0:=(ZMod.natCast_eq_zero_iff a L).mpr hshift
  have hb:(1:ZMod L)≠0:=by
    intro he
    have h:=congrArg ZMod.val he
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1<L by omega),ZMod.val_zero] at h
    omega
  have hc:(t:ZMod L)≠0:=by
    intro he
    have h:=congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (show t<L by omega),ZMod.val_zero] at h
    omega
  have hm:=ZeroShiftCutSystem.matching L t ht hL ho
  have hdis:=ZeroShiftCutSystem.disjointCuts L t ht hL
  have hbudget:=ZeroShiftBudget.budget (L:=L) (t:=t) ht hL
  obtain ⟨z,e0,e1,e2,he0,he1,he2,hm0,hm1,hm2,hx,hy,hw⟩:=
    key_labels a 1 t hd (by omega) hac K hbudget (e.symm x) (e.symm y) (e.symm w)
  have hH : ∀u v:GridLabelRect.V d L,Relation.EqvGen (Rel (a:ZMod L) (1:ZMod L) (t:ZMod L) (HF 1 t K)) u v := by
    rw [h0]
    exact ZeroShiftHorizontalLift.zero_horizontal_connected ht hL ho hodd hd hdo
  have hB : ∀u v:GridLabelRect.V d L,Relation.EqvGen (Rel (a:ZMod L) (1:ZMod L) (t:ZMod L) (BF 1 t K)) u v := by
    rw [h0]
    exact ZeroShiftVerticals.B_connected hl ht hL ho hd hdo
  obtain ⟨u,hu⟩:=(ZMod.isUnit_iff_coprime t L).mpr htcop.symm
  have hC : ∀u' v:GridLabelRect.V d L,Relation.EqvGen (Rel (a:ZMod L) (1:ZMod L) (t:ZMod L) (CF 1 t K)) u' v := by
    rw [h0]
    exact ZeroShiftVerticals.C_connected u hu (by omega) hd hdo
  have hm' : GridLabelLegality.Matching ((1:ℕ):ZMod L) (t:ZMod L) K:=by simpa using hm
  have h:=keyed_from_grid k hk hn a 1 t hd (by omega) hac z hinj hno
    (by simpa using hb) hc K hm' hdis (by simpa using hH) (by simpa using hB) (by simpa using hC) e0 e1 e2 he0 he1 he2 hm0 hm1 hm2
  have hxe:keyOrigin k hn a z e0=x:=by unfold keyOrigin GridOrbitTransport.origin;rw [hx];exact e.apply_symm_apply x
  have hye:keyOrigin k hn a z e1=y:=by unfold keyOrigin GridOrbitTransport.origin;rw [hy];exact e.apply_symm_apply y
  have hwe:keyOrigin k hn a z e2=w:=by unfold keyOrigin GridOrbitTransport.origin;rw [hw];exact e.apply_symm_apply w
  simpa [hxe,hye,hwe] using h

#print axioms normalized
end ZeroShiftKeyed
