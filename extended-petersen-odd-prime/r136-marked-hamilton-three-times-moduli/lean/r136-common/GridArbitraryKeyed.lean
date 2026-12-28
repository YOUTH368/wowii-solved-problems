/- SPDX-License-Identifier: MIT -/
import GridKeyedAssembly
import GridKeyPreservation
namespace GridArbitraryKeyed
open GridKeyedAssembly GridKeyPreservation GridLabelRect GridLabelLegality GridThreeExchange VerticalActualLift ThreeRectangleTransport
variable {d L:ℕ} [NeZero L]

theorem keyed (k a b c:ℕ) (hk:0<k) (hn:d*L=4*k+1) (hd:3≤d) (hL:0<L)
    (ha:d.Coprime a)
    (hinj:Function.Injective (actDir k d a b c)) (hno:∀i j,actDir k d a b c i≠-actDir k d a b c j)
    (hb:(b:ZMod L)≠0) (hc:(c:ZMod L)≠0)
    (K:CutSystem L) (hm:Matching (b:ZMod L) (c:ZMod L) K) (hdis:DisjointCuts K)
    (hbudget:(allB K).card+(allC K).card<L)
    (hH:∀x y:GridLabelRect.V d L,Relation.EqvGen (Rel (a:ZMod L) (b:ZMod L) (c:ZMod L) (HF (b:ZMod L) (c:ZMod L) K)) x y)
    (hB:∀x y:GridLabelRect.V d L,Relation.EqvGen (Rel (a:ZMod L) (b:ZMod L) (c:ZMod L) (BF (b:ZMod L) (c:ZMod L) K)) x y)
    (hC:∀x y:GridLabelRect.V d L,Relation.EqvGen (Rel (a:ZMod L) (b:ZMod L) (c:ZMod L) (CF (b:ZMod L) (c:ZMod L) K)) x y)
    (x y w:GridKeyedAssembly.W k) :
    KeyedTriple k (a:GridKeyedAssembly.W k) ((d*b:ℕ):GridKeyedAssembly.W k) ((d*c:ℕ):GridKeyedAssembly.W k) x y w := by
  let e:=ZMod.ringEquivCongr hn
  obtain ⟨z,e0,e1,e2,he0,he1,he2,hm0,hm1,hm2,hx,hy,hw⟩:=
    key_labels a b c hd hL ha K hbudget (e.symm x) (e.symm y) (e.symm w)
  have h:=keyed_from_grid k hk hn a b c hd hL ha z hinj hno hb hc K hm hdis hH hB hC e0 e1 e2 he0 he1 he2 hm0 hm1 hm2
  have hxe:keyOrigin k hn a z e0=x:=by unfold keyOrigin GridOrbitTransport.origin;rw [hx];exact e.apply_symm_apply x
  have hye:keyOrigin k hn a z e1=y:=by unfold keyOrigin GridOrbitTransport.origin;rw [hy];exact e.apply_symm_apply y
  have hwe:keyOrigin k hn a z e2=w:=by unfold keyOrigin GridOrbitTransport.origin;rw [hw];exact e.apply_symm_apply w
  simpa [hxe,hye,hwe] using h

#print axioms keyed
end GridArbitraryKeyed
