/- SPDX-License-Identifier: MIT -/
import FiveHorizontalActual
import TwoSingletonVertical
import GridArbitraryKeyed
namespace FivePathKeyed
open Finset Relation GridKeyedAssembly GridArbitraryKeyed GridLabelRect GridThreeExchange
open VerticalActualLift FiveCutSystem ThreeRectangleTransport
variable {d L:ℕ} [NeZero L]

/-- A five-row switch path with connected contracted row relation gives
the actual marked Hamilton triple. No graph decomposition premise. -/
theorem keyed (k a b c:ℕ) (hk:0<k) (hn:d*L=4*k+1)
    (hd:3≤d) (hdo:d%2=1) (hL:5≤L) (ha:d.Coprime a)
    (hb:b.Coprime L) (hc:c.Coprime L)
    (hinj:Function.Injective (actDir k d a b c)) (hno:∀i j,actDir k d a b c i≠-actDir k d a b c j)
    (T:Fin 5→ZMod L) (hT:Function.Injective T) (hs:Steps (b:ZMod L) (c:ZMod L) T)
    (hr:∀x y:ZMod L,EqvGen (FiveRowConnectivity.Adj (fun r=>r+(a:ZMod L)) T) x y)
    (x y z:W k) :
    KeyedTriple k (a:W k) ((d*b:ℕ):W k) ((d*c:ℕ):W k) x y z := by
  let : Fact (1<L):=⟨by omega⟩
  have hb0:IsUnit (b:ZMod L):=(ZMod.isUnit_iff_coprime b L).mpr hb
  have hc0:IsUnit (c:ZMod L):=(ZMod.isUnit_iff_coprime c L).mpr hc
  let K:=cuts (b:ZMod L) (c:ZMod L) T
  have hgrid:=FiveGridHorizontal.connected (fun r:ZMod L=>r+(a:ZMod L)) T hT hd hdo hr
  have hH:=FiveHorizontalActual.connected (a:ZMod L) (b:ZMod L) (c:ZMod L) T hs hd hdo hgrid
  have hbne:=hb0.ne_zero
  have hcne:=hc0.ne_zero
  obtain ⟨u,hu⟩:=hb0
  obtain ⟨v,hv⟩:=hc0
  have hB:∀x y:GridLabelRect.V d L,EqvGen (Rel (a:ZMod L) (b:ZMod L) (c:ZMod L) (BF (b:ZMod L) (c:ZMod L) K)) x y:=by
    apply TwoSingletonVertical.connected _ _ _ K false u (by simpa [step] using hu)
      (start (b:ZMod L) (c:ZMod L) T false false) (start (b:ZMod L) (c:ZMod L) T true false)
      (starts_ne _ _ T hT hs false) _ hd hdo
    intro p;cases p <;> rfl
  have hC:∀x y:GridLabelRect.V d L,EqvGen (Rel (a:ZMod L) (b:ZMod L) (c:ZMod L) (CF (b:ZMod L) (c:ZMod L) K)) x y:=by
    apply TwoSingletonVertical.connected _ _ _ K true v (by simpa [step] using hv)
      (start (b:ZMod L) (c:ZMod L) T false true) (start (b:ZMod L) (c:ZMod L) T true true)
      (starts_ne _ _ T hT hs true) _ hd hdo
    intro p;cases p <;> rfl
  exact GridArbitraryKeyed.keyed k a b c hk hn hd (by omega) ha hinj hno hbne hcne K
    (matching _ _ T hT hs) (disjointCuts _ _ T hT hs) (budget _ _ T hL) hH hB hC x y z

#print axioms keyed
end FivePathKeyed
