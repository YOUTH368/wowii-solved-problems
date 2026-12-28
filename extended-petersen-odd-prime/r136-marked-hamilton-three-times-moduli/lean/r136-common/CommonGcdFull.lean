/- SPDX-License-Identifier: MIT -/
import CommonGcdKeyed
import CommonGcdOne
namespace CommonGcdFull
open Finset ThreeRectangleTransport GridKeyedAssembly
/-- Actual common-gcd marked Hamilton decomposition, all odd orders of
the EPG model, all distinct folded directions with generating centre. -/
theorem keyed (k a b c d:ℕ) (ha:a∈Icc 1 (2*k)) (hb:b∈Icc 1 (2*k)) (hc:c∈Icc 1 (2*k))
    (hab:a≠b) (hac:a≠c) (hbc:b≠c) (hgb:(4*k+1).gcd b=d) (hgc:(4*k+1).gcd c=d)
    (hcop:a.Coprime d) (x y z:W k) : KeyedTriple k (a:W k) (b:W k) (c:W k) x y z := by
  by_cases hd:d=1
  · exact CommonGcdOne.keyed k a b c ha hb hc hab hac hbc (hgb.trans hd) (hgc.trans hd) x y z
  · obtain ⟨al,au⟩:=mem_Icc.mp ha
    obtain ⟨bl,bu⟩:=mem_Icc.mp hb
    obtain ⟨cl,cu⟩:=mem_Icc.mp hc
    obtain ⟨L,hL⟩ : d∣4*k+1 := hgb ▸ Nat.gcd_dvd_left _ _
    have hdo := (CommonGcdDispatch.odd_factor hL (by omega)).1
    exact CommonGcdKeyed.folded_nontrivial k a b c d (by omega) al au bl bu cl cu hab hac hbc hgb hgc hcop (by omega) x y z
#print axioms keyed
end CommonGcdFull
