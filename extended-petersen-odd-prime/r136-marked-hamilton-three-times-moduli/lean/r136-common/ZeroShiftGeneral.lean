/- SPDX-License-Identifier: MIT -/
import ZeroShiftKeyed
import ZeroShiftCRT
import NormalizedDir
namespace ZeroShiftGeneral
open ThreeRectangleTransport
theorem keyed (k d L a b c:ℕ) (hk:0<k) (hn:4*k+1=d*L)
    (hd:3≤d) (hdo:d%2=1) (hL:1<L) (ho:Odd L)
    (ha:d.Coprime a) (hshift:L∣a) (hb:b.Coprime L) (hc:c.Coprime L)
    (hne:((d*c:ℕ):V k)≠(d*b:ℕ)) (hneg:((d*c:ℕ):V k)≠-((d*b:ℕ):V k)) :
    ∀x y z:V k,KeyedTriple k a (d*b:ℕ) (d*c:ℕ) x y z := by
  have hcop:d.Coprime L:=ha.of_dvd_right hshift
  apply ZeroShiftNormalize.normalized_zero_suffices k d L a b c hn hL ho hcop hshift hb hc hne hneg
  intro t ht htl hto htc x y z
  obtain ⟨hi,hh⟩:=ZeroShiftNormalize.normalized_dir k d L a t hn.symm (by omega) ht htl ha
  exact ZeroShiftKeyed.normalized k a hk hn.symm hd hdo (by obtain ⟨r,hr⟩:=ho;omega) ht (by omega)
    (by obtain ⟨r,hr⟩:=hto;omega) htc.symm ha hshift hi hh x y z
#print axioms keyed
end ZeroShiftGeneral
