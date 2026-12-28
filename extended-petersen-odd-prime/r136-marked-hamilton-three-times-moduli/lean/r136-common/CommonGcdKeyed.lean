/- SPDX-License-Identifier: MIT -/
import UnitShiftFive
import ThreeShiftFive
import ZeroShiftGeneral
import NonzeroPureKeyed
import FoldedGridDirections
import CommonGcdDispatch
namespace CommonGcdKeyed
open ThreeRectangleTransport GridKeyedAssembly
theorem normalized (k d L a b c:ℕ) (hk:0<k) (hn:d*L=4*k+1)
    (hd:3≤d) (hdo:d%2=1) (hL:5≤L) (ho:L%2=1) (ha:d.Coprime a)
    (hb:b.Coprime L) (hc:c.Coprime L)
    (hinj:Function.Injective (actDir k d a b c))
    (hno:∀i j,actDir k d a b c i≠-actDir k d a b c j)
    (x y z:W k) : KeyedTriple k a (d*b:ℕ) (d*c:ℕ) x y z := by
  let : NeZero L := ⟨by omega⟩
  have hodd:Odd L:=by exact ⟨L/2,by omega⟩
  rcases CommonGcdDispatch.gcd_cases ho (a:=a) with h|h|h|⟨hg,hlarge,hgo⟩
  · have hshift:L∣a:=h ▸ Nat.gcd_dvd_left a L
    have hne:((d*c:ℕ):W k)≠(d*b:ℕ):=by
      intro he
      exact (by decide : (2:Fin 3)≠1) (hinj (by simpa [actDir] using he))
    have hneg:((d*c:ℕ):W k)≠-((d*b:ℕ):W k):=by
      intro he
      exact hno 2 1 (by simpa [actDir] using he)
    exact ZeroShiftGeneral.keyed k d L a b c hk hn.symm hd hdo (by omega) hodd ha hshift hb hc hne hneg x y z
  · exact UnitShiftFive.keyed k a b c hk hn hd hdo hL ho ha h hb hc hinj hno x y z
  · exact ThreeShiftFive.keyed k a b c hk hn hd hdo hL hodd ha (by rwa [Nat.gcd_comm]) hb hc hinj hno x y z
  · exact NonzeroPureKeyed.keyed k d L a b c (a.gcd L) hk hn hd hdo (by omega) ha rfl hgo hg hlarge hb hc hinj hno x y z

theorem folded_nontrivial (k a b c d:ℕ) (hk:0<k) (ha:1≤a) (ha':a≤2*k) (hb:1≤b) (hb':b≤2*k)
    (hc:1≤c) (hc':c≤2*k) (hab:a≠b) (hac:a≠c) (hbc:b≠c)
    (hgb:(4*k+1).gcd b=d) (hgc:(4*k+1).gcd c=d) (hcop:a.Coprime d) (hd:3≤d)
    (x y z:W k) : KeyedTriple k a b c x y z := by
  obtain ⟨L,B,C,hn,hB,hC,hdpos,hdo,hL,ho,hacop,hBcop,hCcop,_,_,_,_,_⟩ :=
    CommonGcdDispatch.normalize (n:=4*k+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hbc hgb hgc hcop
  have hsep := FoldedGridDirections.folded k d a B C ha ha' (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [hB,hC]
  exact normalized k d L a B C hk hn.symm hd hdo hL ho hacop hBcop hCcop hsep.1 hsep.2 x y z
#print axioms normalized
#print axioms folded_nontrivial
end CommonGcdKeyed
