/- SPDX-License-Identifier: MIT -/
import FivePathKeyed
import GridReorient
import ThreePathArithmetic

namespace ThreeShiftFive
open GridKeyedAssembly GridDirectionSign GridReorient
open FiveRowConnectivity FiveCutSystem ThreeRectangleTransport
variable {d L : ℕ} [NeZero L]

/-- The actual arbitrary-key marked Hamilton decomposition for the gcd-three
centre and two common-gcd directions. The signs are chosen inside the proof. -/
theorem keyed (k a b c : ℕ) (hk : 0<k) (hn : d*L=4*k+1)
    (hd : 3≤d) (hdo : d%2=1) (hL : 5≤L) (hodd : Odd L)
    (ha : d.Coprime a) (hg : L.gcd a=3) (hb : b.Coprime L) (hc : c.Coprime L)
    (hinj : Function.Injective (actDir k d a b c))
    (hno : ∀ i j, actDir k d a b c i≠-actDir k d a b c j)
    (x y z : W k) : KeyedTriple k a (d*b:ℕ) (d*c:ℕ) x y z := by
  have hbU : IsUnit (b:ZMod L) := (ZMod.isUnit_iff_coprime b L).mpr hb
  have hcU : IsUnit (c:ZMod L) := (ZMod.isUnit_iff_coprime c L).mpr hc
  have hne : (c:ZMod L)≠(b:ZMod L) := by
    intro he
    have h := lifted_equal hn c b he
    exact (by decide : (2:Fin 3)≠1) (hinj (by simpa [actDir] using h))
  have hnen : (c:ZMod L)≠ -(b:ZMod L) := by
    intro he
    have h := lifted_neg hn c b he
    exact hno 2 1 (by simpa [actDir] using h)
  obtain ⟨D,E,hD,hE,T,hT,h01,h12,h23,h34,hcover,hseg⟩ :=
    ThreePathArithmetic.three_path L a (by omega) hodd hg (b:ZMod L) (c:ZMod L) hbU hcU hne hnen
  let b' := D.val
  let c' := E.val
  have hbc : (b':ZMod L)=D := ZMod.natCast_zmod_val _
  have hcc : (c':ZMod L)=E := ZMod.natCast_zmod_val _
  have hb' : (b':ZMod L)=b ∨ (b':ZMod L)= -(b:ZMod L) := by rw [hbc]; exact hD
  have hc' : (c':ZMod L)=c ∨ (c':ZMod L)= -(c:ZMod L) := by rw [hcc]; exact hE
  have hb'cop : b'.Coprime L := by
    apply (ZMod.isUnit_iff_coprime b' L).mp
    rcases hb' with he|he <;> rw [he]
    · exact hbU
    · exact hbU.neg
  have hc'cop : c'.Coprime L := by
    apply (ZMod.isUnit_iff_coprime c' L).mp
    rcases hc' with he|he <;> rw [he]
    · exact hcU
    · exact hcU.neg
  have hsteps : Steps (b':ZMod L) (c':ZMod L) T := by
    intro p b
    cases p <;> cases b
    · right
      change T 0=T 1+(b':ZMod L)
      rw [hbc,h01];ring
    · left
      change T 3=T 2+(c':ZMod L)
      rwa [hcc]
    · right
      change T 3=T 4+(b':ZMod L)
      rw [hbc,h34];ring
    · left
      change T 2=T 1+(c':ZMod L)
      rwa [hcc]
  have hrow := FiveRowConnectivity.connected (fun r:ZMod L=>r+(a:ZMod L)) T hcover
    (cut_connected_three _ _ hseg)
  exact signs_suffice k d L a b c b' c' hn hinj hno hb' hc' (fun hi hn' x y z =>
    FivePathKeyed.keyed k a b' c' hk hn hd hdo hL ha hb'cop hc'cop hi hn' T hT hsteps hrow x y z) x y z

#print axioms keyed
end ThreeShiftFive
