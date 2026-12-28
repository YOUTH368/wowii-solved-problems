/- SPDX-License-Identifier: MIT -/
import GridDirectionSign
import PureGadgetHorizontalLift
import PureGadgetVerticalCertificate
import LooseActualAllocation
import LooseShiftOrbit
namespace NonzeroPureKeyed
open Finset Relation GridKeyedAssembly GridArbitraryKeyed GridDirectionSign
open GridLabelRect GridThreeExchange GridLabelLegality PureGadgetCuts VerticalActualLift
open LooseCyclicCoordinates LooseShiftOrbit
open ThreeRectangleTransport

set_option maxHeartbeats 1000000 in
/-- All nonzero-shift common-gcd triples with at least five shift orbits.
The loose-tree allocation is actual and all three factors are constructed. -/
theorem keyed (k d L a b c g:ℕ) (hk:0<k) (hn:d*L=4*k+1)
    (hd:3≤d) (hdo:d%2=1) (hL:0<L) (ha:d.Coprime a)
    (hg:g=a.gcd L) (hgo:g%2=1) (hg5:5≤g) (hlarge:3*g≤L)
    (hb:b.Coprime L) (hc:c.Coprime L)
    (hinj:Function.Injective (actDir k d a b c)) (hno:∀i j,actDir k d a b c i≠-actDir k d a b c j)
    (x y z:W k) :
    KeyedTriple k (a:W k) ((d*b:ℕ):W k) ((d*c:ℕ):W k) x y z := by
  let : NeZero L := ⟨by omega⟩
  let : NeZero g := ⟨by omega⟩
  have hgL:g∣L:=hg.symm ▸ Nat.gcd_dvd_right a L
  have hga:g∣a:=hg.symm ▸ Nat.gcd_dvd_left a L
  have hb0:IsUnit (b:ZMod L):=(ZMod.isUnit_iff_coprime b L).mpr hb
  have hc0:IsUnit (c:ZMod L):=(ZMod.isUnit_iff_coprime c L).mpr hc
  have hbg:IsUnit (rho hgL (b:ZMod L)):=by
    rw [rho_nat]
    exact (ZMod.isUnit_iff_coprime b g).mpr (Nat.Coprime.of_dvd_right hgL hb)
  have hcg:IsUnit (rho hgL (c:ZMod L)):=by
    rw [rho_nat]
    exact (ZMod.isUnit_iff_coprime c g).mpr (Nat.Coprime.of_dvd_right hgL hc)
  let : Fact (1<g):=⟨by omega⟩
  have hcn:rho hgL (c:ZMod L)≠0:=hcg.ne_zero
  have hbc:(b:ZMod L)≠c:=by
    intro h
    have hh:=lifted_equal hn b c h
    have he:actDir k d a b c 1=actDir k d a b c 2:=by
      simpa [actDir] using hh
    exact (by decide : (1:Fin 3)≠2) (hinj he)
  have hbn:(b:ZMod L)≠-(c:ZMod L):=by
    intro h
    have hh:=lifted_neg hn b c h
    exact hno 1 2 (by simpa [actDir] using hh)
  obtain ⟨cc,q0,P,T,hcc,hGood,hGrowth,hall,hpure,hcolors,hsize⟩:=
    LooseActualAllocation.actual_allocation hgL hgo hg5 hlarge (b:ZMod L) (c:ZMod L) hbg hcn hbc hbn
  let c':ℕ:=cc.val
  have hcast:(c':ZMod L)=cc:=ZMod.natCast_zmod_val cc
  have hc' : IsUnit (c':ZMod L) := by
    rw [hcast]
    rcases hcc with rfl|rfl
    · exact hc0
    · exact hc0.neg
  have hcc' :(c':ZMod L)=c∨(c':ZMod L)=-(c:ZMod L):=by rw [hcast];exact hcc
  have hbc':(b:ZMod L)≠(c':ZMod L):=by rw [hcast];rcases hcc with rfl|rfl <;> assumption
  have hP:Pure (b:ZMod L) (c':ZMod L) T:=by
    intro p f hf
    have hh:=hpure (p,f) hf
    simpa [step,hcast] using hh
  have hBne:∃f,(false,f)∈T:=by
    have hm:false∈T.map Prod.fst:=by
      rw [hcolors]
      apply List.mem_append_left
      simp [List.mem_replicate]
      omega
    obtain ⟨⟨p,f⟩,hf,he⟩:=List.mem_map.mp hm
    change p=false at he
    exact ⟨f,he ▸ hf⟩
  have hCne:∃f,(true,f)∈T:=by
    have hm:true∈T.map Prod.fst:=by rw [hcolors];simp
    obtain ⟨⟨p,f⟩,hf,he⟩:=List.mem_map.mp hm
    change p=true at he
    exact ⟨f,he ▸ hf⟩
  have hrow:=LooseTreeConnectivity.connected_full (sigma (L:=L) a) (rho hgL) q0
    (shift_residue hgL hga) (orbit_full hgL hg) hGrowth (fun _=>hall _)
  have hgrid := LooseGridHorizontal.connected (sigma (L:=L) a) (rho hgL) P (gadgets T) hGood hd hdo hrow
  have hH:=PureGadgetHorizontalLift.loose_horizontal_actual (a:ZMod L) (b:ZMod L) (c':ZMod L) T hP hd hdo hgrid
  obtain ⟨lB,hNlB,DB,fB,hstepB,hKB⟩:=PureGadgetVerticalCertificate.certified T hP hGood false (by simpa [step] using hb0) hBne
  obtain ⟨lC,hNlC,DC,fC,hstepC,hKC⟩:=PureGadgetVerticalCertificate.certified T hP hGood true (by simpa [step] using hc') hCne
  let : NeZero lB := hNlB
  let : NeZero lC := hNlC
  have hB:∀v w:GridLabelRect.V d L, EqvGen (Rel (a:ZMod L) (b:ZMod L) (c':ZMod L) (BF (b:ZMod L) (c':ZMod L) (cuts T))) v w:=
    vertical_actual_connected _ _ _ _ false DB fB hstepB hKB hd hdo
  have hC:∀v w:GridLabelRect.V d L, EqvGen (Rel (a:ZMod L) (b:ZMod L) (c':ZMod L) (CF (b:ZMod L) (c':ZMod L) (cuts T))) v w:=
    vertical_actual_connected _ _ _ _ true DC fC hstepC hKC hd hdo
  let : Fact (1<L):=⟨by omega⟩
  have hh:=PureGadgetCuts.matching (b:ZMod L) (c':ZMod L) hbc' T hP hGood
  have hdis:=PureGadgetCuts.disjointCuts T hGood
  have hbudget:=PureGadgetCuts.budget T (by omega)
  exact c_sign_suffices k d L a b c c' hn hinj hno hcc' (fun hi hn' x y z=>
    GridArbitraryKeyed.keyed k a b c' hk hn hd hL ha hi hn' hb0.ne_zero hc'.ne_zero (cuts T) hh hdis hbudget hH hB hC x y z) x y z

#print axioms keyed
end NonzeroPureKeyed
