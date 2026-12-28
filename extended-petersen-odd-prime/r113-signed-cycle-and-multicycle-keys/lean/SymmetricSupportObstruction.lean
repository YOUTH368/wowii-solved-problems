/- SPDX-License-Identifier: MIT -/
import SymmetricSupportQuotient

namespace SymmetricSupportObstruction
open Finset SymmetricSupportQuotient

/-- If all folded multiples of three are assigned to the centered side at
n=12h+9, a rainbow matching of the complementary directions on its support
is impossible for h>0. The hypotheses describe actual directed representatives
or their negatives; no primality requirement is needed. -/
theorem all_multiples_centered_impossible (h : ℕ) (hp : 0<h)
    (red blue : Fin (3*h+2)×Bool→ZMod (12*h+9))
    (dR dB : Fin (3*h+2)→ZMod (12*h+9))
    (hr : Function.Injective red) (hb : Function.Injective blue)
    (he : Set.range red=Set.range blue)
    (hc : ∀ i,red (i,true)= -red (i,false))
    (hR : ∀ i,dR i=red (i,true)-red (i,false) ∨ dR i=red (i,false)-red (i,true))
    (hB : ∀ i,dB i=blue (i,true)-blue (i,false) ∨ dB i=blue (i,false)-blue (i,true))
    (hAll : ∀ j : Fin (2*h+1),∃ i,dR i=((3*(j.val+1):ℕ):ZMod (12*h+9)))
    (hNonzero : ∀ i, ZMod.castHom (show 3∣12*h+9 from ⟨4*h+3,by omega⟩) (ZMod 3) (dB i)≠0) :
    False := by
  classical
  let n := 12*h+9
  have hn : 3∣n := ⟨4*h+3,by dsimp [n]; omega⟩
  let φ := ZMod.castHom hn (ZMod 3)
  let A := (univ : Finset (Fin (3*h+2))).filter (fun i=>φ (dR i)=0)
  let B := (univ : Finset (Fin (3*h+2))).filter (fun i=>φ (dB i)=0)
  have hquota : 2*A.card≤3*h+2+B.card := by
    simpa only [Fintype.card_fin] using (mod3_quota hn red blue dR dB hr hb he hc hR hB)
  have hB0 : B=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hNonzero i (mem_filter.mp hi).2
  choose e hE using hAll
  have hEinj : Function.Injective e := by
    intro i j hij
    have hh : ((3*(i.val+1):ℕ):ZMod n)=((3*(j.val+1):ℕ):ZMod n) := by
      rw [←hE i,←hE j,hij]
    have hi : 3*(i.val+1)<n := by dsimp [n]; have :=i.isLt; omega
    have hj : 3*(j.val+1)<n := by dsimp [n]; have :=j.isLt; omega
    have hv := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at hv
    exact Fin.ext (by omega)
  have hSub : ((univ : Finset (Fin (2*h+1))).image e)⊆A := by
    intro i hi
    obtain ⟨j,_,rfl⟩:=mem_image.mp hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [hE j]
    rw [map_natCast]
    push_cast
    norm_num
    exact Or.inl (by decide)
  have hlarge := card_le_card hSub
  rw [card_image_of_injective _ hEinj,card_univ,Fintype.card_fin] at hlarge
  rw [hB0,card_empty] at hquota
  omega

#print axioms all_multiples_centered_impossible
end SymmetricSupportObstruction
