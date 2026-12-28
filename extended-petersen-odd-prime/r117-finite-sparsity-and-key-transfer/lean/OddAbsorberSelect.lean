/- SPDX-License-Identifier: MIT -/
import AdjPairGrouping

namespace OddAbsorberSelect
open Finset AdjPairGrouping

theorem select_three {k : ℕ} (hk : Odd k) (hk3 : 3≤k)
    (color : Fin k→Bool→Bool) (hbal : ∑ i,score color i=k) (top : Fin k) :
    ∃ x y : Fin k, x≠y ∧ x≠top ∧ y≠top ∧
      score color top+score color x+score color y=3 := by
  classical
  have hc := bucket_counts color hbal
  let A := bucket color 0
  let B := bucket color 2
  let M := bucket color 1
  have hAB : A.card=B.card := hc.1
  have hSum : A.card+M.card+B.card=k := hc.2
  have hM : 0<M.card := by obtain ⟨s,hs⟩:=hk;omega
  have hMne : M.Nonempty := card_pos.mp hM
  by_cases ht0 : score color top=0
  · have htA : top∈A:=mem_bucket.mpr ht0
    have hA : 0<A.card:=card_pos.mpr ⟨top,htA⟩
    obtain ⟨x,hx⟩:=card_pos.mp (show 0<B.card by omega)
    obtain ⟨y,hy⟩:=hMne
    have hx2:=mem_bucket.mp hx
    have hy1:=mem_bucket.mp hy
    exact ⟨x,y,by intro h;rw [h] at hx2;omega,by intro h;rw [h] at hx2;omega,
      by intro h;rw [h] at hy1;omega,by omega⟩
  · by_cases ht2 : score color top=2
    · have htB : top∈B:=mem_bucket.mpr ht2
      have hB : 0<B.card:=card_pos.mpr ⟨top,htB⟩
      obtain ⟨x,hx⟩:=card_pos.mp (show 0<A.card by omega)
      obtain ⟨y,hy⟩:=hMne
      have hx0:=mem_bucket.mp hx
      have hy1:=mem_bucket.mp hy
      exact ⟨x,y,by intro h;rw [h] at hx0;omega,by intro h;rw [h] at hx0;omega,
        by intro h;rw [h] at hy1;omega,by omega⟩
    · have ht1 : score color top=1:=by have :=score_le color top;omega
      have htM : top∈M:=mem_bucket.mpr ht1
      by_cases hlarge : 3≤M.card
      · have he : (M.erase top).card=M.card-1:=card_erase_of_mem htM
        obtain ⟨x,hx⟩:=card_pos.mp (show 0<(M.erase top).card by omega)
        have he' : ((M.erase top).erase x).card=(M.erase top).card-1:=card_erase_of_mem hx
        obtain ⟨y,hy⟩:=card_pos.mp (show 0<((M.erase top).erase x).card by omega)
        have hx' := mem_erase.mp hx
        have hy' := mem_erase.mp hy
        have hy'' := mem_erase.mp hy'.2
        exact ⟨x,y,Ne.symm hy'.1,hx'.1,hy''.1,by
          have hx1:=mem_bucket.mp hx'.2
          have hy1:=mem_bucket.mp hy''.2
          omega⟩
      · have hM1 : M.card=1 := by obtain ⟨s,hs⟩:=hk;omega
        have hA : 0<A.card:=by omega
        obtain ⟨x,hx⟩:=card_pos.mp hA
        obtain ⟨y,hy⟩:=card_pos.mp (show 0<B.card by omega)
        have hx0:=mem_bucket.mp hx
        have hy2:=mem_bucket.mp hy
        exact ⟨x,y,by intro h;rw [h] at hx0;omega,by intro h;rw [h] at hx0;omega,
          by intro h;rw [h] at hy2;omega,by omega⟩

theorem select_top {k : ℕ} (hk : Odd k) (hk3 : 3≤k)
    (color : Fin k→Bool→Bool) (hbal : ∑ i,score color i=k) :
    let top : Fin k := ⟨k-1,by omega⟩
    ∃ x y : Fin k, x<y ∧ y<top ∧ score color top+score color x+score color y=3 := by
  let top : Fin k := ⟨k-1,by omega⟩
  obtain ⟨x,y,hxy,hx,hy,h⟩:=select_three hk hk3 color hbal top
  have hxlt : x<top := by
    have hV : x.val≠top.val:=fun he=>hx (Fin.ext he)
    change x.val<top.val
    dsimp [top] at *
    omega
  have hylt : y<top := by
    have hV : y.val≠top.val:=fun he=>hy (Fin.ext he)
    change y.val<top.val
    dsimp [top] at *
    omega
  rcases lt_or_gt_of_ne hxy with hh|hh
  · exact ⟨x,y,hh,hylt,h⟩
  · exact ⟨y,x,hh,hxlt,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h⟩

#print axioms select_three
#print axioms select_top
end OddAbsorberSelect
