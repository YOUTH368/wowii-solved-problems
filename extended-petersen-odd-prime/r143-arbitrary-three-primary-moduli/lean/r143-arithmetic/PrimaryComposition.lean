/- SPDX-License-Identifier: MIT -/
import PrimaryBlocks
import PrimarySelectedPools
set_option maxHeartbeats 1000000
namespace PrimaryComposition
open Finset PrimaryBlocks PrimaryInventory PrimarySelected PrimaryRemaining PrimarySelectedPools

theorem combine {t m:ℕ} {X R W V Z:Finset ℕ}
    (ht:0<t) (hX:X⊆ThreeMClassCount.host (n t))
    (hR:R⊆D' t X) (hW:W⊆U' t X) (hV:V⊆(U' t X)\W)
    (hZ:Z=((U' t X)\W)\V)
    (hCross:Partition (n t) (R∪W))
    (hC:Partition (n t) ((JC t m).biUnion (rem t X R)∪V))
    (hA:Partition (n t) (((JA t m).biUnion (rem t X R)∪B' t X)∪Z)):
    Partition (n t) X := by
  let A0:=A' t m X
  let C0:=C' t m X
  let U0:=U' t X
  let B0:=B' t X
  let D0:=D' t X
  have hAC:A0∪C0=D0:=D'_union ht X
  have hAD:Disjoint A0 C0:=(A_C_dis t m).mono inter_subset_right inter_subset_right
  have hDU:Disjoint D0 U0:=(D_U_dis t).mono inter_subset_right inter_subset_right
  have hDB:Disjoint D0 B0:=(B_D_dis t).symm.mono inter_subset_right inter_subset_right
  have hBU:Disjoint B0 U0:=(B_U_dis t).mono inter_subset_right inter_subset_right
  have heA:(JA t m).biUnion (rem t X R)=A0\R:=union_rem
  have heC:(JC t m).biUnion (rem t X R)=C0\R:=union_rem
  rw [heA] at hA
  rw [heC] at hC
  have ha:A0⊆D0:=fun x hx=>hAC ▸ mem_union_left C0 hx
  have hc:C0⊆D0:=fun x hx=>hAC ▸ mem_union_right A0 hx
  have hsep1:Disjoint (R∪W) ((C0\R)∪V) := by
    rw [disjoint_left]
    intro x hx hy
    have hwu:x∈W→x∈U0:=fun h=>hW h
    have hvu:x∈V→x∈U0:=fun h=>(mem_sdiff.mp (hV h)).1
    have hvw:x∈V→x∉W:=fun h=>(mem_sdiff.mp (hV h)).2
    have hdu:x∈D0→x∈U0→False:=fun hx hy=>disjoint_left.mp hDU hx hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact (mem_sdiff.mp hy).2 hx
    · exact hdu (hR hx) (hvu hy)
    · exact hdu (hc (mem_sdiff.mp hy).1) (hwu hx)
    · exact hvw hy hx
  have hsep2:Disjoint ((R∪W)∪((C0\R)∪V)) (((A0\R)∪B0)∪Z) := by
    rw [disjoint_left]
    intro x hx hy
    have hdu:x∈D0→x∈U0→False:=fun hx hy=>disjoint_left.mp hDU hx hy
    have hdb:x∈D0→x∈B0→False:=fun hx hy=>disjoint_left.mp hDB hx hy
    have hbu:x∈B0→x∈U0→False:=fun hx hy=>disjoint_left.mp hBU hx hy
    have had:x∈A0→x∈C0→False:=fun hx hy=>disjoint_left.mp hAD hx hy
    have hwu:x∈W→x∈U0:=fun h=>hW h
    have hvu:x∈V→x∈U0:=fun h=>(mem_sdiff.mp (hV h)).1
    have hzu: x∈Z→x∈U0 := by rw [hZ];intro h;exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
    have hzw: x∈Z→x∉W := by rw [hZ];intro h;exact (mem_sdiff.mp (mem_sdiff.mp h).1).2
    have hzv: x∈Z→x∉V := by rw [hZ];intro h;exact (mem_sdiff.mp h).2
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · rcases mem_union.mp hy with hy|hy
        · rcases mem_union.mp hy with hy|hy
          · exact (mem_sdiff.mp hy).2 hx
          · exact hdb (hR hx) hy
        · exact hdu (hR hx) (hzu hy)
      · rcases mem_union.mp hy with hy|hy
        · rcases mem_union.mp hy with hy|hy
          · exact hdu (ha (mem_sdiff.mp hy).1) (hwu hx)
          · exact hbu hy (hwu hx)
        · exact hzw hy hx
    · rcases mem_union.mp hx with hx|hx
      · rcases mem_union.mp hy with hy|hy
        · rcases mem_union.mp hy with hy|hy
          · exact had (mem_sdiff.mp hy).1 (mem_sdiff.mp hx).1
          · exact hdb (hc (mem_sdiff.mp hx).1) hy
        · exact hdu (hc (mem_sdiff.mp hx).1) (hzu hy)
      · rcases mem_union.mp hy with hy|hy
        · rcases mem_union.mp hy with hy|hy
          · exact hdu (ha (mem_sdiff.mp hy).1) (hvu hx)
          · exact hbu hy (hvu hx)
        · exact hzv hy hx
  have hpart:=union_partition (union_partition hCross hC hsep1) hA hsep2
  have hcover: ((R∪W)∪((C0\R)∪V))∪(((A0\R)∪B0)∪Z)=X:=by
    have hDcover:R∪(A0\R)∪(C0\R)=D0:=by
      have he:(A0\R)∪(C0\R)=D0\R:=by
        ext x
        simp only [mem_union,mem_sdiff]
        have hh:x∈D0↔x∈A0∨x∈C0:=by rw [←hAC,mem_union]
        tauto
      rw [union_assoc,he]
      exact union_sdiff_of_subset hR
    have hUcover:W∪V∪Z=U0:=by
      rw [hZ,union_assoc,union_sdiff_of_subset hV]
      exact union_sdiff_of_subset hW
    calc
      _=(R∪(A0\R)∪(C0\R))∪B0∪(W∪V∪Z):=by ac_rfl
      _=D0∪B0∪U0:=by rw [hDcover,hUcover]
      _=X:=full_union hX
  exact hcover ▸ hpart

#print axioms combine
end PrimaryComposition
