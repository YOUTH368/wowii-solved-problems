/- SPDX-License-Identifier: MIT -/
import LowBlockInventory

namespace LowBlockCertificate
open Finset IntegerSlotTransfer MultiQuartetMulticycle LowBlockPacking LowBlockInventory SmallQuartet

def extend {m : ℕ} (B : Fin m → Fin 4 → ℤ) (z : ℤ) (i : Fin 4) : ℤ :=
  if hz : 0 ≤ z ∧ z < (m:ℤ) then B ⟨z.toNat,by omega⟩ i else 0

theorem extend_eq {m : ℕ} (B : Fin m → Fin 4 → ℤ) (z : ℤ) (i : Fin 4) (hz : 0 ≤ z) (hzm : z < (m:ℤ)) :
    extend B z i=B ⟨z.toNat,by omega⟩ i := by
  unfold extend
  rw [dif_pos ⟨hz,hzm⟩]

theorem low_certificate (h m : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (hp : 24*(m:ℤ)-16 ≤ 4*(h:ℤ)-1) (S : Finset (Fin (2*(2*m)))) (hS : S.card=2*m) :
    ∃ (B L : ℤ → Fin 4 → ℤ) (t : ℤ → ℤ),
      SlotCertificate (2*h) (next h m) (vSlotShift h m B t) (dLenBlocks h m L) ∧
      (∀ a : ℤ, 2 ≤ a → a ≤ 4*(m:ℤ)+1 →
        ((∃ j, 0 ≤ j ∧ j < 2*(h:ℤ) ∧ dLenBlocks h m L false j=a) ↔ ∃ u∈S, (u.val:ℤ)+2=a)) ∧
      LenBounds m L := by
  obtain ⟨B,D,hB,hV,hI,hO,hAbs,hColor⟩:=local_templates m S hS
  let B' := extend B
  let L' := extend (fun z i=>(D z i).val+2)
  have hV' : ∀ i, 0 ≤ i → i < (m:ℤ) → ∀ a, 0 ≤ B' i a ∧ B' i a ≤ 8*(m:ℤ)-1 := by
    intro i hi him a
    rw [show B' i a=extend B i a by rfl,extend_eq B i a hi him]
    exact hV _ a
  have hB' : ∀ z, 0 ≤ z → z < (m:ℤ) → Function.Injective (B' z) := by
    intro z hz hzm i j he
    dsimp [B'] at he
    rw [extend_eq B z i hz hzm,extend_eq B z j hz hzm] at he
    exact hB _ he
  have hL' : LenBounds m L' := by
    intro z hz hzm i
    dsimp [L']
    rw [extend_eq _ z i hz hzm]
    have := (D ⟨z.toNat,by omega⟩ i).isLt
    omega
  have hI' : LenInj m L' := by
    intro i j hi him hj hjm a b he
    dsimp [L'] at he
    rw [extend_eq _ i a hi him,extend_eq _ j b hj hjm] at he
    let iz : Fin m:=⟨i.toNat,by omega⟩
    let jz : Fin m:=⟨j.toNat,by omega⟩
    have hEq : D iz a=D jz b := Fin.ext (by dsimp [iz,jz]; omega)
    have hP : (iz,a)=(jz,b) := hI hEq
    have hZ := congrArg (fun p : Fin m×Fin 4=>p.1.val) hP
    have hAB := congrArg Prod.snd hP
    exact ⟨by dsimp [iz,jz] at hZ; omega,hAB⟩
  have hO' : LenOnto m L' := by
    intro a ha ha'
    let x : Fin (2*(2*m)):=⟨(a-2).toNat,by omega⟩
    obtain ⟨⟨i,j⟩,he⟩:=hO x
    have hi : 0 ≤ (i.val:ℤ) := by positivity
    have him : (i.val:ℤ) < m := by exact_mod_cast i.isLt
    refine ⟨i.val,j,hi,him,?_⟩
    dsimp [L']
    rw [extend_eq _ _ _ hi him]
    have hz : (⟨((i.val:ℤ)).toNat,by omega⟩ : Fin m)=i := by apply Fin.ext; simp
    rw [hz]
    change (D i j).val+(2:ℤ)=a
    rw [show D i j=x from he]
    dsimp [x]
    omega
  have hAbs' : ∀ z, 0 ≤ z → z < (m:ℤ) → ∀ i, |B' z (i+1)-B' z i|=L' z i := by
    intro z hz hzm i
    dsimp [B',L']
    rw [extend_eq _ z (i+1) hz hzm,extend_eq _ z i hz hzm,extend_eq _ z i hz hzm]
    exact hAbs _ i
  obtain ⟨t,hCert⟩:=certificate h m hm hh hp B' L' hV' hB' hL' hI' hO' hAbs'
  refine ⟨B',L',t,hCert,?_,hL'⟩
  intro a ha ha'
  have hm' : 1≤(m:ℤ) := by exact_mod_cast hm
  have hh' : 3*(m:ℤ)+1≤(h:ℤ) := by exact_mod_cast hh
  rw [dLenBlocks_low_iff h m a L' false hm' hh' ha ha']
  constructor
  · rintro ⟨z,i,hz,hzm,he⟩
    dsimp [L'] at he
    rw [extend_eq _ z _ hz hzm] at he
    exact ⟨D ⟨z.toNat,by omega⟩ (qPos false i),(hColor _ false i).mpr rfl,he⟩
  · rintro ⟨u,hu,he⟩
    obtain ⟨⟨z,i⟩,hD⟩:=hO u
    obtain ⟨b,j,rfl⟩:=qPos_onto i
    change D z (qPos b j)=u at hD
    have hb : b=false := (hColor z b j).mp (hD.symm ▸ hu)
    subst b
    have hz : 0≤(z.val:ℤ) := by positivity
    have hzm : (z.val:ℤ) < m := by exact_mod_cast z.isLt
    refine ⟨z.val,j,hz,hzm,?_⟩
    dsimp [L']
    rw [extend_eq _ _ _ hz hzm]
    have hz' : (⟨((z.val:ℤ)).toNat,by omega⟩ : Fin m)=z := by apply Fin.ext; simp
    rw [hz']
    change (D z (qPos false j)).val+(2:ℤ)=a
    rw [show D z (qPos false j)=u from hD,he]

#print axioms extend_eq
#print axioms low_certificate
end LowBlockCertificate
