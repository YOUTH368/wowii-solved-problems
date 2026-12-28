/- SPDX-License-Identifier: MIT -/
import PacketPath
import PacketSnake
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
namespace PacketCuts
open Finset PacketPath PacketSnake

def orig (d i:ℕ) : ℕ := i+(i%2)*d
def unitStarts (d:ℕ) : Finset ℕ := ((range (d-1)).image (orig d)) ∪
  ((range (d-1)).image (fun i=>orig d i+d))
def vertStarts (d:ℕ) : Finset ℕ := range (d-1) ∪ ((range (d-1)).image (fun i=>d+1+i))

theorem orig_cases (d i:ℕ) : orig d i=if i%2=0 then i else i+d := by
  unfold orig
  split
  · simp_all
  · have h:i%2=1:=by omega
    simp [h]

theorem unit_mem (d x:ℕ) (hd:3 ≤ d) :
    x∈unitStarts d ↔ unitCut d x := by
  simp only [unitStarts,mem_union,mem_image,mem_range,orig_cases,unitCut]
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩) <;> split <;> omega
  · rintro (h|h|h)
    · exact Or.inl ⟨x,h.1,by rw [if_pos h.2]⟩
    · by_cases he:(x-d)%2=0
      · exact Or.inr ⟨x-d,by omega,by rw [if_pos he];omega⟩
      · exact Or.inl ⟨x-d,by omega,by rw [if_neg he];omega⟩
    · exact Or.inr ⟨x-2*d,by omega,by rw [if_neg (by omega)];omega⟩

theorem vert_mem (d x:ℕ) : x∈vertStarts d ↔ vertCut d x := by
  simp only [vertStarts,mem_union,mem_image,mem_range,vertCut]
  constructor
  · rintro (h|⟨i,hi,rfl⟩) <;> omega
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨x-(d+1),by omega,by omega⟩

theorem unit_bound (d x:ℕ) (hd:3 ≤ d) (hx:x∈unitStarts d) : x < 3*d-1 := by
  have hh:unitCut d x :=(unit_mem d x hd).mp hx
  unfold unitCut at hh
  omega

theorem vert_bound (d x:ℕ) (hx:x∈vertStarts d) : x < 2*d := by
  have hh:vertCut d x :=(vert_mem d x).mp hx
  unfold vertCut at hh
  omega

theorem unit_card_le (d:ℕ) : (unitStarts d).card ≤ 2*(d-1) := by
  unfold unitStarts
  have h:=card_union_le ((range (d-1)).image (orig d)) ((range (d-1)).image (fun i=>orig d i+d))
  have ha:=card_image_le (s:=range (d-1)) (f:=orig d)
  have hb:=card_image_le (s:=range (d-1)) (f:=fun i=>orig d i+d)
  rw [card_range] at ha hb
  omega

theorem vert_card_le (d:ℕ) : (vertStarts d).card ≤ 2*(d-1) := by
  unfold vertStarts
  have h:=card_union_le (range (d-1)) ((range (d-1)).image (fun i=>d+1+i))
  have hb:=card_image_le (s:=range (d-1)) (f:=fun i=>d+1+i)
  rw [card_range] at h hb
  omega

theorem horizontalCut_nat (d c r:ℕ) (hd:3 ≤ d) (h:horizontalCut d c r) :
    d*r+c∈unitStarts d := by
  rw [unit_mem d _ hd]
  unfold horizontalCut at h
  unfold unitCut
  obtain ⟨hc,h|h|h⟩:=h
  · rw [h,Nat.mul_one];omega
  · rw [h.1,Nat.mul_zero,Nat.zero_add];omega
  · rw [h.1,Nat.mul_comm d 2];omega

theorem verticalCut_nat_iff (d c r:ℕ) (hd:3 ≤ d) (hc:c < d) :
    d*r+c∈vertStarts d ↔ verticalCut d c r := by
  rw [vert_mem]
  unfold vertCut verticalCut
  rcases Nat.eq_zero_or_pos r with rfl|hr
  · simp
    omega
  by_cases he:r=1
  · rw [he,Nat.mul_one]
    omega
  · have hm:=Nat.mul_le_mul_left d (show 2 ≤ r by omega)
    omega

#print axioms unit_mem
#print axioms vert_mem
#print axioms unit_bound
#print axioms vert_bound
#print axioms unit_card_le
#print axioms vert_card_le
#print axioms horizontalCut_nat
#print axioms verticalCut_nat_iff
end PacketCuts
