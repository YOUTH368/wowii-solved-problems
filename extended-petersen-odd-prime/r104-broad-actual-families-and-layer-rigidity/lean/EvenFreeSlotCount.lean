/- SPDX-License-Identifier: MIT -/
import EvenFreeSlotMasks
namespace EvenFreeSlotMasks
open Finset

def freeEven (h : ℕ) := (range h).filter (fun l=>freeSlot h (2*l))
def freeOdd (h : ℕ) := (range h).filter (fun l=>freeSlot h (2*l+1))
def lostEven (h : ℕ) := (range h).filter (fun l=>freeSlot h (2*l) ∧ bad h l ∧ ¬freeSlot h (2*l+1))
def lostOdd (h : ℕ) := (range h).filter (fun l=>freeSlot h (2*l+1) ∧ bad h l)
def affected (h : ℕ) := (range h).filter (fun l=>bad h l ∧ (freeSlot h (2*l) ∨ freeSlot h (2*l+1)))

theorem free_even_split (h : ℕ) : freeEven h = E h ∪ lostEven h := by
  ext j
  simp only [freeEven,E,lostEven,mem_filter,mem_range,mem_union]
  tauto

theorem free_odd_split (h : ℕ) : freeOdd h = O h ∪ lostOdd h := by
  ext j
  simp only [freeOdd,O,lostOdd,mem_filter,mem_range,mem_union]
  tauto

theorem affected_split (h : ℕ) : affected h = lostEven h ∪ lostOdd h := by
  ext j
  simp only [affected,lostEven,lostOdd,mem_filter,mem_range,mem_union]
  tauto

theorem disj_even (h : ℕ) : Disjoint (E h) (lostEven h) := by
  apply disjoint_left.mpr
  intro a
  simp only [E,lostEven,mem_filter,mem_range]
  tauto

theorem disj_odd (h : ℕ) : Disjoint (O h) (lostOdd h) := by
  apply disjoint_left.mpr
  intro a
  simp only [O,lostOdd,mem_filter,mem_range]
  tauto

theorem disj_lost (h : ℕ) : Disjoint (lostEven h) (lostOdd h) := by
  apply disjoint_left.mpr
  intro a
  simp only [lostEven,lostOdd,mem_filter,mem_range]
  tauto

theorem even_odd_cover (h : ℕ) :
    (freeEven h).image (2*·) ∪ (freeOdd h).image (fun j=>2*j+1) = Ico (h/3) (h/3+h) := by
  ext j
  rw [mem_union,mem_Ico]
  constructor
  · rintro (he|ho)
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp ha).2
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp ho
      exact (mem_filter.mp ha).2
  · intro hj
    by_cases hm : j%2=0
    · left
      refine mem_image.mpr ⟨j/2,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
      · unfold freeSlot; omega
      · omega
    · right
      refine mem_image.mpr ⟨j/2,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
      · unfold freeSlot; omega
      · omega

theorem free_slot_count (h : ℕ) : (freeEven h).card+(freeOdd h).card=h := by
  have hd : Disjoint ((freeEven h).image (2*·)) ((freeOdd h).image (fun j=>2*j+1)) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    obtain ⟨i,_,he⟩ := mem_image.mp hb
    omega
  have h1 : Set.InjOn (fun j:ℕ=>2*j) ↑(freeEven h) := by intro j _ i _ he; dsimp at he; omega
  have h2 : Set.InjOn (fun j:ℕ=>2*j+1) ↑(freeOdd h) := by intro j _ i _ he; dsimp at he; omega
  have hc := congrArg Finset.card (even_odd_cover h)
  rw [card_union_of_disjoint hd,card_image_of_injOn h1,card_image_of_injOn h2,Nat.card_Ico] at hc
  omega

theorem exact_exponent (h : ℕ) : (E h).card+(O h).card=h-(affected h).card := by
  have he := free_slot_count h
  rw [free_even_split h,free_odd_split h,card_union_of_disjoint (disj_even h),card_union_of_disjoint (disj_odd h)] at he
  rw [affected_split h,card_union_of_disjoint (disj_lost h)]
  omega

theorem freeMasks_count_explicit (h : ℕ) : (freeMasks h).card=2^(h-(affected h).card) := by
  rw [freeMasks_card,exact_exponent]

theorem freeMasks_count_no_three (h : ℕ) (hn : ¬3∣8*h+1) :
    (freeMasks h).card=2^h := by
  rw [freeMasks_count_explicit]
  have he : affected h=∅ := by
    ext j; simp [affected,bad,hn]
  simp [he]

#print axioms free_even_split
#print axioms free_odd_split
#print axioms affected_split
#print axioms disj_even
#print axioms disj_odd
#print axioms disj_lost
#print axioms even_odd_cover
#print axioms free_slot_count
#print axioms exact_exponent
#print axioms freeMasks_count_explicit
#print axioms freeMasks_count_no_three

theorem affected_image (h : ℕ) (hn : 3∣8*h+1) :
    affected h = (Icc ((h/3+4)/6) (2*(h/3)/3)).image (3*·) := by
  have hm : h%3=1 := by omega
  ext l
  simp only [affected,mem_filter,mem_range,bad,hn,true_and,freeSlot,mem_image,mem_Icc]
  constructor
  · intro hl
    refine ⟨l/3,?_,by omega⟩
    omega
  · rintro ⟨j,hj,rfl⟩
    omega

theorem affected_count_three (h : ℕ) (hn : 3∣8*h+1) :
    (affected h).card = 2*(h/3)/3+1-(h/3+4)/6 := by
  rw [affected_image h hn,card_image_of_injOn, Nat.card_Icc]
  intro a _ b _ he
  dsimp at he
  omega

theorem affected_bound (h : ℕ) : 6*(affected h).card≤h+6 := by
  by_cases hn : 3∣8*h+1
  · rw [affected_count_three h hn]
    omega
  · have he : affected h=∅ := by ext j; simp [affected,bad,hn]
    simp [he]

theorem exponent_lower (h : ℕ) :
    6*(h-(affected h).card)+6 ≥ 5*h := by
  have := affected_bound h
  omega

#print axioms affected_image
#print axioms affected_count_three
#print axioms affected_bound
#print axioms exponent_lower
end EvenFreeSlotMasks
