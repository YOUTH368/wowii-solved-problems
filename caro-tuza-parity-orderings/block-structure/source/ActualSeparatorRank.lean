/- SPDX-License-Identifier: MIT -/
import ActualCliqueSlots
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace ParityBlock
variable {V : Type*} [DecidableEq V]

def CommonOrder (S T : Finset V) (f g : V → ℤ) : Prop :=
  ∀ x ∈ S ∩ T, ∀ y ∈ S ∩ T, f x < f y ↔ g x < g y

def separatorWidth (S T : Finset V) : ℕ := S.card + T.card + 1

def separatorBucket (S T : Finset V) (f g : V → ℤ) (v : V) : ℕ :=
  if v ∈ S then lowerNumber (S ∩ T) f v else lowerNumber (S ∩ T) g v

def separatorOffset (S T : Finset V) (f g : V → ℤ) (v : V) : ℕ :=
  if v ∈ S then
    if v ∈ T then 2 * separatorWidth S T else lowerNumber S f v
  else separatorWidth S T + lowerNumber T g v

def separatorRank (S T : Finset V) (f g : V → ℤ) (v : V) : ℤ :=
  ((2 * separatorWidth S T + 1) * separatorBucket S T f g v +
    separatorOffset S T f g v : ℕ)

omit [DecidableEq V] in
theorem lowerNumber_le_of_rank_lt (S : Finset V) {f : V → ℤ} {x y : V}
    (h : f x < f y) :
    lowerNumber S f x ≤ lowerNumber S f y := by
  apply Finset.card_le_card
  intro u hu
  simp only [lowerSet,Finset.mem_filter] at hu ⊢
  exact ⟨hu.1,lt_trans hu.2 h⟩

theorem separatorBucket_left {S T : Finset V} {f g : V → ℤ} {x : V}
    (hx : x ∈ S) :
    separatorBucket S T f g x = lowerNumber (S ∩ T) f x := by
  simp [separatorBucket,hx]

theorem separatorBucket_right {S T : Finset V} {f g : V → ℤ} {x : V}
    (hAgree : CommonOrder S T f g) (hx : x ∈ T) :
    separatorBucket S T f g x = lowerNumber (S ∩ T) g x := by
  by_cases hs : x ∈ S
  · simp only [separatorBucket,if_pos hs,lowerNumber]
    congr 1
    ext u
    simp only [lowerSet,Finset.mem_filter]
    by_cases hu : u ∈ S ∩ T
    · simp [hu,hAgree u hu x (Finset.mem_inter.mpr ⟨hs,hx⟩)]
    · simp [hu]
  · simp [separatorBucket,hs]

theorem separatorOffset_lt {S T : Finset V} {f g : V → ℤ} {x : V}
    (hx : x ∈ S ∪ T) :
    separatorOffset S T f g x < 2 * separatorWidth S T + 1 := by
  by_cases hs : x ∈ S
  · by_cases ht : x ∈ T
    · simp [separatorOffset,hs,ht]
    · have h := lowerNumber_lt_card S f hs
      simp only [separatorOffset, if_pos hs,if_neg ht,separatorWidth]
      omega
  · have ht := (Finset.mem_union.mp hx).resolve_left hs
    have h := lowerNumber_lt_card T g ht
    simp only [separatorOffset,if_neg hs,separatorWidth]
    omega

theorem rankKey_lt_of_bucket_lt {W b c x y : ℕ}
    (hb : b < c) (hx : x < W) :
    W*b+x < W*c+y := by
  have h := Nat.mul_le_mul_left W (show b+1 ≤ c by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

theorem rankKey_eq_offsets {W b c x y : ℕ} (hx : x < W) (hy : y < W)
    (h : W*b+x = W*c+y) : b=c ∧ x=y := by
  have hbc : b=c := by
    rcases lt_trichotomy b c with hlt | he | hgt
    · have hbad := rankKey_lt_of_bucket_lt (W:=W) (y:=y) hlt hx
      omega
    · exact he
    · have hbad := rankKey_lt_of_bucket_lt (W:=W) (y:=x) hgt hy
      omega
  subst c
  exact ⟨rfl,by omega⟩

/-- Local strict rank order is preserved on the left piece. Shared
vertices are at the end of their bucket; strict-left vertices use
offsets in the first range. -/
theorem separatorRank_lt_left_forward {S T : Finset V} {f g : V → ℤ} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : f x < f y) :
    separatorRank S T f g x < separatorRank S T f g y := by
  have hB : separatorBucket S T f g x ≤ separatorBucket S T f g y := by
    rw [separatorBucket_left hx,separatorBucket_left hy]
    exact lowerNumber_le_of_rank_lt _ hxy
  by_cases hEq : separatorBucket S T f g x = separatorBucket S T f g y
  · have hxT : x ∉ T := by
      intro ht
      have h := lowerNumber_lt_of_rank_lt (Finset.mem_inter.mpr ⟨hx,ht⟩) hxy
      rw [separatorBucket_left hx,separatorBucket_left hy] at hEq
      omega
    have hOff : separatorOffset S T f g x < separatorOffset S T f g y := by
      by_cases hyT : y ∈ T
      · have h := lowerNumber_lt_card S f hx
        simp only [separatorOffset,if_pos hx,if_pos hy,if_neg hxT,if_pos hyT,separatorWidth]
        omega
      · simp only [separatorOffset,if_pos hx,if_pos hy,if_neg hxT,if_neg hyT]
        exact lowerNumber_lt_of_rank_lt hx hxy
    unfold separatorRank
    rw [Int.ofNat_lt,hEq]
    exact Nat.add_lt_add_left hOff _
  · have hlt : separatorBucket S T f g x < separatorBucket S T f g y := by omega
    have hxO := separatorOffset_lt (f:=f) (g:=g) (T:=T) (Finset.mem_union.mpr (Or.inl hx))
    unfold separatorRank
    rw [Int.ofNat_lt]
    exact rankKey_lt_of_bucket_lt hlt hxO

theorem separatorRank_lt_right_forward {S T : Finset V} {f g : V → ℤ} {x y : V}
    (hAgree : CommonOrder S T f g) (hx : x ∈ T) (hy : y ∈ T) (hxy : g x < g y) :
    separatorRank S T f g x < separatorRank S T f g y := by
  have hB : separatorBucket S T f g x ≤ separatorBucket S T f g y := by
    rw [separatorBucket_right hAgree hx,separatorBucket_right hAgree hy]
    exact lowerNumber_le_of_rank_lt _ hxy
  by_cases hEq : separatorBucket S T f g x = separatorBucket S T f g y
  · have hxS : x ∉ S := by
      intro hs
      have h := lowerNumber_lt_of_rank_lt (Finset.mem_inter.mpr ⟨hs,hx⟩) hxy
      rw [separatorBucket_right hAgree hx,separatorBucket_right hAgree hy] at hEq
      omega
    have hOff : separatorOffset S T f g x < separatorOffset S T f g y := by
      by_cases hyS : y ∈ S
      · have h := lowerNumber_lt_card T g hx
        simp only [separatorOffset,if_neg hxS,if_pos hyS,if_pos hy,separatorWidth]
        omega
      · simp only [separatorOffset,if_neg hxS,if_neg hyS]
        exact Nat.add_lt_add_left (lowerNumber_lt_of_rank_lt hx hxy) _
    unfold separatorRank
    rw [Int.ofNat_lt,hEq]
    exact Nat.add_lt_add_left hOff _
  · have hlt : separatorBucket S T f g x < separatorBucket S T f g y := by omega
    have hxO := separatorOffset_lt (f:=f) (g:=g) (S:=S) (Finset.mem_union.mpr (Or.inr hx))
    unfold separatorRank
    rw [Int.ofNat_lt]
    exact rankKey_lt_of_bucket_lt hlt hxO

theorem separatorRank_lt_left {S T : Finset V} {f g : V → ℤ} {x y : V}
    (hf : RankDistinct S f) (hx : x ∈ S) (hy : y ∈ S) :
    separatorRank S T f g x < separatorRank S T f g y ↔ f x < f y := by
  refine ⟨?_,separatorRank_lt_left_forward hx hy⟩
  intro h
  rcases lt_trichotomy (f x) (f y) with hlt | he | hgt
  · exact hlt
  · have hxy := hf x hx y hy he
    subst y
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (separatorRank_lt_left_forward hy hx hgt)).elim

theorem separatorRank_lt_right {S T : Finset V} {f g : V → ℤ} {x y : V}
    (hAgree : CommonOrder S T f g) (hg : RankDistinct T g) (hx : x ∈ T) (hy : y ∈ T) :
    separatorRank S T f g x < separatorRank S T f g y ↔ g x < g y := by
  refine ⟨?_,separatorRank_lt_right_forward hAgree hx hy⟩
  intro h
  rcases lt_trichotomy (g x) (g y) with hlt | he | hgt
  · exact hlt
  · have hxy := hg x hx y hy he
    subst y
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (separatorRank_lt_right_forward hAgree hy hx hgt)).elim

theorem separatorRank_distinct {S T : Finset V} {f g : V → ℤ}
    (hAgree : CommonOrder S T f g) (hf : RankDistinct S f) (hg : RankDistinct T g) :
    RankDistinct (S ∪ T) (separatorRank S T f g) := by
  intro x hx y hy he
  have sameLeft (hxS : x∈S) (hyS : y∈S) : x=y := by
    apply hf x hxS y hyS
    rcases lt_trichotomy (f x) (f y) with hlt | hEq | hgt
    · have hb := separatorRank_lt_left_forward (T:=T) (g:=g) hxS hyS hlt
      omega
    · exact hEq
    · have hb := separatorRank_lt_left_forward (T:=T) (g:=g) hyS hxS hgt
      omega
  have sameRight (hxT : x∈T) (hyT : y∈T) : x=y := by
    apply hg x hxT y hyT
    rcases lt_trichotomy (g x) (g y) with hlt | hEq | hgt
    · have hb := separatorRank_lt_right_forward hAgree hxT hyT hlt
      omega
    · exact hEq
    · have hb := separatorRank_lt_right_forward hAgree hyT hxT hgt
      omega
  have hOx := separatorOffset_lt (f:=f) (g:=g) hx
  have hOy := separatorOffset_lt (f:=f) (g:=g) hy
  have h : separatorOffset S T f g x = separatorOffset S T f g y := by
    unfold separatorRank at he
    rw [Int.ofNat_inj] at he
    exact (rankKey_eq_offsets hOx hOy he).2
  by_cases hxS : x∈S
  · by_cases hyS : y∈S
    · exact sameLeft hxS hyS
    · have hyT := (Finset.mem_union.mp hy).resolve_left hyS
      by_cases hxT : x∈T
      · exact sameRight hxT hyT
      · have hL := lowerNumber_lt_card S f hxS
        simp only [separatorOffset,if_pos hxS,if_neg hxT,if_neg hyS,separatorWidth] at h
        omega
  · have hxT := (Finset.mem_union.mp hx).resolve_left hxS
    by_cases hyT : y∈T
    · exact sameRight hxT hyT
    · have hyS := (Finset.mem_union.mp hy).resolve_right hyT
      have hL := lowerNumber_lt_card S f hyS
      simp only [separatorOffset,if_neg hxS,if_pos hyS,if_neg hyT,separatorWidth] at h
      omega

/-- Arbitrary finite overlap: any two actual rank orders agreeing on
the common separator can be glued, not just a one-vertex intersection.
All within-piece order comparisons are preserved. No assertion that
incident contributions on shared edges are disjoint. -/
theorem actual_separator_order {S T : Finset V} (f g : V → ℤ)
    (hAgree : CommonOrder S T f g) (hf : RankDistinct S f) (hg : RankDistinct T g) :
    ∃ F : V → ℤ, RankDistinct (S ∪ T) F ∧
      (∀ x ∈ S, ∀ y ∈ S, F x < F y ↔ f x < f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, F x < F y ↔ g x < g y) := by
  exact ⟨separatorRank S T f g,separatorRank_distinct hAgree hf hg,
    fun _ hx _ hy => separatorRank_lt_left hf hx hy,
    fun _ hx _ hy => separatorRank_lt_right hAgree hg hx hy⟩

#print axioms separatorBucket_right
#print axioms rankKey_eq_offsets
#print axioms separatorRank_lt_left
#print axioms separatorRank_lt_right
#print axioms separatorRank_distinct
#print axioms actual_separator_order
end ParityBlock
