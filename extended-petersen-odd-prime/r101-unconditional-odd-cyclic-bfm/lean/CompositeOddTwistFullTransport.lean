/- SPDX-License-Identifier: MIT -/
import CompositeOddTwistTransport
import CompositeFullRowExpansion
import CompositeTwistBaseCover

namespace CompositeOddTwistFullTransport
open EPGOrbit CompositeOddPairPrimitives CompositeTwistBase CompositeTwistBaseCover
open CompositeOddTwistTransport CompositeFullRowExpansion CompositeFixedIntervals CompositeFixedSnakeEdges

theorem base_nat_val_step (m j : ℕ) [NeZero m] :
    ((j:ZMod m)+1).val=step m j := by
  rw [←Nat.cast_one,←Nat.cast_add,ZMod.val_natCast]
  rfl

theorem base_value_flag (m t : ℕ) [NeZero m] (ht : t < m) (b : Bool) (x : ZMod m)
    (h : if b then x=0  ∨  x=(t:ZMod m) else x ≠ 0  ∧  x ≠ (t:ZMod m)) :
    verticalFlag b m t 0 x.val := by
  unfold verticalFlag
  cases b
  · change x ≠ 0  ∧  x ≠ (t:ZMod m) at h
    refine ⟨?_,?_⟩
    · exact fun he=>h.1 ((ZMod.val_eq_zero _).mp he)
    · intro he
      apply h.2
      rw [←ZMod.natCast_zmod_val x,he]
  · change x=0  ∨  x=(t:ZMod m) at h
    rcases h with rfl|rfl
    · exact Or.inl ZMod.val_zero
    · exact Or.inr (ZMod.val_natCast_of_lt ht)

theorem forward_color (k R m d t : ℕ) [NeZero m] (hn : k+1=(R+1)*m)
    (ht : t < m) (hmod : d*t≡1 [MOD m]) (b : Bool)
    (x y : X m) (hx : good m R x) (hy : good m R y)
    (h : forward b m R (t:ZMod m) x y) :
    colorEdge k R m d t b s(place k R m d x,place k R m d y) := by
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      change v=u+1  ∧  (if b then u=0 ∨ u=(t:ZMod m) else u ≠ 0 ∧ u ≠ (t:ZMod m)) at h
      obtain ⟨rfl,hf⟩ := h
      refine ⟨0,u.val,by omega,u.val_lt,Or.inl ⟨base_value_flag m t ht b u hf,?_⟩⟩
      change s(point k R d 0 u.val,point k R d 0 (u+1).val)=_
      have he : (u+1).val=step m u.val := by
        simpa only [ZMod.natCast_zmod_val] using base_nat_val_step m u.val
      rw [he,step,point_vertical k R m d 0 u.val hn,orbitEdge]
    | inr p =>
      rcases p with ⟨r,j⟩
      change r < R  ∧  j < m at hy
      change r=0  ∧  u=(j:ZMod m)  ∧  J b m j at h
      obtain ⟨rfl,rfl,hj⟩ := h
      refine ⟨0,j,by omega,hy.2,Or.inr ⟨by simp [horizontalFlag,hj],?_⟩⟩
      change s(point k R d 0 ((j:ZMod m).val),point k R d (0+1) j)=_
      rw [ZMod.val_natCast_of_lt hy.2,point_horizontal,orbitEdge]
  | inr p =>
    rcases p with ⟨r,j⟩
    change r < R  ∧  j < m at hx
    cases y with
    | inl v =>
      change r+1=R  ∧  v=(j:ZMod m)+(t:ZMod m)  ∧  J b m j at h
      obtain ⟨hr,rfl,hj⟩ := h
      refine ⟨R,j,by omega,hx.2,Or.inr ⟨by simp [horizontalFlag,hj],?_⟩⟩
      change s(point k R d (r+1) j,point k R d 0 (((j:ZMod m)+(t:ZMod m)).val))=_
      rw [←Nat.cast_add,ZMod.val_natCast,hr,point_wrap k R m d j t hn hmod,orbitEdge]
    | inr p =>
      rcases p with ⟨s,l⟩
      change s < R  ∧  l < m at hy
      change stepClass b m (r,j) (s,l) at h
      rcases h with ⟨hr,he|he⟩|⟨hr,hjl,hj⟩
      · change r=s at hr
        subst s
        obtain ⟨he,hj⟩ := he
        change l=step m j at he
        subst l
        refine ⟨r+1,j,by omega,hx.2,Or.inl ⟨by simpa [verticalFlag] using hj,?_⟩⟩
        change s(point k R d (r+1) j,point k R d (r+1) (step m j))=_
        rw [step,point_vertical k R m d (r+1) j hn,orbitEdge]
      · change r=s at hr
        subst s
        obtain ⟨he,hj⟩ := he
        change j=step m l at he
        subst j
        refine ⟨r+1,l,by omega,hy.2,Or.inl ⟨by simpa [verticalFlag] using hj,?_⟩⟩
        change s(point k R d (r+1) (step m l),point k R d (r+1) l)=_
        rw [Sym2.eq_swap,step,point_vertical k R m d (r+1) l hn,orbitEdge]
      · change r+1=s at hr
        change j=l at hjl
        subst s
        subst l
        refine ⟨r+1,j,by omega,hx.2,Or.inr ⟨?_,?_⟩⟩
        · have hr0 : r+1 ≠ 0 := by omega
          have hrR : r+1 ≠ R := by omega
          unfold horizontalFlag
          rw [if_neg (by omega)]
          by_cases he : r%2=0
          · simpa [he,show (r+1)%2=1 by omega] using hj
          · simpa [he,show (r+1)%2 ≠ 1 by omega] using hj
        · change s(point k R d (r+1) j,point k R d (r+1+1) j)=_
          rw [point_horizontal k R d (r+1) j,orbitEdge]

theorem full_class_color (k R m d t : ℕ) [NeZero m] (hn : k+1=(R+1)*m)
    (ht : t < m) (hmod : d*t≡1 [MOD m]) (b : Bool)
    (x y : X m) (hx : good m R x) (hy : good m R y)
    (h : fullClass b m R (t:ZMod m) x y) :
    colorEdge k R m d t b s(place k R m d x,place k R m d y) := by
  rcases h with h|h
  · exact forward_color k R m d t hn ht hmod b x y hx hy h
  · rw [Sym2.eq_swap]
    exact forward_color k R m d t hn ht hmod b y x hy hx h

#print axioms base_nat_val_step
#print axioms base_value_flag
#print axioms forward_color
#print axioms full_class_color
end CompositeOddTwistFullTransport
