/- SPDX-License-Identifier: MIT -/
import IndependentOrbit
namespace IndependentAssembly
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeKeyedLayer
open PacketCuts IndependentPlaced IndependentOrbit
open PacketPlaced (moved moved_mem)
open PacketOrbit (castStarts SnakeClass)
open PacketAssembly (dirs)
abbrev V (k:ℕ) := ZMod (4*k+1)
def target (k B C s : ℕ) (d x : V k) : ℕ :=
  if d=1 then
    if x∈castStarts k (unitStarts B) then 1
    else if x∈castStarts k (rightUnit s C) then 2 else 0
  else if d=(B:V k) then
    if x∈castStarts k (vertStarts B) then 0 else 1
  else
    if x∈castStarts k (rightVert s C) then 0 else 2

def HasTarget (k B C s i : ℕ) (e : Sym2 (V k)) : Prop :=
  ∃ d∈dirs k B C, ∃ x : V k,e=orbitEdge d x ∧ target k B C s d x=i

theorem target_unique (k B C s : ℕ) (hno : NoOpposite (dirs k B C))
    (i j : ℕ) (e : Sym2 (V k)) (hi : HasTarget k B C s i e) (hj : HasTarget k B C s j e) : i=j := by
  obtain ⟨d,hd,x,hx,hix⟩:=hi
  obtain ⟨f,hf,y,hy,hjy⟩:=hj
  rcases (orbitEdge_eq_iff d f x y).mp (hx.symm.trans hy) with h|h
  · rw [h.1,h.2] at hix
    exact hix.symm.trans hjy
  · exact False.elim ((hno f hf) (h.2 ▸ hd))

theorem target_sub (k B C s i : ℕ) (e : Sym2 (V k)) (h : HasTarget k B C s i e) :
    e∈edgeCover (dirs k B C) := by
  obtain ⟨d,hd,x,rfl,_⟩:=h
  exact mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

theorem class_cycle (k B C s i : ℕ) (A : V k→V k) (hA : ∀ z, HasTarget k B C s i s(A z,A (z+1))) :
    ∀ e∈cyclicOrderCover A,HasTarget k B C s i e := by
  intro e he
  obtain ⟨z,_,rfl⟩:=mem_image.mp he
  exact hA z

theorem class_disjoint (k B C s i j : ℕ) (A D : V k→V k) (hno : NoOpposite (dirs k B C))
    (hi : i≠j) (hA : ∀ z, HasTarget k B C s i s(A z,A (z+1)))
    (hD : ∀ z, HasTarget k B C s j s(D z,D (z+1))) :
    Disjoint (cyclicOrderCover A) (cyclicOrderCover D) := by
  apply disjoint_left.mpr
  intro e he hd
  exact hi (target_unique k B C s hno i j e (class_cycle k B C s i A hA e he)
    (class_cycle k B C s j D hD e hd))

/-- Three explicitly bijective cycles of their assigned colors automatically
partition every orbit edge by exact cardinality. No local edge omission can
survive this argument. -/
theorem target_partition (k B C s : ℕ) (hk : 0 < k)
    (hno : NoOpposite (dirs k B C)) (hcard : (dirs k B C).card=3)
    (A D E : V k→V k) (hA : Function.Bijective A) (hD : Function.Bijective D)
    (hE : Function.Bijective E)
    (ha : ∀ z,HasTarget k B C s 0 s(A z,A (z+1)))
    (hd : ∀ z,HasTarget k B C s 1 s(D z,D (z+1)))
    (he : ∀ z,HasTarget k B C s 2 s(E z,E (z+1))) :
    Disjoint (cyclicOrderCover A) (cyclicOrderCover D) ∧
    Disjoint (cyclicOrderCover A) (cyclicOrderCover E) ∧
    Disjoint (cyclicOrderCover D) (cyclicOrderCover E) ∧
    cyclicOrderCover A ∪ cyclicOrderCover D ∪ cyclicOrderCover E=edgeCover (dirs k B C) := by
  have hAD := class_disjoint k B C s 0 1 A D hno (by decide) ha hd
  have hAE := class_disjoint k B C s 0 2 A E hno (by decide) ha he
  have hDE := class_disjoint k B C s 1 2 D E hno (by decide) hd he
  refine ⟨hAD,hAE,hDE,eq_of_subset_of_card_le ?_ ?_⟩
  · intro e hx
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with h|h
      · exact target_sub k B C s 0 e (class_cycle k B C s 0 A ha e h)
      · exact target_sub k B C s 1 e (class_cycle k B C s 1 D hd e h)
    · exact target_sub k B C s 2 e (class_cycle k B C s 2 E he e h)
  · rw [card_edgeCover _ hno,hcard,card_union_of_disjoint (disjoint_union_left.mpr ⟨hAE,hDE⟩),
      card_union_of_disjoint hAD,cyclic_cover_card hk A hA,cyclic_cover_card hk D hD,cyclic_cover_card hk E hE,
      ZMod.card]
    omega

theorem assigned_mem (k B C s i : ℕ) (hno : NoOpposite (dirs k B C))
    (A D E : V k→V k)
    (ha : ∀ z,HasTarget k B C s 0 s(A z,A (z+1)))
    (hd : ∀ z,HasTarget k B C s 1 s(D z,D (z+1)))
    (he : ∀ z,HasTarget k B C s 2 s(E z,E (z+1)))
    (hc : cyclicOrderCover A ∪ cyclicOrderCover D ∪ cyclicOrderCover E=edgeCover (dirs k B C))
    (e : Sym2 (V k)) (ht : HasTarget k B C s i e) :
    (i=0 ∧ e∈cyclicOrderCover A) ∨ (i=1 ∧ e∈cyclicOrderCover D) ∨
      (i=2 ∧ e∈cyclicOrderCover E) := by
  have hm : e∈cyclicOrderCover A ∪ cyclicOrderCover D ∪ cyclicOrderCover E := by
    rw [hc]
    exact target_sub k B C s i e ht
  rcases mem_union.mp hm with hm|hm
  · rcases mem_union.mp hm with hm|hm
    · exact Or.inl ⟨target_unique k B C s hno i 0 e ht (class_cycle k B C s 0 A ha e hm),hm⟩
    · exact Or.inr (Or.inl ⟨target_unique k B C s hno i 1 e ht (class_cycle k B C s 1 D hd e hm),hm⟩)
  · exact Or.inr (Or.inr ⟨target_unique k B C s hno i 2 e ht (class_cycle k B C s 2 E he e hm),hm⟩)


theorem cast_unit_disjoint (k b c s:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) (hs : 3*b ≤ s) (hfin:finish s c < 4*k+1) :
    Disjoint (castStarts k (unitStarts b)) (castStarts k (rightUnit s c)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,hea⟩:=mem_image.mp hx
  obtain ⟨e,he,hee⟩:=mem_image.mp hy
  have ha' : a < 4*k+1:=by have:=unit_bound b a hb ha;unfold finish at hfin;omega
  have he' : e < 4*k+1:=by
    have h:=moved_mem.mp he
    have :=unit_bound c _ hc h.2
    unfold finish at hfin
    omega
  have hh:=congrArg ZMod.val (hea.trans hee.symm)
  rw [ZMod.val_natCast_of_lt ha',ZMod.val_natCast_of_lt he'] at hh
  have hh1:=unit_bound b a hb ha
  have hh2: s≤e :=(moved_mem.mp he).1
  omega

theorem green_target (k b c s:ℕ) (hb:(b:V k)≠1) (hc:(c:V k)≠1) (hne:(c:V k)≠(b:V k))
    (e:Sym2 (V k)) (h:GreenClass k b c s e) : HasTarget k b c s 0 e := by
  rcases h with ⟨x,hx,hy,rfl⟩|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · exact ⟨1,by simp [dirs],x,rfl,by simp [target,hx,hy]⟩
  · exact ⟨b,by simp [dirs],x,rfl,by simp [target,hb,hx]⟩
  · exact ⟨c,by simp [dirs],x,rfl,by simp [target,hc,hne,hx]⟩

theorem left_target (k b c s:ℕ) (hb:(b:V k)≠1) (e:Sym2 (V k)) (h:SnakeClass k b 0 e) :
    HasTarget k b c s 1 e := by
  have hm (S:Finset ℕ):moved 0 S=S:=by ext x;simp [moved_mem]
  rcases h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · rw [hm] at hx
    exact ⟨1,by simp [dirs],x,rfl,by simp [target,hx]⟩
  · rw [hm] at hx
    exact ⟨b,by simp [dirs],x,rfl,by simp [target,hb,hx]⟩

theorem right_target (k b c s:ℕ) (hc:(c:V k)≠1) (hne:(c:V k)≠(b:V k))
    (hdis:Disjoint (castStarts k (unitStarts b)) (castStarts k (rightUnit s c)))
    (e:Sym2 (V k)) (h:SnakeClass k c s e) : HasTarget k b c s 2 e := by
  rcases h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · exact ⟨1,by simp [dirs],x,rfl,by
      have hh:x∉castStarts k (unitStarts b):=fun he=>disjoint_left.mp hdis he hx
      simp [target,rightUnit,hx,hh]⟩
  · exact ⟨c,by simp [dirs],x,rfl,by simp [target,hc,hne,rightVert,hx]⟩


#print axioms target_partition
#print axioms assigned_mem
#print axioms cast_unit_disjoint
#print axioms green_target
#print axioms left_target
#print axioms right_target
end IndependentAssembly
