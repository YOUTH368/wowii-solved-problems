/- SPDX-License-Identifier: MIT -/
import PacketSnakeOrbit
import ThreeRectangleAssembly
namespace PacketAssembly
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeKeyedLayer
open PacketOrbit PacketPlaced PacketCuts
abbrev V (k:ℕ) := ZMod (4*k+1)
/-- The actual color of each canonical orbit edge, determined by its direction
and origin. This is a total color function, not a coloring-existence premise. -/
def target (k B C : ℕ) (d x : V k) : ℕ :=
  if d=1 then
    if x∈castStarts k (leftUnit B) then 1
    else if x∈castStarts k (rightUnit B C) then 2 else 0
  else if d=(B:V k) then
    if x∈castStarts k (leftVert B) then 0 else 1
  else
    if x∈castStarts k (rightVert B C) then 0 else 2

def dirs (k B C : ℕ) : Finset (V k) := {1,(B:V k),(C:V k)}
def HasTarget (k B C i : ℕ) (e : Sym2 (V k)) : Prop :=
  ∃ d∈dirs k B C, ∃ x : V k,e=orbitEdge d x ∧ target k B C d x=i

theorem target_unique (k B C : ℕ) (hno : NoOpposite (dirs k B C))
    (i j : ℕ) (e : Sym2 (V k)) (hi : HasTarget k B C i e) (hj : HasTarget k B C j e) : i=j := by
  obtain ⟨d,hd,x,hx,hix⟩:=hi
  obtain ⟨f,hf,y,hy,hjy⟩:=hj
  rcases (orbitEdge_eq_iff d f x y).mp (hx.symm.trans hy) with h|h
  · rw [h.1,h.2] at hix
    exact hix.symm.trans hjy
  · exact False.elim ((hno f hf) (h.2 ▸ hd))

theorem target_sub (k B C i : ℕ) (e : Sym2 (V k)) (h : HasTarget k B C i e) :
    e∈edgeCover (dirs k B C) := by
  obtain ⟨d,hd,x,rfl,_⟩:=h
  exact mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

theorem class_cycle (k B C i : ℕ) (A : V k→V k) (hA : ∀ z, HasTarget k B C i s(A z,A (z+1))) :
    ∀ e∈cyclicOrderCover A,HasTarget k B C i e := by
  intro e he
  obtain ⟨z,_,rfl⟩:=mem_image.mp he
  exact hA z

theorem class_disjoint (k B C i j : ℕ) (A D : V k→V k) (hno : NoOpposite (dirs k B C))
    (hi : i≠j) (hA : ∀ z, HasTarget k B C i s(A z,A (z+1)))
    (hD : ∀ z, HasTarget k B C j s(D z,D (z+1))) :
    Disjoint (cyclicOrderCover A) (cyclicOrderCover D) := by
  apply disjoint_left.mpr
  intro e he hd
  exact hi (target_unique k B C hno i j e (class_cycle k B C i A hA e he)
    (class_cycle k B C j D hD e hd))

/-- Three explicitly bijective cycles of their assigned colors automatically
partition every orbit edge by exact cardinality. No local edge omission can
survive this argument. -/
theorem target_partition (k B C : ℕ) (hk : 0 < k)
    (hno : NoOpposite (dirs k B C)) (hcard : (dirs k B C).card=3)
    (A D E : V k→V k) (hA : Function.Bijective A) (hD : Function.Bijective D)
    (hE : Function.Bijective E)
    (ha : ∀ z,HasTarget k B C 0 s(A z,A (z+1)))
    (hd : ∀ z,HasTarget k B C 1 s(D z,D (z+1)))
    (he : ∀ z,HasTarget k B C 2 s(E z,E (z+1))) :
    Disjoint (cyclicOrderCover A) (cyclicOrderCover D) ∧
    Disjoint (cyclicOrderCover A) (cyclicOrderCover E) ∧
    Disjoint (cyclicOrderCover D) (cyclicOrderCover E) ∧
    cyclicOrderCover A ∪ cyclicOrderCover D ∪ cyclicOrderCover E=edgeCover (dirs k B C) := by
  have hAD := class_disjoint k B C 0 1 A D hno (by decide) ha hd
  have hAE := class_disjoint k B C 0 2 A E hno (by decide) ha he
  have hDE := class_disjoint k B C 1 2 D E hno (by decide) hd he
  refine ⟨hAD,hAE,hDE,eq_of_subset_of_card_le ?_ ?_⟩
  · intro e hx
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with h|h
      · exact target_sub k B C 0 e (class_cycle k B C 0 A ha e h)
      · exact target_sub k B C 1 e (class_cycle k B C 1 D hd e h)
    · exact target_sub k B C 2 e (class_cycle k B C 2 E he e h)
  · rw [card_edgeCover _ hno,hcard,card_union_of_disjoint (disjoint_union_left.mpr ⟨hAE,hDE⟩),
      card_union_of_disjoint hAD,cyclic_cover_card hk A hA,cyclic_cover_card hk D hD,cyclic_cover_card hk E hE,
      ZMod.card]
    omega

theorem assigned_mem (k B C i : ℕ) (hno : NoOpposite (dirs k B C))
    (A D E : V k→V k)
    (ha : ∀ z,HasTarget k B C 0 s(A z,A (z+1)))
    (hd : ∀ z,HasTarget k B C 1 s(D z,D (z+1)))
    (he : ∀ z,HasTarget k B C 2 s(E z,E (z+1)))
    (hc : cyclicOrderCover A ∪ cyclicOrderCover D ∪ cyclicOrderCover E=edgeCover (dirs k B C))
    (e : Sym2 (V k)) (ht : HasTarget k B C i e) :
    (i=0 ∧ e∈cyclicOrderCover A) ∨ (i=1 ∧ e∈cyclicOrderCover D) ∨
      (i=2 ∧ e∈cyclicOrderCover E) := by
  have hm : e∈cyclicOrderCover A ∪ cyclicOrderCover D ∪ cyclicOrderCover E := by
    rw [hc]
    exact target_sub k B C i e ht
  rcases mem_union.mp hm with hm|hm
  · rcases mem_union.mp hm with hm|hm
    · exact Or.inl ⟨target_unique k B C hno i 0 e ht (class_cycle k B C 0 A ha e hm),hm⟩
    · exact Or.inr (Or.inl ⟨target_unique k B C hno i 1 e ht (class_cycle k B C 1 D hd e hm),hm⟩)
  · exact Or.inr (Or.inr ⟨target_unique k B C hno i 2 e ht (class_cycle k B C 2 E he e hm),hm⟩)


theorem cast_unit_disjoint (k b c:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) (hfin:finish b c < 4*k+1) :
    Disjoint (castStarts k (leftUnit b)) (castStarts k (rightUnit b c)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,hea⟩:=mem_image.mp hx
  obtain ⟨e,he,hee⟩:=mem_image.mp hy
  have ha' : a < 4*k+1:=by have:=unit_bound b a hb ha;unfold finish shift at hfin;omega
  have he' : e < 4*k+1:=by
    have h:=moved_mem.mp he
    have :=unit_bound c _ hc h.2
    unfold finish at hfin
    omega
  have hh:=congrArg ZMod.val (hea.trans hee.symm)
  rw [ZMod.val_natCast_of_lt ha',ZMod.val_natCast_of_lt he'] at hh
  exact disjoint_left.mp (unit_disjoint b c hb) ha (hh.symm ▸ he)

theorem green_target (k b c:ℕ) (hb:(b:V k)≠1) (hc:(c:V k)≠1) (hne:(c:V k)≠(b:V k))
    (e:Sym2 (V k)) (h:GreenClass k b c e) : HasTarget k b c 0 e := by
  rcases h with ⟨x,hx,hy,rfl⟩|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · exact ⟨1,by simp [dirs],x,rfl,by simp [target,hx,hy]⟩
  · exact ⟨b,by simp [dirs],x,rfl,by simp [target,hb,hx]⟩
  · exact ⟨c,by simp [dirs],x,rfl,by simp [target,hc,hne,hx]⟩

theorem left_target (k b c:ℕ) (hb:(b:V k)≠1) (e:Sym2 (V k)) (h:SnakeClass k b 0 e) :
    HasTarget k b c 1 e := by
  have hm (S:Finset ℕ):moved 0 S=S:=by ext x;simp [moved_mem]
  rcases h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · rw [hm] at hx
    exact ⟨1,by simp [dirs],x,rfl,by simp [target,leftUnit,hx]⟩
  · rw [hm] at hx
    exact ⟨b,by simp [dirs],x,rfl,by simp [target,hb,leftVert,hx]⟩

theorem right_target (k b c:ℕ) (hc:(c:V k)≠1) (hne:(c:V k)≠(b:V k))
    (hdis:Disjoint (castStarts k (leftUnit b)) (castStarts k (rightUnit b c)))
    (e:Sym2 (V k)) (h:SnakeClass k c (shift b) e) : HasTarget k b c 2 e := by
  rcases h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · exact ⟨1,by simp [dirs],x,rfl,by
      have hh:x∉castStarts k (leftUnit b):=fun he=>disjoint_left.mp hdis he hx
      simp [target,rightUnit,hx,hh]⟩
  · exact ⟨c,by simp [dirs],x,rfl,by simp [target,hc,hne,rightVert,hx]⟩

theorem avoid_three {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B C:Finset G) (x y z:G) (hcard:A.card+B.card+C.card<Fintype.card G) :
    ∃ t:G,x+t∉A ∧ y+t∉B ∧ z+t∉C := by
  let U:=A.image (fun a=>a-x) ∪ B.image (fun b=>b-y) ∪ C.image (fun c=>c-z)
  have hA:(A.image (fun a=>a-x)).card≤A.card:=card_image_le
  have hB:(B.image (fun b=>b-y)).card≤B.card:=card_image_le
  have hC:(C.image (fun c=>c-z)).card≤C.card:=card_image_le
  have hU:U.card<Fintype.card G:=by
    dsimp [U]
    have h1:=card_union_le (A.image (fun a=>a-x)) (B.image (fun b=>b-y))
    have h2:=card_union_le (A.image (fun a=>a-x) ∪ B.image (fun b=>b-y)) (C.image (fun c=>c-z))
    omega
  obtain ⟨t,ht⟩:∃ t:G,t∉U:=by
    by_contra! h
    have he:U=univ:=eq_univ_iff_forall.mpr h
    rw [he,card_univ] at hU
    omega
  refine ⟨t,?_,?_,?_⟩
  · intro he;exact ht (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x+t,he,by abel⟩)))
  · intro he;exact ht (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y+t,he,by abel⟩)))
  · intro he;exact ht (mem_union_right _ (mem_image.mpr ⟨z+t,he,by abel⟩))

theorem mark_bound (k b c:ℕ) (hm:4*(b+c-2) < 4*k+1) (hb:3 ≤ b) (hc:3 ≤ c) :
    (castStarts k (leftUnit b) ∪ castStarts k (rightUnit b c)).card+
    (castStarts k (leftVert b)).card+(castStarts k (rightVert b c)).card<Fintype.card (V k) := by
  have h1:(castStarts k (leftUnit b)).card ≤ 2*(b-1):=card_image_le.trans (unit_card_le b)
  have h2:(castStarts k (rightUnit b c)).card ≤ 2*(c-1):=card_image_le.trans (card_image_le.trans (unit_card_le c))
  have h3:(castStarts k (leftVert b)).card ≤ 2*(b-1):=card_image_le.trans (vert_card_le b)
  have h4:(castStarts k (rightVert b c)).card ≤ 2*(c-1):=card_image_le.trans (card_image_le.trans (vert_card_le c))
  have hU:=card_union_le (castStarts k (leftUnit b)) (castStarts k (rightUnit b c))
  rw [ZMod.card]
  omega

#print axioms target_partition
#print axioms assigned_mem
#print axioms cast_unit_disjoint
#print axioms green_target
#print axioms left_target
#print axioms right_target
#print axioms avoid_three
#print axioms mark_bound
end PacketAssembly
