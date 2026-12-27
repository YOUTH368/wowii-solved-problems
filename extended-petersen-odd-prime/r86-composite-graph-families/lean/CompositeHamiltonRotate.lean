/- SPDX-License-Identifier: MIT -/
import GenericRainbowKey
set_option warningAsError true
namespace EPGGeneral
open Set EPGHole EPGOrbit EPGGraph
open Finset
variable {V : Type*} [DecidableEq V]

/-- A Hamilton cycle described by a cyclic enumeration of its vertices. -/
def cyclicOrderCover {m : ℕ} (c : ZMod (m+1) → V) : Finset (Sym2 V) :=
  Finset.univ.image (fun z => s(c z,c (z+1)))

def cyclicOrderPath {m : ℕ} (c : ZMod (m+1) → V) : List V :=
  List.ofFn (fun i : Fin (m+1) => c i.val)

def cyclicOrderEdges {m : ℕ} (c : ZMod (m+1) → V) : List (Edge V) :=
  List.ofFn (fun i : Fin (m+1) => (c i.val,c ((i.val:ZMod (m+1))+1)))

omit [DecidableEq V] in
theorem cyclicOrderPath_nodup {m : ℕ} (c : ZMod (m+1) → V)
    (hc : Function.Injective c) : (cyclicOrderPath c).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j he
  have he' := hc he
  apply Fin.ext
  have hv := congrArg ZMod.val he'
  simpa only [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using hv

theorem cyclicOrderPath_count {m : ℕ} (c : ZMod (m+1) → V)
    (hc : Function.Bijective c) (v : V) :
    (cyclicOrderPath c).count v=1 := by
  obtain ⟨z,hz⟩ := hc.surjective v
  rw [(cyclicOrderPath_nodup c hc.injective).count]
  apply if_pos
  apply List.mem_ofFn.mpr
  exact ⟨⟨z.val,ZMod.val_lt z⟩,by simpa only [ZMod.natCast_zmod_val] using hz⟩

omit [DecidableEq V] in
theorem cyclicOrderPath_head {m : ℕ} (c : ZMod (m+1) → V) :
    cyclicOrderPath c = c 0 :: (cyclicOrderPath c).tail := by
  unfold cyclicOrderPath
  rw [List.ofFn_succ]
  simp

omit [DecidableEq V] in
theorem cyclicOrderPath_last {m : ℕ} (c : ZMod (m+1) → V)
    (hn : cyclicOrderPath c ≠ []) :
    (cyclicOrderPath c).getLast hn = c (-1) := by
  have he : ((m:ℕ):ZMod (m+1)) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_self (m+1))
  have hn' : List.ofFn (fun i : Fin (m+1) => c i.val) ≠ [] := hn
  have hh := List.getLast_ofFn (f := fun i : Fin (m+1) => c i.val) hn'
  apply hh.trans
  congr 1
  change (m:ZMod (m+1)) = -1
  exact eq_neg_of_add_eq_zero_left he

omit [DecidableEq V] in
theorem cyclicOrderEdges_eq {m : ℕ} (c : ZMod (m+1) → V) :
    pathEdges (cyclicOrderPath c) ++ [(c (-1),c 0)] = cyclicOrderEdges c := by
  have he : ((m:ℕ):ZMod (m+1)) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_self (m+1))
  have hm : (m:ZMod (m+1)) = -1 := eq_neg_of_add_eq_zero_left he
  unfold cyclicOrderPath cyclicOrderEdges
  rw [pathEdges_ofFn,List.ofFn_succ_last]
  simp only [Fin.val_last,hm,neg_add_cancel]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  simp [Fin.val_succ,Fin.val_castSucc,Nat.cast_add]

theorem cyclicOrderEdges_cover {m : ℕ} (c : ZMod (m+1) → V) :
    (unorderedList (cyclicOrderEdges c)).toFinset = cyclicOrderCover c := by
  ext e
  simp only [cyclicOrderCover,cyclicOrderEdges,unorderedList,List.mem_toFinset,
    List.mem_map,List.mem_ofFn,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨p,⟨i,rfl⟩,rfl⟩
    exact ⟨i.val,rfl⟩
  · rintro ⟨z,rfl⟩
    refine ⟨(c z,c (z+1)),⟨⟨z.val,ZMod.val_lt z⟩,?_⟩,rfl⟩
    simp only [ZMod.natCast_zmod_val]

omit [DecidableEq V] in
theorem cyclicOrderEdges_nodup {m : ℕ} (c : ZMod (m+1) → V)
    (hc : Function.Injective c) (hm : 2 ≤ m) : (unorderedList (cyclicOrderEdges c)).Nodup := by
  unfold unorderedList cyclicOrderEdges
  rw [List.map_ofFn]
  apply List.nodup_ofFn.mpr
  intro i j he
  change s(c (i.val:ZMod (m+1)),c ((i.val:ZMod (m+1))+1)) =
    s(c (j.val:ZMod (m+1)),c ((j.val:ZMod (m+1))+1)) at he
  rw [Sym2.eq_iff] at he
  rcases he with h|h
  · have hv := congrArg ZMod.val (hc h.1)
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using hv
  · have h1 := hc h.1
    have h2 := hc h.2
    have hz : (2:ZMod (m+1)) = 0 := by
      linear_combination h2-h1
    have hv := congrArg ZMod.val hz
    rw [show (2:ZMod (m+1))=((2:ℕ):ZMod (m+1)) by rfl,
      ZMod.val_natCast_of_lt (by omega : 2 < m+1),ZMod.val_zero] at hv
    omega

/-- Rotate a cyclic enumeration to start just after a chosen key edge. -/
theorem cyclicOrder_rotate_cover {m : ℕ} (c : ZMod (m+1) → V) (z : ZMod (m+1)) :
    cyclicOrderCover (fun x => c (z+1+x)) = cyclicOrderCover c := by
  ext e
  simp only [cyclicOrderCover,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨z+1+x,?_⟩
    congr 1
    abel
  · rintro ⟨x,rfl⟩
    refine ⟨x-(z+1),?_⟩
    congr 1 <;> congr 1 <;> abel

/-- Reverse and rotate to cut a key edge with the opposite orientation. -/
theorem cyclicOrder_reverse_cover {m : ℕ} (c : ZMod (m+1) → V) (z : ZMod (m+1)) :
    cyclicOrderCover (fun x => c (z-x)) = cyclicOrderCover c := by
  ext e
  simp only [cyclicOrderCover,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨z-(x+1),?_⟩
    rw [Sym2.eq_iff]
    right
    constructor
    · rfl
    · congr 1
      abel
  · rintro ⟨x,rfl⟩
    refine ⟨z-(x+1),?_⟩
    rw [Sym2.eq_iff]
    right
    constructor <;> congr 1 <;> abel

/-- Any selected unordered edge in a cyclic Hamilton enumeration can be
cut in either prescribed direction, preserving all actual unordered edges. -/
theorem cyclicOrder_cut {m : ℕ} (c : ZMod (m+1) → V)
    (hc : Function.Bijective c) {u v : V}
    (hkey : s(u,v) ∈ cyclicOrderCover c) :
    ∃ c' : ZMod (m+1) → V, Function.Bijective c' ∧ c' 0=v ∧ c' (-1)=u ∧
      cyclicOrderCover c'=cyclicOrderCover c := by
  unfold cyclicOrderCover at hkey
  obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hkey
  rw [Sym2.eq_iff] at hz
  rcases hz with h|h
  · refine ⟨fun x=>c (z+1+x),?_,?_,?_,cyclicOrder_rotate_cover c z⟩
    · constructor
      · intro x y he
        exact add_left_cancel (hc.injective he)
      · intro x
        obtain ⟨y,rfl⟩ := hc.surjective x
        refine ⟨y-(z+1),?_⟩
        abel
    · simpa using h.2
    · change c (z+1+(-1)) = u
      rw [show z+1+(-1)=z by abel]
      exact h.1
  · refine ⟨fun x=>c (z-x),?_,?_,?_,cyclicOrder_reverse_cover c z⟩
    · constructor
      · intro x y he
        have he' := hc.injective he
        exact sub_right_injective he'
      · intro x
        obtain ⟨y,rfl⟩ := hc.surjective x
        refine ⟨z-y,?_⟩
        abel
    · simpa using h.1
    · change c (z-(-1)) = u
      rw [show z-(-1)=z+1 by abel]
      exact h.2

#print axioms cyclicOrderPath_nodup
#print axioms cyclicOrderPath_count
#print axioms cyclicOrderPath_last
#print axioms cyclicOrderEdges_eq
#print axioms cyclicOrderEdges_cover
#print axioms cyclicOrderEdges_nodup
#print axioms cyclicOrder_rotate_cover
#print axioms cyclicOrder_reverse_cover
#print axioms cyclicOrder_cut
end EPGGeneral
