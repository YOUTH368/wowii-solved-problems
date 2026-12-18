/- Adapted from YOUTH368, RegsHyperSwitchFamily.lean, for a family of cycles.
MIT License

Copyright (c) 2026 the contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import HyperParts
noncomputable section
namespace HyperCycles
open Finset
variable {n : Cycles}
open scoped Classical

private lemma next_reverse {n : Cycles} {i j : I n} (h : i = succ j) (h' : succ i = j) : False := by
  subst i
  rcases j with ⟨j,a⟩
  have he : a+1+1 = a := eq_of_heq (Sigma.mk.inj h').2
  have hz : (1+1 : Fin (n.r j+3)) = 0 :=
    add_left_cancel (((add_assoc a 1 1).symm.trans he).trans (add_zero a).symm)
  have hv := congrArg Fin.val hz
  rw [Fin.val_add] at hv
  change ((1 % (n.r j+3) + 1 % (n.r j+3)) % (n.r j+3)) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega : 1 < n.r j+3), Nat.mod_eq_of_lt (by omega : 1+1 < n.r j+3)] at hv
  omega

private lemma weight_inj : Function.Injective (@w n) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hc : offset a = offset b := by
    have hi := rem_bounds (a,i)
    have hj := rem_bounds (b,j)
    have hp := y_pos (Fintype.card (I n))
    have hh : (offset a - offset b) * M n = remW (b,j) - remW (a,i) := by
      unfold w at h
      simp only at h
      linear_combination h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hg
    · have hd : offset a - offset b ≤ -1 := by omega
      have hs := mul_le_mul_of_nonneg_right hd (show 0 ≤ M n by unfold M; linarith)
      rw [hh] at hs
      unfold M at hs
      linarith
    · have hd : 1 ≤ offset a - offset b := by omega
      have hs := mul_le_mul_of_nonneg_right hd (show 0 ≤ M n by unfold M; linarith)
      rw [hh] at hs
      unfold M at hs
      linarith
  have hab : a = b := by
    have hi : Function.Injective offset := by decide +kernel
    exact hi hc
  subst b
  have hm : remW (a,i) = remW (a,j) := by
    unfold w at h
    simp only at h
    linarith
  suffices i = j by subst j; rfl
  by_cases ha : a = 0
  · have he : y (idx i) + y (idx (succ i)) = y (idx j) + y (idx (succ j)) := by
      simp [remW, ha] at hm
      linarith
    rcases sidon he with h | h
    · exact idx_inj h.1
    · exact (next_reverse (idx_inj h.1) (idx_inj h.2)).elim
  · exact idx_inj (y_strict.injective (by simpa [remW, ha] using hm))

private def relEdge (p : V n ≃ V n) (e : Edge n) : Edge n :=
  e.map p.toEmbedding

private lemma mem_relEdge (p : V n ≃ V n) {e : Edge n} {v : V n} :
    v ∈ relEdge p e ↔ p.symm v ∈ e := by
  simp only [relEdge, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · exact fun h => ⟨_, h, p.apply_symm_apply v⟩

private lemma relEdge_inj (p : V n ≃ V n) : Function.Injective (relEdge p) :=
  Finset.map_injective _

private lemma swapEdge_mem (u v x : V n) (e : Edge n) :
    x ∈ relEdge (Equiv.swap u v) e ↔ Equiv.swap u v x ∈ e := by
  rw [mem_relEdge, Equiv.symm_swap]

private lemma swapEdge_both {u v : V n} {e : Edge n} (hu : u ∈ e) (hv : v ∈ e) :
    relEdge (Equiv.swap u v) e = e := by
  ext x
  rw [swapEdge_mem, Equiv.swap_apply_def]
  by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp_all

private lemma swapEdge_replace {u v : V n} {e : Edge n} (hu : u ∈ e) (hv : v ∉ e) :
    relEdge (Equiv.swap u v) e = insert v (e.erase u) := by
  have hne : u ≠ v := fun h => hv (h ▸ hu)
  ext x
  rw [swapEdge_mem, Equiv.swap_apply_def]
  by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp_all [Finset.mem_erase]

private lemma swapEdge_weight {u v : V n} {e : Edge n} (hu : u ∈ e) (hv : v ∉ e) :
    edgeWeight (relEdge (Equiv.swap u v) e) + w u = edgeWeight e + w v := by
  rw [swapEdge_replace hu hv]
  simp only [edgeWeight]
  rw [Finset.sum_insert (fun h => hv (Finset.mem_of_mem_erase h))]
  have hh := Finset.sum_erase_add e (fun x => w x) hu
  linarith

private lemma red_nonneg {e : Edge n} (he : e ∈ Gred n) : 0 ≤ edgeWeight e := by
  rcases mem_union.mp he with hp | hr
  · exact (mem_filter.mp hp).2.le
  · rw [(zero_sound (red_zero_sub hr)).2]


lemma swap_legal {u v : V n} (h : u.1 = v.1) {e : Edge n} (he : legal e) :
    legal (relEdge (Equiv.swap u v) e) := by
  let p := Equiv.swap u v
  have hc (t : V n) : (p t).1 = t.1 := by
    simp only [p,Equiv.swap_apply_def]
    split
    · subst t; exact h.symm
    · split
      · subst t; exact h
      · rfl
  obtain ⟨i,j,k,rfl⟩ := he
  refine ⟨(p (A i)).2,(p (B j)).2,(p (C k)).2,?_⟩
  have ha : p (A i) = A (p (A i)).2 := Prod.ext (hc _) rfl
  have hb : p (B j) = B (p (B j)).2 := Prod.ext (hc _) rfl
  have hd : p (C k) = C (p (C k)).2 := Prod.ext (hc _) rfl
  change relEdge p _ = _
  simp only [relEdge,triple,map_insert,map_singleton,Equiv.toEmbedding_apply]
  exact congrArg₂ insert ha (congrArg₂ insert hb (congrArg (fun t => ({t} : Edge n)) hd))

def baseTri (n : Cycles) := (Gred n).filter legal

lemma positive_tri {e : Edge n} (hl : legal e) (hc : e.card = 3) (hw : 0 < edgeWeight e) :
    e ∈ baseTri n := mem_filter.mpr ⟨mem_union_left _ (mem_filter.mpr
      ⟨(allEdges_iff_card _).mpr hc,hw⟩),hl⟩

theorem tri_strict {u v : V n} (hc : u.1 = v.1) (hlt : w u < w v) :
    degree (baseTri n) u < degree (baseTri n) v := by
  classical
  let p := Equiv.swap u v
  let D : V n → HG n := fun x => (baseTri n).filter (fun e => x ∈ e)
  let q : Edge n ↪ Edge n := ⟨relEdge p, relEdge_inj p⟩
  have hne : u ≠ v := fun h => (ne_of_lt hlt) (congrArg w h)
  have hUV : (D u).map q ⊆ D v := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_map.mp he
    obtain ⟨hfG, hfu⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨?_, ?_⟩
    · change relEdge p f ∈ baseTri n
      by_cases hfv : v ∈ f
      · rw [show relEdge p f = f from swapEdge_both hfu hfv]
        exact hfG
      · apply positive_tri (swap_legal hc (mem_filter.mp hfG).2)
        · simpa [p,relEdge] using (allEdges_iff_card f).mp (red_valid (mem_filter.mp hfG).1)
        · have hh := swapEdge_weight hfu hfv
          have hn := red_nonneg (mem_filter.mp hfG).1
          change 0 < edgeWeight (relEdge (Equiv.swap u v) f)
          linarith
    · change v ∈ relEdge p f
      rw [mem_relEdge, show p.symm v = u by simp [p]]
      exact hfu
  have hProper : ∃ e ∈ D v, e ∉ (D u).map q := by
    obtain ⟨i, hi⟩ : ∃ i : I n, u ∈ S i := by
      have he : ((blue n).filter fun e => u ∈ e).Nonempty := by
        rw [← Finset.card_pos]
        change 0 < degree (blue n) u
        rw [blue_degree]
        decide
      obtain ⟨e, he⟩ := he
      obtain ⟨i,rfl⟩ := blue_mem.mp (mem_filter.mp he).1
      exact ⟨i,(mem_filter.mp he).2⟩
    have hvi : v ∉ S i := by
      intro hv
      simp only [S,triple,mem_insert,mem_singleton] at hi hv
      rcases hi with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact hne rfl | simp [A,B,C] at hc
    refine ⟨relEdge p (S i), mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · apply positive_tri (swap_legal hc (show legal (S i) from ⟨_,_,_,rfl⟩))
      · simpa [relEdge] using S_card i
      · have hh := swapEdge_weight hi hvi
        rw [S_weight] at hh
        change 0 < edgeWeight (relEdge (Equiv.swap u v) (S i))
        linarith
    · rw [mem_relEdge, show p.symm v = u by simp [p]]
      exact hi
    · intro h
      obtain ⟨f,hf,hq⟩ := mem_map.mp h
      have he : f = S i := relEdge_inj p hq
      have hs : S i ∈ Gred n := he ▸ (mem_filter.mp (mem_filter.mp hf).1).1
      rcases mem_union.mp hs with hp | hr
      · have hh := (mem_filter.mp hp).2
        rw [S_weight] at hh
        exact (lt_irrefl _) hh
      · exact (Finset.disjoint_left.mp red_not_blue) hr (blue_mem.mpr ⟨i,rfl⟩)
  have hss : (D u).map q ⊂ D v :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hUV,fun he =>
      let ⟨x,hx,hn⟩ := hProper
      hn (he.symm ▸ hx)⟩
  have hcard := Finset.card_lt_card hss
  rw [Finset.card_map] at hcard
  exact hcard


theorem distinct_within (x : Bits n) {u v : V n} (hc : u.1 = v.1)
    (h : degree (tri x) u = degree (tri x) v) : u = v := by
  let z : Bits n := fun _ => false
  have he : tri z = baseTri n := by
    have hm : matching z = red n := by
      apply image_congr
      intro i _
      simp [selectEdge,z]
    rw [tri,graph,hm]; rfl
  rw [tri_degree x z, tri_degree x z v,he] at h
  by_contra hn
  rcases lt_or_gt_of_ne (fun hw => hn (weight_inj hw)) with hh | hh
  · exact (ne_of_lt (tri_strict hc hh)) h
  · exact (ne_of_gt (tri_strict hc.symm hh)) h

theorem tri_iso (x z : Bits n) (p : V n ≃ V n) (hc : ∀ a, (p a).1 = a.1)
    (he : HyperPadding.rename p (tri x) = tri z) : x = z := by
  have hp : p = Equiv.refl _ := by
    ext a : 1
    have h := HyperPadding.degree_rename p (tri x) (p a)
    rw [he,Equiv.symm_apply_apply] at h
    exact distinct_within x (hc a) ((tri_degree x z _).trans h)
  subst p
  apply tri_inj
  have heq : HyperPadding.renameEdge (Equiv.refl (V n)) = id := by
    funext e
    ext a
    simp [HyperPadding.mem_renameEdge]
  rw [HyperPadding.rename, Finset.map_eq_image] at he
  change (tri x).image (HyperPadding.renameEdge (Equiv.refl _)) = tri z at he
  rwa [heq,image_id] at he

end HyperCycles
