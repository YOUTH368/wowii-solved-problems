import Pos34Geometry
import High36Weighted

namespace Wowii384b.Marking
open Finset

def pos34P (m : Caps39) : ℕ := 34-(caps39Alive m).card

def pos34Fast (m : Caps39) : ℕ :=
  let p := pos34P m
  let k := alwaysK p
  (∑ i : Fin 34, if i.val ∈ high36Slots false m then 0
    else fastNominal p (high36Degree false m i.val) k) +
  (∑ j ∈ caps39Alive m, fastAlwaysCenter p (j.val+3) k)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 0 in
theorem pos34Fast_score :
    ∀ (m : Caps39),
      (fastChoose (pos34P m) (alwaysK (pos34P m))) * 17 < pos34Fast m := by decide +kernel

theorem pos34_score (m : Caps39) :
    let p := pos34P m
    let k := alwaysK p
    p.choose k * 17 <
      (∑ i : Fin 34, if i.val ∈ high36Slots false m then 0
        else nominalNumerator p (high36Degree false m i.val) k) +
      (∑ j ∈ caps39Alive m, alwaysCenterNumerator p (j.val+3) k) := by
  simpa only [pos34Fast,fastChoose_eq,fastNominal_eq,fastAlwaysCenter_eq] using pos34Fast_score m
end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem Pos34Data.omission {G : SimpleGraph V} (r : Pos34Data G)
    (hh : (highVertices G).card=34) :
    ∃ T : Finset V, CanOmit G T ∧ 18 ≤ T.card := by
  classical
  let H := highVertices G
  let N := cutNbrs G
  let I := caps39Alive r.mask
  let C := I.image r.center
  let P := H\C
  let p := pos34P r.mask
  let k := alwaysK p
  let d (w : V) := if hw : w∈H then high36Degree false r.mask (r.e.symm ⟨w,hw⟩).val else 0
  have hCenterHigh : C ⊆ H := by
    intro w hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    obtain ⟨i,_,hi⟩ := r.index j
    rw [hi]
    exact (r.e i).prop
  have hInd (a : Fin 6) (ha : a∈I) (b : Fin 6) (hb : b∈I) :
      ¬ G.Adj (r.center a) (r.center b) := by
    by_cases he : a=b
    · subst b; exact G.irrefl
    · have h1 := r.cap a ha
      have h2 := r.cap b hb
      exact nonadj_simplicial_centers_of_degree_ne G _ _ h1.2.1 h2.2.1
        (fun h => he (Fin.ext (by rw [h1.1,h2.1] at h; omega)))
  have hCN : ∀ w∈C, N w⊆P := by
    intro w hw v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    refine mem_sdiff.mpr ⟨(r.cap j hj).2.2 hv,?_⟩
    intro hv'
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hv'
    exact hInd j hj l hl (mem_cutNbrs.mp hv)
  have hLink : ∀ w c, c∈C → c∈N w → N c⊆insert w (N w) := by
    intro w c hc hwc
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
    exact cutNbrs_sub_insert_of_simplicial G _ _ (r.cap j hj).2.1
      (mem_cutNbrs.mpr (mem_cutNbrs.mp hwc).symm)
  have hInj : Set.InjOn r.center (I : Set (Fin 6)) := by
    intro j _ l _ h
    obtain ⟨i,hi,he⟩ := r.index j
    obtain ⟨a,ha,hf⟩ := r.index l
    rw [he,hf] at h
    have ha' : i=a := r.e.injective (Subtype.ext h)
    apply high36_slot_injective false
    exact hi.symm.trans (ha' ▸ ha)
  have hP : P.card=p := by
    change (H\C).card=p
    rw [card_sdiff_of_subset hCenterHigh,hh,card_image_of_injOn hInj]
    rfl
  have hPbig : 28≤p := by
    have hi := card_le_univ I
    rw [Fintype.card_fin] at hi
    change 28≤34-I.card
    omega
  have hPC : Disjoint P C := Finset.disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have hDEq (w : V) (hw : w∈H) :
      d w=high36Degree false r.mask (r.e.symm ⟨w,hw⟩).val := dif_pos hw
  have hD (w : V) (hw : w∈P) :
      3≤d w ∧ d w≤9 ∧ d w≤(N w).card := by
    have hw' : w∈H := (mem_sdiff.mp hw).1
    rw [hDEq w hw']
    exact ⟨(high36_degree_bounds false r.mask ⟨(r.e.symm ⟨w,hw'⟩).val,by have := (r.e.symm ⟨w,hw'⟩).isLt; omega⟩).1,
      (high36_degree_bounds false r.mask ⟨(r.e.symm ⟨w,hw'⟩).val,by have := (r.e.symm ⟨w,hw'⟩).isLt; omega⟩).2,
      by simpa only [Equiv.apply_symm_apply] using r.d (r.e.symm ⟨w,hw'⟩)⟩
  have hAt (i : Fin 34) : (r.e i).val∈C ↔ i.val∈high36Slots false r.mask := by
    constructor
    · intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      obtain ⟨a,ha,hf⟩ := r.index j
      rw [hf] at he
      have hEq : a=i := r.e.injective (Subtype.ext he)
      exact mem_image.mpr ⟨j,hj,ha.symm.trans (congrArg Fin.val hEq)⟩
    · intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      obtain ⟨a,ha,hf⟩ := r.index j
      have hEq : a=i := Fin.ext (ha.trans he)
      exact mem_image.mpr ⟨j,hj,hf.trans (congrArg (fun i => (r.e i).val) hEq)⟩
  have hHighSum : ∑ w ∈ P,nominalNumerator p (d w) k =
      ∑ i : Fin 34, if i.val∈high36Slots false r.mask then 0
        else nominalNumerator p (high36Degree false r.mask i.val) k := by
    let F (w : V) := if w∈C then 0 else nominalNumerator p (d w) k
    have he : P=H.filter (fun w => w∉C) := by ext w; simp [P]
    rw [he,sum_filter]
    have hF (w : V) : (if w∉C then nominalNumerator p (d w) k else 0)=F w := by
      by_cases h : w∈C <;> simp [F,h]
    simp only [hF]
    rw [← Finset.sum_coe_sort]
    apply Fintype.sum_equiv r.e.symm
    intro w
    have hE := congrArg Subtype.val (r.e.apply_symm_apply w)
    have hW := hAt (r.e.symm w)
    rw [hE] at hW
    simp only [F,hW,hDEq w.val w.prop]
  have hCSum : ∑ w ∈ C, alwaysCenterNumerator p (N w).card k =
      ∑ j ∈ I, alwaysCenterNumerator p (j.val+3) k := by
    rw [Finset.sum_image (fun _ hj _ hl h => hInj hj hl h)]
    exact sum_congr rfl (fun j hj => by rw [(r.cap j hj).1])
  have hScore := pos34_score r.mask
  have hS' : p.choose k*17 <
      (∑ w ∈ P, nominalNumerator p (d w) k) +
        ∑ w ∈ C, alwaysCenterNumerator p (N w).card k := by
    rw [hHighSum,hCSum]
    exact hScore
  have hMargD (w : V) (hw : w∈P) : 1≤d w ∧ d w≤P.card-1 ∧ d w≤(N w).card := by
    have h := hD w hw
    omega
  obtain ⟨T,hT,hn⟩ := weighted_high_omission G P C d (fun _=>0) k 17 hPC hMargD
    (by simp) (by simp) hCN hLink (by simpa only [hP,sum_const_zero,Nat.add_zero] using hS')
  exact ⟨T,hT,hn⟩

theorem order36_all_positive_high34 (G : SimpleGraph V)
    (hPos : ∀ w, 0<triangleCount G w) (ht : (countSet G).card=35) (hh : (highVertices G).card=34) :
    ∃ T : Finset V, CanOmit G T ∧ 18≤T.card := by
  classical
  let H := highVertices G
  let I := H.image (triangleCount G)
  have hSub : countSet G ⊆ insert 1 I := by
    intro a ha
    obtain ⟨w,_,rfl⟩ := mem_image.mp ha
    by_cases hH : w∈H
    · exact mem_insert_of_mem (mem_image.mpr ⟨w,hH,rfl⟩)
    · exact mem_insert.mpr (Or.inl (positive_nonhigh_count_one G w (hPos w) hH))
  have hB := card_le_card hSub
  have hIupper : I.card≤34 := card_image_le.trans_eq hh
  rw [ht] at hB
  have h1 : 1∉I := by
    intro h
    rw [insert_eq_of_mem h] at hB
    omega
  have hIE : I.card=H.card := by
    rw [card_insert_of_notMem h1] at hB
    rw [show H.card=34 from hh]
    omega
  have hLarge (w : V) (hw : w∈H) : 2≤triangleCount G w := by
    have hnon : triangleCount G w≠1 := fun h => h1 (mem_image.mpr ⟨w,hw,h⟩)
    have hp := hPos w
    omega
  obtain ⟨r⟩ := exists_pos34_data G hh hLarge (injOn_of_card_image_eq hIE)
  exact r.omission hh

#print axioms order36_all_positive_high34
end Wowii384b.Kernel
