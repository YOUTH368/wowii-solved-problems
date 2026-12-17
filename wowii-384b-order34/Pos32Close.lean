import Pos32Geometry
import Pos34Close
import High36Weighted

namespace Wowii384b.Marking
open Finset

def pos32P (m : Caps39) : ℕ := 32-(caps39Alive m).card

def pos32Fast (m : Caps39) : ℕ :=
  let p := pos32P m
  let k := alwaysK p
  (∑ i : Fin 32, if i.val ∈ high36Slots false m then 0
    else fastNominal p (high36Degree false m i.val) k) +
  (∑ j ∈ caps39Alive m, fastAlwaysCenter p (j.val+3) k)+fastChoose (p-2) k

set_option maxRecDepth 17000 in
set_option maxHeartbeats 0 in
theorem pos32Fast_score :
    ∀ (m : Caps39),
      (fastChoose (pos32P m) (alwaysK (pos32P m))) * 16 < pos32Fast m := by decide +kernel

theorem pos32_score (m : Caps39) :
    let p := pos32P m
    let k := alwaysK p
    p.choose k * 16 <
      (∑ i : Fin 32, if i.val ∈ high36Slots false m then 0
        else nominalNumerator p (high36Degree false m i.val) k) +
      (∑ j ∈ caps39Alive m, alwaysCenterNumerator p (j.val+3) k)+(p-2).choose k := by
  simpa only [pos32Fast,fastChoose_eq,fastNominal_eq,fastAlwaysCenter_eq] using pos32Fast_score m
end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem Pos32Data.omission {G : SimpleGraph V} (r : Pos32Data G)
    (hh : (highVertices G).card=32) (x : V) (hx : x∉highVertices G) (hx2 : (cutNbrs G x).card=2) :
    ∃ T : Finset V, CanOmit G T ∧ 17 ≤ T.card := by
  classical
  let H := highVertices G
  let N := cutNbrs G
  let I := caps39Alive r.mask
  let C := I.image r.center
  let P := H\C
  let p := pos32P r.mask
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
  have hPbig : 26≤p := by
    have hi := card_le_univ I
    rw [Fintype.card_fin] at hi
    change 26≤32-I.card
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
  have hAt (i : Fin 32) : (r.e i).val∈C ↔ i.val∈high36Slots false r.mask := by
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
      ∑ i : Fin 32, if i.val∈high36Slots false r.mask then 0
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
  have hScore := pos32_score r.mask
  let L : Finset V := {x}
  have hxP : x∉P := fun h => hx (mem_sdiff.mp h).1
  have hxC : x∉C := fun h => hx (hCenterHigh h)
  have hPCx : Disjoint P (L∪∅) := by simpa [L] using hxP
  have hCCx : Disjoint C (L∪∅) := by simpa [L] using hxC
  have hxNC : Disjoint (N x) C := Finset.disjoint_left.mpr (by
    intro y hy hyC
    exact hx (mem_sdiff.mp (hCN y hyC (mem_cutNbrs.mpr (mem_cutNbrs.mp hy).symm))).1)
  have hS' : P.card.choose k*16 <
      (∑ w ∈ P, nominalNumerator P.card (d w) k) +
        (∑ w ∈ C, alwaysCenterNumerator P.card (N w).card k) +
          (L.card*(P.card-2).choose k+(∅ : Finset V).card*(P.card-1).choose k)+(∅ : Finset V).card*0 := by
    rw [hP,hHighSum,hCSum]
    simpa [L,p,k] using hScore
  have hMargD (w : V) (hw : w∈P) : 1≤d w ∧ d w≤P.card-1 ∧ d w≤(N w).card := by
    have h := hD w hw
    omega
  obtain ⟨K,hK,hO⟩ := always_exists_of_score P C L ∅ ∅ N d k 16 0 hPC hPCx hCCx
    (by simp) (by simp) (fun _ _ he => G.irrefl (mem_cutNbrs.mp he))
    (fun w hw => (hMargD w hw).2.2) (fun w hw => (hMargD w hw).1)
    (fun w hw => (hMargD w hw).2.1) (by simp) (by simp) hCN hLink
    (by
      intro w hw
      have he : w=x := by simpa [L] using hw
      subst w
      exact ⟨hxNC,hx2.ge⟩)
    (by intro w hw; have he : w=x := mem_singleton.mp hw; subst w
        exact (card_le_card inter_subset_right).trans hx2.le)
    (by simp) hS'
  refine ⟨alwaysOmit N (L∪∅) C K,?_,hO⟩
  intro w hw
  obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := withCapOmissions_sound N (L∪∅) C (K∪C)
    (fun _ _ e => mem_cutNbrs.mpr (mem_cutNbrs.mp e).symm)
    (by intro a ha b hb
        have ea : a=x := by simpa [L] using ha
        have eb : b=x := by simpa [L] using hb
        subst a; subst b
        exact fun h => G.irrefl (mem_cutNbrs.mp h)) w hw
  exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.mp ha,mem_cutNbrs.mp hb⟩

theorem order35_all_positive_high32 (G : SimpleGraph V)
    (hn : Fintype.card V=35) (hPos : ∀ w, 0<triangleCount G w) (ht : (countSet G).card=33) (hh : (highVertices G).card=32) :
    ∃ T : Finset V, CanOmit G T ∧ 17≤T.card := by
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
  have hIupper : I.card≤32 := card_image_le.trans_eq hh
  rw [ht] at hB
  have h1 : 1∉I := by
    intro h
    rw [insert_eq_of_mem h] at hB
    omega
  have hIE : I.card=H.card := by
    rw [card_insert_of_notMem h1] at hB
    rw [show H.card=32 from hh]
    omega
  have hLarge (w : V) (hw : w∈H) : 2≤triangleCount G w := by
    have hnon : triangleCount G w≠1 := fun h => h1 (mem_image.mpr ⟨w,hw,h⟩)
    have hp := hPos w
    omega
  obtain ⟨r⟩ := exists_pos32_data G hh hLarge (injOn_of_card_image_eq hIE)
  obtain ⟨x,hx⟩ : ∃ x : V, x∉H := by
    by_contra h
    have hU : (Finset.univ : Finset V)⊆H := fun v _ => Classical.byContradiction (fun hv => h ⟨v,hv⟩)
    have hc := card_le_card hU
    rw [card_univ,hn,show H.card=32 from hh] at hc
    omega
  have hx2 : (cutNbrs G x).card=2 := by
    have hp := pos_triangle_degree_ge_two G x (hPos x)
    have h' : ¬3≤(cutNbrs G x).card := fun h => hx (mem_highVertices.mpr h)
    omega
  exact r.omission hh x hx hx2

#print axioms order35_all_positive_high32
theorem order35_high34_counts_ge_two (G : SimpleGraph V)
    (hn : Fintype.card V=35) (ht : (countSet G).card=35)
    (hh : (highVertices G).card=34) (hLarge : ∀ v∈highVertices G, 2≤triangleCount G v) :
    ∃ T : Finset V, CanOmit G T ∧ 18≤T.card := by
  classical
  have htimg : (Finset.univ.image (triangleCount G)).card = (Finset.univ : Finset V).card := by
    rw [card_univ,hn]
    exact ht
  have hi : Function.Injective (triangleCount G) := fun _ _ h =>
    Finset.injOn_of_card_image_eq htimg (mem_univ _) (mem_univ _) h
  obtain ⟨r⟩ := exists_pos34_data G hh hLarge hi.injOn
  exact r.omission hh

#print axioms order35_high34_counts_ge_two
end Wowii384b.Kernel
