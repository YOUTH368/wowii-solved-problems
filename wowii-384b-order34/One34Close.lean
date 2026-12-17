import One34Geometry
import High36Weighted

namespace Wowii384b.Marking
open Finset

def one34P (m : Caps39) : ℕ := 34-(caps39Alive m).card

def one34K (p : ℕ) : ℕ := if p=33 then 20 else alwaysK p

def one34Fast (m : Caps39) : ℕ :=
  let p := one34P m
  let k := one34K p
  (∑ i : Fin 34, if i.val ∈ high36Slots true m then 0
    else fastNominal p (high36Degree true m i.val) k) +
  (∑ j ∈ caps39Alive m, fastAlwaysCenter p (j.val+3) k) +
  ((fastCapOne p 3 k-fastNominal p 3 k)+caps39High m*capMinGain p k)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem one34Fast_score : ∀ m : Caps39, caps39Code m≠63 →
    (fastChoose (one34P m) (one34K (one34P m)))*17 < one34Fast m := by decide +kernel

theorem one34_score (m : Caps39) (hm : caps39Code m≠63) :
    let p := one34P m
    let k := one34K p
    p.choose k*17 <
      (∑ i : Fin 34, if i.val ∈ high36Slots true m then 0
        else nominalNumerator p (high36Degree true m i.val) k) +
      (∑ j ∈ caps39Alive m, alwaysCenterNumerator p (j.val+3) k) +
      ((oneFixedNumerator p 3 k-nominalNumerator p 3 k)+caps39High m*capMinGain p k) := by
  simpa only [one34Fast,fastChoose_eq,fastNominal_eq,fastAlwaysCenter_eq,fastCapOne_eq] using one34Fast_score m hm

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem One34Data.omission {G : SimpleGraph V} (r : One34Data G)
    (hshape : CanonicalShape G) (hh : (highVertices G).card=34) (hm : caps39Code r.mask≠63) :
    ∃ T : Finset V, CanOmit G T ∧ 18 ≤ T.card := by
  classical
  let H := highVertices G
  let N := cutNbrs G
  let I := caps39Alive r.mask
  let C := I.image r.center
  let P := H\C
  let p := one34P r.mask
  let k := one34K p
  let d (w : V) := if hw : w∈H then high36Degree true r.mask (r.e.symm ⟨w,hw⟩).val else 0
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
    apply high36_slot_injective true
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
      d w=high36Degree true r.mask (r.e.symm ⟨w,hw⟩).val := dif_pos hw
  have hD (w : V) (hw : w∈P) :
      3≤d w ∧ d w≤9 ∧ d w≤(N w).card := by
    have hw' : w∈H := (mem_sdiff.mp hw).1
    rw [hDEq w hw']
    let i := r.e.symm ⟨w,hw'⟩
    have hB := high36_degree_bounds true r.mask ⟨i.val,i.isLt.trans (by decide : 34<36)⟩
    exact ⟨hB.1,hB.2,
      by simpa only [Equiv.apply_symm_apply] using r.d (r.e.symm ⟨w,hw'⟩)⟩
  have hAt (i : Fin 34) : (r.e i).val∈C ↔ i.val∈high36Slots true r.mask := by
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
      ∑ i : Fin 34, if i.val∈high36Slots true r.mask then 0
        else nominalNumerator p (high36Degree true r.mask i.val) k := by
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
  let w0 := (r.e 0).val
  have hwH : w0∈H := (r.e 0).prop
  have hw0 : w0∈P ∧ d w0=3 ∧ ∃ a∈N w0, a∉P := by
    have hwNC : w0∉C := by
      intro hm
      have hm' := (hAt 0).mp hm
      obtain ⟨j,_,he⟩ := mem_image.mp hm'
      have hx := (high36_slot_info true j).2.1
      rw [he] at hx
      have hy := Nat.choose_le_choose 2 (show 3≤j.val+3 by omega)
      simp only [high36Count,if_true,Fin.val_zero,Nat.zero_add] at hx
      have hz : (3 : ℕ).choose 2=3 := by decide
      omega
    have hDeg : d w0=3 := by
      rw [hDEq w0 hwH]
      change high36Degree true r.mask (r.e.symm (r.e 0)).val=3
      rw [Equiv.symm_apply_apply]
      simp [high36Degree,high36Count,rankDegree]
    obtain ⟨a,ha,han⟩ := high_count_one_has_fixed_low G hshape hwH (r.lowOne)
    exact ⟨mem_sdiff.mpr ⟨hwH,hwNC⟩,hDeg,a,han,fun hp => ha (mem_sdiff.mp hp).1⟩
  obtain ⟨S,hSP,hSc,hSA,hSep⟩ : ∃ S : Finset V, S ⊆ P ∧ S.card=caps39High r.mask ∧
      (∀ w∈S, ∃ a∈N w, a∉P) ∧ w0∉S := by
    rcases caps39_largest_center r.mask with h0 | ⟨j,hj,he⟩
    · exact ⟨∅,empty_subset _,card_empty.trans h0.symm,by simp,by simp⟩
    · have hC : r.center j∈C := mem_image.mpr ⟨j,hj,rfl⟩
      have hJ := r.cap j hj
      refine ⟨N (r.center j),hCN _ hC,hJ.1.trans he.symm,?_,?_⟩
      · intro w hw
        exact ⟨r.center j,mem_cutNbrs.mpr (mem_cutNbrs.mp hw).symm,fun he => (mem_sdiff.mp he).2 hC⟩
      · intro hw
        have hL := clique_triangle_lower G _ w0 (mem_insert_of_mem hw) hJ.2.1
        rw [card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.mp h)), hJ.1,
          show j.val+3+1-1=j.val+3 by omega,r.lowOne] at hL
        have hy := Nat.choose_le_choose 2 (show 3≤j.val+3 by omega)
        have hz : (3 : ℕ).choose 2=3 := by decide
        omega
  let g := capMinGain p k
  let x := oneFixedNumerator p 3 k - nominalNumerator p 3 k
  let X w := (if w=w0 then x else 0)+(if w∈S then g else 0)
  have hXGain (w : V) (hw : w∈P) :
      X w≤oneFixedNumerator p (d w) k-nominalNumerator p (d w) k := by
    by_cases he : w=w0
    · subst w
      simp only [X,if_true,hSep,if_false,Nat.add_zero,hw0.2.1,x]
      exact le_rfl
    · by_cases hS : w∈S
      · simp only [X,if_neg he,hS,if_true,Nat.zero_add,g]
        exact capMinGain_le _ _ _ (hD w hw).1 (hD w hw).2.1
      · simp [X,he,hS]
  have hXfixed (w : V) (_ : w∈P) (hx : 0<X w) : ∃ a∈N w,a∉P := by
    by_cases he : w=w0
    · exact he.symm ▸ hw0.2.2
    · by_cases hS : w∈S
      · exact hSA _ hS
      · simp [X,he,hS] at hx
  have hXS : (∑ w ∈ P,X w)=x+caps39High r.mask*g := by
    simp only [X,sum_add_distrib]
    congr 1
    · rw [sum_eq_single w0]
      · simp
      · intro w _ hw
        simp [hw]
      · intro hn
        exact (hn hw0.1).elim
    · rw [← Finset.sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hSP]
      simp [hSc]
  have hScore := one34_score r.mask hm
  dsimp only at hScore
  have hS' : p.choose k*17 <
      ((∑ w ∈ P, nominalNumerator p (d w) k) +
        ∑ w ∈ C, alwaysCenterNumerator p (N w).card k)+∑ w ∈ P,X w := by
    rw [hHighSum,hCSum,hXS]
    exact hScore
  have hMargD (w : V) (hw : w∈P) : 1≤d w ∧ d w≤P.card-1 ∧ d w≤(N w).card := by
    have h := hD w hw
    omega
  obtain ⟨T,hT,hn⟩ := weighted_high_omission G P C d X k 17 hPC hMargD
    (by simpa only [hP] using hXGain) hXfixed hCN hLink (by simpa only [hP] using hS')
  exact ⟨T,hT,hn⟩

theorem order35_high34_count_one_structure (G : SimpleGraph V)
    (hshape : CanonicalShape G) (hn : Fintype.card V=35) (ht : (countSet G).card=35)
    (hh : (highVertices G).card=34) (hExists : ∃ w∈highVertices G, triangleCount G w=1)
    (hFail : Fails G) : ∃ r : One34Data G, caps39Code r.mask=63 := by
  classical
  have hI : (Finset.univ.image (triangleCount G)).card=(Finset.univ : Finset V).card := by
    rw [card_univ,hn]
    exact ht
  have hi : Function.Injective (triangleCount G) :=
    fun _ _ h => Finset.injOn_of_card_image_eq hI (mem_univ _) (mem_univ _) h
  obtain ⟨r⟩ := exists_one34_data G hh (fun _ hw => high_pos_of_canonical G hshape hw) hExists hi.injOn
  refine ⟨r,?_⟩
  by_contra h
  obtain ⟨T,hT,hs⟩ := r.omission hshape hh h
  exact hFail ⟨T,hT,by simpa only [ht] using hs⟩

#print axioms order35_high34_count_one_structure
end Wowii384b.Kernel
