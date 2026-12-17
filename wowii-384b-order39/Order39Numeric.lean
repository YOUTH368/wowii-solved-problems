import Anchor41

namespace Wowii384b.Marking
open Finset

def order40K (t h : ℕ) : ℕ :=
  if t = 33 then h/2+1 else if t = 35 then 19 else if t = 37 then h/2+4 else h/2

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem order40CapFastTable :
    ∀ (t : Fin 39) (extra : Bool) (c : Fin 9), 7 ≤ t.val → t.val % 2 = 1 →
      (c.val = 0 ∨ 3 ≤ c.val) →
      let h := baselineH t.val extra
      let k := order40K t.val h
      h-1 ≤ 2*k ∧
      fastChoose h k * (((t.val+1)/2)-1) <
        ((List.range h).map (fun i => fastNominal h (capNominalDegree t.val c.val i) k)).sum +
        (39-h)*fastChoose (h-2) k + c.val*capMinGain h k := by
  decide +kernel

theorem order40Cap_score (t h c : ℕ)
    (ht7 : 7 ≤ t) (ht39 : t < 39) (hOdd : t % 2 = 1)
    (hh : h = t-2 ∨ h = t-1) (hc8 : c < 9) (hc3 : c = 0 ∨ 3 ≤ c) :
    h-1 ≤ 2*(order40K t h) ∧
      h.choose (order40K t h)*(((t+1)/2)-1) <
        (∑ i : Fin h, nominalNumerator h (capNominalDegree t c i.val) (order40K t h)) +
        (39-h)*(h-2).choose (order40K t h) + c*capMinGain h (order40K t h) := by
  let k := order40K t h
  have eqSum :
    ((List.range h).map (fun i => nominalNumerator h (capNominalDegree t c i) k)).sum =
      ∑ i : Fin h, nominalNumerator h (capNominalDegree t c i.val) k := by
    rw [← Finset.sum_range (fun i : ℕ => nominalNumerator h (capNominalDegree t c i) k)]
    let f := fun i => nominalNumerator h (capNominalDegree t c i) k
    change ((List.range h).map f).sum = ∑ i ∈ Finset.range h, f i
    generalize h = n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,← ih,List.sum_range_succ]
  have haux (b : Bool) (he : baselineH t b = h) :
    h-1 ≤ 2*k ∧ h.choose k*(((t+1)/2)-1) <
      (∑ i : Fin h, nominalNumerator h (capNominalDegree t c i.val) k) +
        (39-h)*(h-2).choose k + c*capMinGain h k := by
    have q := order40CapFastTable ⟨t,ht39⟩ b ⟨c,hc8⟩ ht7 hOdd hc3
    dsimp only at q
    simpa only [he,fastChoose_eq,fastNominal_eq,eqSum,k] using q
  exact hh.elim (fun h => haux false (by simp [baselineH,h]))
    (fun h => haux true (by unfold baselineH; simp only [if_true]; omega))


#print axioms order40CapFastTable
end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem canonical_omission_order40_small_diversity (G : SimpleGraph V)
    (hc : G.Connected) (hshape : CanonicalShape G) (hn : Fintype.card V = 40)
    (htL : (countSet G).card < 39) (hOdd : Odd (countSet G).card) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let P := highVertices G
  let t := (countSet G).card
  have hmod : t%2=1 := by
    obtain ⟨k,hk⟩ := hOdd
    change t = 2*k+1 at hk
    omega
  have ht : t < 39 := htL
  by_cases hBig : t ≤ P.card
  · exact omission_of_high_enough G hBig
  have hge : t-2 ≤ P.card := highVertices_card_ge_countSet_sub_two G
  obtain ⟨L1,L2,hd,hPL,hInd,hLow,hs,hpair,hCover⟩ :=
    exists_low_cover_of_canonical G hc (by omega) hshape
  let L := L1 ∪ L2
  have hSym : ∀ a b, a ∈ cutNbrs G b → b ∈ cutNbrs G a :=
    fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm
  by_cases hSmall : t ≤ 6
  · have hLc : L.card = L1.card+L2.card := card_union_of_disjoint hd
    have hL : (t+1)/2 ≤ L.card := by
      have hp : Fintype.card V - P.card - 1 ≤ L1.card + 2*L2.card := hCover
      omega
    have he : augmentOmit (cutNbrs G) L ∅ = L := by
      ext x
      simp only [augmentOmit,omitMarked,filter_empty,empty_union,omitLow,mem_filter,
        disjoint_empty_right,true_and]
      exact ⟨fun h => h.1,fun hx => ⟨hx,hLow x hx⟩⟩
    refine ⟨L,?_,hL⟩
    intro v hv
    obtain ⟨a,b,ha,hb,hab,haL,hbL⟩ := augmentOmit_sound (cutNbrs G) L ∅
      hSym hInd v (he.symm ▸ hv)
    rw [he] at haL hbL
    exact ⟨a,b,haL,hbL,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩
  obtain ⟨e,c,C,S,hc8,hc3,hSc,hSP,hSponsor,hDeg⟩ := exists_ranked_cap_anchor G (by omega)
  let k := order40K t P.card
  let g := capMinGain P.card k
  let d := capNominalDegree t c
  have hh : P.card = t-2 ∨ P.card = t-1 := by omega
  have hsc := order40Cap_score t P.card c (by omega) ht hmod hh hc8 hc3
  have hdB (i : Fin P.card) : 3 ≤ d i.val ∧ d i.val ≤ min 9 (P.card-1) :=
    capOrder42DegreeRange t P.card i.val c (by omega) (by omega) hge
  have hnSub : Fintype.card V - P.card - 1 = 39 - P.card := by omega
  obtain ⟨K,_,hK⟩ := exists_cap_omission_of_profile_score P L1 L2 C S (cutNbrs G) t
    (Fintype.card V) k g e d (by omega) hsc.1
    (by simpa only [hnSub,hSc,d,g,k] using hsc.2) hPL hd
    (fun _ _ h => G.irrefl (mem_cutNbrs.1 h)) hDeg
    (fun i => ⟨by have := (hdB i).1; omega,(hdB i).2.trans (min_le_right _ _)⟩)
    (fun i => capMinGain_le _ _ _ (hdB i).1 ((hdB i).2.trans (min_le_left _ _)))
    hLow hs hpair hCover hSP hSponsor
  refine ⟨withCapOmissions (cutNbrs G) L C K, ?_,hK⟩
  intro v hv
  obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := withCapOmissions_sound (cutNbrs G) L C K hSym hInd v hv
  exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩


#print axioms canonical_omission_order40_small_diversity
end Wowii384b.Kernel

namespace Wowii384b.Marking
open Finset
abbrev Mask40 := Caps39

def fortyHigh (extra : Bool) : ℕ := if extra then 38 else 37

def fortyK (extra : Bool) (m : Mask40) : ℕ :=
  if extra ∨ caps39Code m = 0 then 24 else 23

def fortyDegree (m : Mask40) (i : ℕ) : ℕ :=
  if i < 37 then caps39Degree m i else 3

def fortyNeed (extra : Bool) (m : Mask40) : ℕ :=
  if extra then
    match caps39Code m with
    | 0 => 9
    | 32 => 8
    | 48 => 7
    | _ => caps39High m
  else
    match caps39Code m with
    | 0 => 11
    | 8 => 9
    | 16 => 10
    | 32 => 10
    | 36 => 8
    | 40 => 8
    | 48 => 9
    | 56 => 7
    | _ => caps39High m

def fortyFastBase (h k : ℕ) (m : Mask40) : ℕ :=
  ((List.range h).map (fun i => fastNominal h (fortyDegree m i) k)).sum

def fortyBase (h k : ℕ) (m : Mask40) : ℕ :=
  ∑ i : Fin h, nominalNumerator h (fortyDegree m i.val) k

def fortyFastGain (h k s : ℕ) : ℕ :=
  min s 3*(fastCapOne h 10 k - fastNominal h 10 k) +
    (s-3)*(fastCapOne h 9 k - fastNominal h 9 k)

def fortyGain (h k s : ℕ) : ℕ :=
  min s 3*(oneFixedNumerator h 10 k - nominalNumerator h 10 k) +
    (s-3)*(oneFixedNumerator h 9 k - nominalNumerator h 9 k)

theorem fortyFastBase_eq (h k : ℕ) (m : Mask40) : fortyFastBase h k m = fortyBase h k m := by
  simp only [fortyFastBase,fortyBase,fastNominal_eq]
  let f := fun i => nominalNumerator h (fortyDegree m i) k
  rw [← Finset.sum_range f]
  change ((List.range h).map f).sum = ∑ i ∈ Finset.range h, f i
  generalize h = n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,← ih,List.sum_range_succ]

theorem fortyFastGain_eq (h k s : ℕ) : fortyFastGain h k s = fortyGain h k s := by
  simp [fortyFastGain,fortyGain,fastCapOne_eq,fastNominal_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem fortyFastScores :
    ∀ (extra : Bool) (m : Mask40),
      let h := fortyHigh extra
      let k := fortyK extra m
      fastChoose h k*19 <
          fortyFastBase h k m + (39-h)*fastChoose (h-2) k +
            fortyFastGain h k (fortyNeed extra m) ∧
      fastChoose h k*19 <
          fortyFastBase h k m + (if extra then 2*fastChoose (h-2) k else fastChoose (h-1) k) +
            fortyFastGain h k (caps39High m) := by decide +kernel

theorem fortyScores (extra : Bool) (m : Mask40) :
    let h := fortyHigh extra
    let k := fortyK extra m
    h.choose k*19 <
        fortyBase h k m + (39-h)*(h-2).choose k + fortyGain h k (fortyNeed extra m) ∧
    h.choose k*19 <
        fortyBase h k m + (if extra then 2*(h-2).choose k else (h-1).choose k) +
          fortyGain h k (caps39High m) := by
  simpa only [fastChoose_eq,fortyFastBase_eq,fortyFastGain_eq] using fortyFastScores extra m

theorem fortyDegree_bounds (m : Mask40) (i : ℕ) :
    3 ≤ fortyDegree m i ∧ fortyDegree m i ≤ 10 ∧
      (fortyDegree m i = 10 → 34 ≤ i ∧ i < 37) := by
  by_cases hi : i < 37
  · have q := caps39_degree_numeric_bounds m ⟨i,by omega⟩
    rw [fortyDegree,if_pos hi]
    exact ⟨q.1,q.2.1,fun h => ⟨q.2.2 h,hi⟩⟩
  · simp [fortyDegree,hi]

theorem fortyGain_mono (h k : ℕ) : Monotone (fortyGain h k) := by
  intro a b hab
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_min_right _ hab))
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hab _))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem fortyFastLocal :
    ∀ (extra : Bool) (m : Mask40) (d : Fin 11), 3 ≤ d.val →
      let h := fortyHigh extra
      let k := fortyK extra m
      fastNominal h d.val k ≤ fastCapOne h d.val k ∧
      (d.val ≤ 9 → fastCapOne h 9 k-fastNominal h 9 k ≤ fastCapOne h d.val k-fastNominal h d.val k) ∧
      fastCapOne h 10 k-fastNominal h 10 k ≤ fastCapOne h d.val k-fastNominal h d.val k := by
  decide +kernel

theorem fortyLocal (extra : Bool) (m : Mask40) (d : Fin 11) (hd : 3 ≤ d.val) :
    let h := fortyHigh extra
    let k := fortyK extra m
    nominalNumerator h d.val k ≤ oneFixedNumerator h d.val k ∧
    (d.val ≤ 9 → oneFixedNumerator h 9 k-nominalNumerator h 9 k ≤
      oneFixedNumerator h d.val k-nominalNumerator h d.val k) ∧
    oneFixedNumerator h 10 k-nominalNumerator h 10 k ≤
      oneFixedNumerator h d.val k-nominalNumerator h d.val k := by
  simpa only [fastNominal_eq,fastCapOne_eq] using fortyFastLocal extra m d hd

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem fortySeedSizes :
    ∀ m : Mask40,
      (fortyNeed true m ≠ caps39High m →
        3 ≤ (caps39Alive m).card ∧ fortyNeed true m ≤ (caps39Alive m).card+3) ∧
      (fortyNeed false m ≠ caps39High m →
        3 ≤ (caps39Alive m).card ∧ fortyNeed false m ≤ (caps39Alive m).card+5 ∧
        ((caps39Alive m).card=3 → fortyNeed false m ≤ 7)) := by decide +kernel

#print axioms fortyFastScores
#print axioms fortyFastLocal
#print axioms fortySeedSizes
end Wowii384b.Marking
