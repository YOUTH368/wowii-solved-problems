import T31Profile
import Max35Partner
import CapSponsorDegree35
import CapSharpRanks34

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

structure T31Cone (G : SimpleGraph V) {extra : Bool} (d : T31Profile G extra) (a : Fin 8) where
  c : V
  high : c∈highVertices G
  rank : a≠0 → ∃ i : Fin (t31H extra), i.val=max35Rank a ∧ c=(d.e i).val
  degree : a≠0 → (cutNbrs G c).card=max35Deg a
  defect : a≠0 → (capMissingPairs G c).card≤max35Defect a

theorem exists_t31_cone {G : SimpleGraph V} {extra : Bool} (d : T31Profile G extra) (a : Fin 8)
    (ha : a.val<7) (h : max35Allowed (nearCapMask d.upper) (h31NearMask d.near) a) : Nonempty (T31Cone G d a) := by
  classical
  unfold max35Allowed at h
  by_cases h0 : a=0
  · subst a
    exact ⟨⟨(d.e ⟨0,by cases extra <;> decide⟩).val,(d.e ⟨0,by cases extra <;> decide⟩).prop,
      fun hn => (hn rfl).elim,fun hn => (hn rfl).elim,fun hn => (hn rfl).elim⟩⟩
  · have h := h.resolve_left h0
    by_cases ht : 3≤a.val
    · have hq : max35Defect a≠0 := by simp [max35Defect,ht]
      obtain ⟨j,hjd,hjr,hji⟩ := h31_near_center_data a ha hq
      rw [if_pos ht] at h
      have hJ : d.near j=false := by
        let j' : Fin 7 := ⟨j.val,j.isLt.trans (by decide)⟩
        have he : j'=⟨max35Deg a-3,by
          have hd : ∀ a : Fin 8, max35Deg a ≤ 8 := by decide
          have := hd a
          omega⟩ := Fin.ext hji
        rw [←he] at h
        simpa only [h31NearMask,dif_pos (show j'.val<5 from j.isLt)] using h
      obtain ⟨i,hi,hic,hq⟩ := d.nearCenter j hJ
      exact ⟨⟨(d.e i).val,(d.e i).prop,fun _=>⟨i,hi.trans hjr,rfl⟩,fun _=>hic.trans hjd,
        fun _=>by simpa only [max35Defect,if_pos ht] using hq⟩⟩
    · have hq : max35Defect a=0 := by simp [max35Defect,ht]
      obtain ⟨j,hjd,hjr,hji⟩ := max35_center_true_info a h0 hq
      rw [if_neg ht] at h
      have hJ : (nearCapMask d.upper) j=false := by
        have he : j=⟨max35Deg a-3,by
          have hd : ∀ a : Fin 8, max35Deg a ≤ 8 := by decide
          have := hd a
          omega⟩ :=
          Fin.ext hji
        rwa [he]
      obtain ⟨i,hi,hic,hq'⟩ := d.trueCenter j hJ
      exact ⟨⟨(d.e i).val,(d.e i).prop,fun _=>⟨i,hi.trans hjr,rfl⟩,fun _=>hic.trans hjd,
        fun _=>le_of_eq (hq'.trans hq.symm)⟩⟩

namespace T31Cone
variable {G : SimpleGraph V} {extra : Bool} {d : T31Profile G extra} {a : Fin 8}

noncomputable def marks (u : T31Cone G d a) : Finset V := if a=0 then ∅ else {u.c}

noncomputable def good (u : T31Cone G d a) : Finset V :=
  if a=0 then ∅ else cutNbrs G u.c\capBadVertices G u.c

noncomputable def bad (u : T31Cone G d a) : Finset V :=
  if a=0 then ∅ else capBadVertices G u.c

noncomputable def status (u : T31Cone G d a) (w : V) : Fin 3 :=
  if w∈u.good then 1 else if w∈u.bad then 2 else 0

theorem mark_high (u : T31Cone G d a) : u.marks⊆highVertices G := by
  by_cases h0 : a=0 <;> simp [marks,h0,u.high]

theorem adjacent_high (u : T31Cone G d a) (h0 : a≠0) :
    cutNbrs G u.c⊆highVertices G := by
  intro w hw
  have hD := capNeighbor_degree G u.c w hw
  rw [u.degree h0] at hD
  have hQ := u.defect h0
  have hAll : ∀ j : Fin 8, j≠0 → 3≤max35Deg j-max35Defect j := by decide +kernel
  have h := hAll a h0
  exact mem_highVertices.mpr (by omega)

theorem marks_rank (u : T31Cone G d a) (i : Fin (t31H extra)) :
    (d.e i).val∈u.marks ↔ i.val=max35Rank a := by
  by_cases h0 : a=0
  · subst a
    have hmax : t31H extra≤30 := by cases extra <;> decide
    have hn : i.val≠max35Rank 0 := by have := i.isLt; change i.val≠100; omega
    simp [marks,hn]
  · obtain ⟨j,hj,he⟩ := u.rank h0
    simp only [marks,if_neg h0,mem_singleton,he,←hj]
    exact ⟨fun h => congrArg Fin.val (d.e.injective (Subtype.ext h)),
      fun h => congrArg (fun i => (d.e i).val) (Fin.ext h)⟩

theorem good_bound (u : T31Cone G d a) :
    max35Deg a-2*max35Defect a≤u.good.card := by
  by_cases h0 : a=0
  · subst a
    simp [good,max35Deg,max35Defect]
  · rw [good,if_neg h0,card_sdiff_of_subset (capBadVertices_subset G _),u.degree h0]
    exact Nat.sub_le_sub_left ((capBadVertices_card_le G _).trans (Nat.mul_le_mul_left _ (u.defect h0))) _

theorem bad_bound (u : T31Cone G d a) : u.bad.card≤2*max35Defect a := by
  by_cases h0 : a=0
  · simp [bad,h0]
  · rw [bad,if_neg h0]
    exact (capBadVertices_card_le G _).trans (Nat.mul_le_mul_left _ (u.defect h0))

theorem good_degree (u : T31Cone G d a) (w : V) (hw : w∈u.good) :
    max35Deg a≤(cutNbrs G w).card := by
  by_cases h0 : a=0
  · simp [good,h0] at hw
  · rw [good,if_neg h0] at hw
    exact (u.degree h0).symm ▸ capGoodNeighbor_degree G u.c w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2

theorem bad_degree (u : T31Cone G d a) (w : V) (hw : w∈u.bad) :
    max35Deg a-max35Defect a≤(cutNbrs G w).card := by
  by_cases h0 : a=0
  · simp [bad,h0] at hw
  · rw [bad,if_neg h0] at hw
    have h := capNeighbor_degree G u.c w (capBadVertices_subset G _ hw)
    rw [u.degree h0] at h
    exact (Nat.sub_le_sub_left (u.defect h0) _).trans h

theorem good_iff (u : T31Cone G d a) (w : V) : u.status w=1 ↔ w∈u.good := by
  by_cases hG : w∈u.good
  · simp [status,hG]
  · by_cases hB : w∈u.bad <;> simp [status,hG,hB]

theorem good_bad_disjoint (u : T31Cone G d a) : Disjoint u.good u.bad := by
  by_cases h0 : a=0
  · simp [good,h0]
  · simp only [good,bad,if_neg h0]
    exact Finset.disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h).2 h')

theorem bad_iff (u : T31Cone G d a) (w : V) : u.status w=2 ↔ w∈u.bad := by
  by_cases hG : w∈u.good
  · have hn : w∉u.bad := fun h => (Finset.disjoint_left.mp u.good_bad_disjoint) hG h
    simp [status,hG,hn]
  · by_cases hB : w∈u.bad <;> simp [status,hG,hB]

theorem status_allowed (u : T31Cone G d a) (i : Fin (t31H extra)) :
    h31Status a i.val (u.status (d.e i).val)=true := by
  let w := (d.e i).val
  change h31Status a i.val (u.status w)=true
  by_cases h0 : a=0
  · simp [h31Status,status,bad,good,h0]
  · obtain ⟨j,hj,he⟩ := u.rank h0
    have hq := u.defect h0
    have hJR : j.val<29 := by
      have hAll : ∀ a : Fin 8, a≠0 → max35Rank a<29 := by decide +kernel
      rw [hj]
      exact hAll a h0
    by_cases hG : w∈u.good
    · rw [(u.good_iff w).mpr hG]
      rw [good,if_neg h0] at hG
      have hwN : w∈cutNbrs G (d.e j).val := he ▸ (mem_sdiff.mp hG).1
      have hwB : w∉capBadVertices G (d.e j).val := he ▸ (mem_sdiff.mp hG).2
      have hL := capGoodNeighbor_count_ge_center G (d.e j).val w hwN hwB
      have h' : max35Rank a < i.val := by
        rw [←hj]
        rcases lt_trichotomy j i with h | h | h
        · exact Fin.lt_def.mp h
        · subst j
          exact (G.irrefl (mem_cutNbrs.mp hwN)).elim
        · exact (not_lt_of_ge hL (d.sorted i j h hJR)).elim
      simp [h31Status,h0,h']
    · by_cases hB : w∈u.bad
      · rw [(u.bad_iff w).mpr hB]
        rw [bad,if_neg h0] at hB
        have h1 : max35Defect a=1 := by
          obtain ⟨B,hB',_⟩ := mem_biUnion.mp hB
          have hP := card_pos.mpr ⟨B,hB'⟩
          have h01 : ∀ a : Fin 8, max35Defect a≤1 := by decide
          have := h01 a
          omega
        have hDeg : 2≤(cutNbrs G (d.e j).val).card := by
          rw [←he,u.degree h0]
          have hAll : ∀ a : Fin 8, a≠0 → 2≤max35Deg a := by decide +kernel
          exact hAll a h0
        have h : max35Rank a - (max35Deg a-2) ≤ i.val := by
          by_cases hI : i.val<29
          · have hH : 29≤t31H extra := by cases extra <;> decide
            let e' (k : Fin 29) : V := (d.e ⟨k.val,k.isLt.trans_le hH⟩).val
            have hMono : StrictMono (fun k=>triangleCount G (e' k)) := by
              intro x y h
              exact d.sorted ⟨x.val,x.isLt.trans_le hH⟩ ⟨y.val,y.isLt.trans_le hH⟩
                (Fin.lt_def.mpr (Fin.lt_def.mp h)) y.isLt
            let j' : Fin 29 := ⟨j.val,hJR⟩
            let i' : Fin 29 := ⟨i.val,hI⟩
            have hjE : e' j'=(d.e j).val := congrArg (fun k => (d.e k).val) (Fin.ext rfl)
            have hiE : e' i'=(d.e i).val := congrArg (fun k => (d.e k).val) (Fin.ext rfl)
            have hh := oneDefect_bad_rank_lower G e' hMono j' i'
              (by rw [hjE,←he]; simpa only [h1] using hq)
              (by rw [hjE,hiE,←he]; exact hB) (by rw [hjE]; exact hDeg)
            change j.val-((cutNbrs G (e' j')).card-2) ≤ i.val at hh
            rwa [hjE,←he,u.degree h0,hj] at hh
          · omega
        simp [h31Status,h0,h1,h]
      · have hS : u.status w=0 := by simp [status,hG,hB]
        rw [hS]
        rfl

theorem active_good_neighbor (u : T31Cone G d a) (w : V) (hw : w∈u.good) :
    a≠0 ∧ w∈cutNbrs G u.c ∧ w∉capBadVertices G u.c := by
  by_cases ha : a=0
  · simp [good,ha] at hw
  · rw [good,if_neg ha] at hw
    exact ⟨ha,(mem_sdiff.mp hw).1,(mem_sdiff.mp hw).2⟩

theorem active_bad_neighbor (u : T31Cone G d a) (w : V) (hw : w∈u.bad) :
    a≠0 ∧ w∈cutNbrs G u.c ∧ w∈capBadVertices G u.c := by
  by_cases ha : a=0
  · simp [bad,ha] at hw
  · rw [bad,if_neg ha] at hw
    exact ⟨ha,capBadVertices_subset G _ hw,hw⟩

theorem status_nbr_iff (u : T31Cone G d a) (w : V) :
    u.status w≠0 ↔ a≠0 ∧ w∈cutNbrs G u.c := by
  by_cases h0 : a=0
  · simp [status,good,bad,h0]
  · by_cases h : w∈u.good
    · simp [status,h0,h,(u.active_good_neighbor w h).2.1]
    · by_cases hb : w∈u.bad
      · simp [status,h0,h,hb,(u.active_bad_neighbor w hb).2.1]
      · have hN : w∉cutNbrs G u.c := by
          intro hN
          by_cases he : w∈capBadVertices G u.c
          · exact hb (by simp [bad,h0,he])
          · exact h (by simp [good,h0,hN,he])
        simp [status,h0,h,hb,hN]

theorem role_degree (u : T31Cone G d a) (w : V)
    (hTrue : a=0 ∨ max35Defect a≠0 ∨ extra=false)
    (hInject : extra=false → Set.InjOn (triangleCount G) (highVertices G:Set V)) :
    max35RoleDeg a (u.status w)≤(cutNbrs G w).card := by
  unfold max35RoleDeg
  split
  · rename_i hs
    have hw := (u.good_iff _).mp hs
    have hN := u.active_good_neighbor w hw
    have hBase := u.good_degree w hw
    by_cases hq : max35Defect a=0
    · have hZ := (hTrue.resolve_left hN.1).resolve_left (not_not_intro hq)
      have hInj := hInject hZ
      rw [hq,Nat.sub_zero]
      by_contra h
      have hU : Set.InjOn (triangleCount G) (↑(insert u.c (cutNbrs G u.c)):Set V) :=
        hInj.mono (fun v hv=>(mem_insert.mp hv).elim (fun he=>he.symm ▸ u.high)
          (fun h=>u.adjacent_high hN.1 h))
      have hu := capGood_low_degree_card G u.c hU
      have h1 := u.defect hN.1
      rw [hq] at h1
      have hmem : w∈((cutNbrs G u.c)\capBadVertices G u.c).filter
          (fun v => (cutNbrs G v).card≤(cutNbrs G u.c).card) :=
        mem_filter.mpr ⟨mem_sdiff.mpr hN.2,by rw [u.degree hN.1]; omega⟩
      have hp := card_pos.mpr ⟨w,hmem⟩
      omega
    · have h01 : ∀ a : Fin 8, max35Defect a≤1 := by decide
      have h1 : max35Defect a=1 := by have := h01 a; omega
      omega
  · split
    · exact u.bad_degree w ((u.bad_iff _).mp ‹_›)
    · exact Nat.zero_le _

end T31Cone

#print axioms exists_t31_cone
#print axioms T31Cone.status_allowed
end Wowii384b.Kernel

