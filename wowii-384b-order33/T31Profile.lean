import T31NumericLemmas
import H32Final

namespace Wowii384b.Marking

theorem alwaysMask31_eq (m : Caps39) : alwaysMask 31 m=m := by
  funext j
  have h : ∀ j : Fin 6, caps39Rank j<29 := by decide +kernel
  exact if_pos (h j)

theorem t31_near_rank_info : ∀ (upper : Bool) (j : Fin 5),
    h31NearRank j<29 ∧ h31NearRank j+2=(j.val+3).choose 2-1 ∧
    caps39Degree (nearCapMask upper) (h31NearRank j)=j.val+3 := by decide +kernel

theorem t31_forced_base : ∀ upper : Bool, caps39Degree (nearCapMask upper) 25=8 := by decide +kernel

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

structure T31Profile (G : SimpleGraph V) (extra : Bool) where
  e : Fin (t31H extra) ≃ (highVertices G : Set V)
  upper : Bool
  upper_when_extra : extra=true → upper=true
  near : H31Near
  positive : ∀ i, 0<triangleCount G (e i).val
  lower : ∀ i : Fin (t31H extra), i.val<29 → i.val+2≤triangleCount G (e i).val
  sorted : ∀ i j : Fin (t31H extra), i<j → j.val<29 → triangleCount G (e i).val<triangleCount G (e j).val
  degree : ∀ i : Fin (t31H extra), t31Nom upper near i.val≤(cutNbrs G (e i).val).card
  trueCenter : ∀ j : Fin 6, (nearCapMask upper) j=false →
    ∃ i : Fin (t31H extra), i.val=caps39Rank j ∧ (cutNbrs G (e i).val).card=j.val+3 ∧
      (capMissingPairs G (e i).val).card=0
  nearCenter : ∀ j : Fin 5, near j=false →
    ∃ i : Fin (t31H extra), i.val=h31NearRank j ∧ (cutNbrs G (e i).val).card=j.val+3 ∧
      (capMissingPairs G (e i).val).card≤1

theorem exists_t31_profile (G : SimpleGraph V) (hshape : CanonicalShape G) (r : AlwaysRanked G) (extra : Bool)
    (ht : (countSet G).card=31) (hh : (highVertices G).card=t31H extra)
    (hm : (caps39Code (alwaysMask 31 r.mask)=62 ∧ extra=false) ∨ caps39Code (alwaysMask 31 r.mask)=63)
    (hRank : ∀ i : Fin (highVertices G).card, i.val < (countSet G).card-2 →
      i.val+2≤triangleCount G (r.e i).val)
    (hMono : ∀ i j : Fin (highVertices G).card, i<j → j.val < (countSet G).card-2 →
      triangleCount G (r.e i).val<triangleCount G (r.e j).val) : Nonempty (T31Profile G extra) := by
  classical
  let N := cutNbrs G
  let e : Fin (t31H extra) ≃ (highVertices G : Set V) := (finCongr hh.symm).trans r.e
  rw [alwaysMask31_eq] at hm
  obtain ⟨u,hMask,hu⟩ : ∃ upper : Bool, r.mask=nearCapMask upper ∧ (extra=true→upper=true) := by
    rcases hm with ⟨hCode,hExtra⟩ | hCode
    · exact ⟨false,(nearCapMask_of_code r.mask).1 hCode,
        fun h=>by rw [hExtra] at h; contradiction⟩
    · exact ⟨true,(nearCapMask_of_code r.mask).2 hCode,fun _=>rfl⟩
  have hH : 29≤t31H extra ∧ t31H extra≤30 := by cases extra <;> decide
  have hR (i : Fin (t31H extra)) (hi : i.val<29) : i.val+2≤triangleCount G (e i).val :=
    hRank ((finCongr hh.symm) i) (by change i.val < (countSet G).card-2; omega)
  have hMo (i j : Fin (t31H extra)) (h : i<j) (hj : j.val<29) :
      triangleCount G (e i).val<triangleCount G (e j).val := by
    exact hMono ((finCongr hh.symm) i) ((finCongr hh.symm) j) (show i<j from h)
      (by change j.val < (countSet G).card-2; omega)
  have hD (i : Fin (t31H extra)) (hi : i.val<29) : caps39Degree (nearCapMask u) i.val≤(N (e i).val).card := by
    have h := r.degree ((finCongr hh.symm) i)
    change alwaysDegree (countSet G).card r.mask i.val≤(N (e i).val).card at h
    rw [alwaysDegree,ht,hMask,if_pos (show i.val<31-2 from hi)] at h
    exact h
  let slot (j : Fin 5) : Fin (t31H extra) := ⟨h31NearRank j,(t31_near_rank_info u j).1.trans_le hH.1⟩
  let n : H31Near := fun j => decide (j.val+3<(N (e (slot j)).val).card)
  have hS (j : Fin 5) : j.val+3≤(N (e (slot j)).val).card := by
    have h := hD (slot j) (t31_near_rank_info u j).1
    change caps39Degree (nearCapMask u) (h31NearRank j)≤_ at h
    rwa [(t31_near_rank_info u j).2.2] at h
  refine ⟨⟨e,u,hu,n,fun i=>high_pos_of_canonical G hshape (e i).prop,hR,hMo,?_,?_,?_⟩⟩
  · intro i
    unfold t31Nom
    by_cases hLast : i.val=29
    · rw [if_pos hLast]
      exact mem_highVertices.mp (e i).prop
    · rw [if_neg hLast]
      have hi : i.val<29 := by have := i.isLt; omega
      split
      · rename_i hAny
        rcases hAny with h25 | hAny
        · rw [h25,t31_forced_base u]
          apply near_rank25_forced_degree9 G e i h25 (by omega) hi
          · have h := hR i hi
            rwa [h25] at h
          · exact hMo
        · obtain ⟨j,_,hej⟩ := List.any_eq_true.mp hAny
          have hBits : decide (h31NearRank j=i.val)=true ∧ n j=true := by
            simpa only [Bool.and_eq_true] using hej
          have hRJ : h31NearRank j=i.val := of_decide_eq_true hBits.1
          have hUp : j.val+3<(N (e (slot j)).val).card := of_decide_eq_true hBits.2
          have hs : slot j=i := Fin.ext hRJ
          rw [hs] at hUp
          rw [←hRJ,(t31_near_rank_info u j).2.2]
          exact hUp
      · exact (Nat.add_zero _).symm ▸ hD i hi
  · intro j hj
    have hJ : j∈alwaysIndices (countSet G).card r.mask := by
      rw [ht,hMask]
      change j∈caps39Alive (alwaysMask 31 (nearCapMask u))
      rw [alwaysMask31_eq]
      exact mem_filter.mpr ⟨mem_univ _,hj⟩
    obtain ⟨w,hw,hew⟩ := r.centerIndex j hJ
    let i : Fin (t31H extra) := (finCongr hh) w
    have hE : (e i).val=r.center j := by
      change (r.e ((finCongr hh.symm) ((finCongr hh) w))).val=r.center j
      have hjcast : ((finCongr hh.symm) ((finCongr hh) w))=w := Fin.ext rfl
      rw [hjcast,hew]
    have hc := r.cap j hJ
    refine ⟨i,hw,?_,?_⟩
    · simpa only [hE] using hc.1
    · rw [hE,capMissingPairs_card]
      have hL := clique_triangle_lower G _ (r.center j) (mem_insert_self _ _) hc.2.1
      rw [card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.mp h)),Nat.add_sub_cancel] at hL
      exact Nat.sub_eq_zero_of_le hL
  · intro j hn
    have hUp : ¬ j.val+3<(N (e (slot j)).val).card := of_decide_eq_false hn
    have he : (N (e (slot j)).val).card=j.val+3 := by have := hS j; omega
    have h := hR (slot j) (t31_near_rank_info u j).1
    change h31NearRank j+2≤triangleCount G (e (slot j)).val at h
    rw [(t31_near_rank_info u j).2.1] at h
    refine ⟨slot j,rfl,he,?_⟩
    rw [capMissingPairs_card,he]
    omega

#print axioms exists_t31_profile
end Wowii384b.Kernel

