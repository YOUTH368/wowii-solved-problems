import Cap59Actual35

namespace Wowii384b.Marking
open Finset

def cap61Mask : Caps39 := fun j => decide (j.val≠1)

theorem cap61_mask_of_code : ∀ m : Caps39, caps39Code m=61 → m=cap61Mask := by decide +kernel

def cap61UpIndex (b : Bool) : ℕ := if b then 3 else 0

def cap61Nom (b : Bool) (i : ℕ) : ℕ :=
  caps39Degree cap61Mask i+(if i=cap61UpIndex b then 1 else 0)

def cap61FloorSum (b : Bool) : ℤ :=
  ∑ i : Fin 33, if i.val=4 then 0 else cap59Floor (cap61Nom b i.val)

theorem cap61_degree_bounds : ∀ (b : Bool) (i : Fin 33), 3≤cap61Nom b i.val ∧ cap61Nom b i.val≤9 :=
  by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem cap61_exact_score (b : Bool) :
    (fastChoose 32 20*17 : ℤ) <
      cap61FloorSum b+4*cap59Share+2*cap59Low+(fastAlwaysCenter 32 4 20 : ℤ)+fastChoose 30 20 := by
  have h : ∀ b : Bool, (fastChoose 32 20*17 : ℤ) <
      cap61FloorSum b+4*cap59Share+2*cap59Low+(fastAlwaysCenter 32 4 20 : ℤ)+fastChoose 30 20 :=
    by decide +kernel
  exact h b
end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 320000 in
theorem order35_high33_cap61_upgrade (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : Fintype.card V=35) (ht : (countSet G).card=35) (hh : (highVertices G).card=33)
    (r : AlwaysRanked G) (hm : caps39Code (alwaysMask 35 r.mask)=61) (up : Bool)
    (hUp : ∀ i : Fin (highVertices G).card, i.val=cap61UpIndex up →
      cap61Nom up i.val≤(cutNbrs G (r.e i).val).card) :
    ∃ T : Finset V, CanOmit G T ∧ 18≤T.card := by
  classical
  have htimg : (Finset.univ.image (triangleCount G)).card=(Finset.univ : Finset V).card := by
    rw [card_univ,hn]
    exact ht
  have hi : Function.Injective (triangleCount G) := fun _ _ h =>
    Finset.injOn_of_card_image_eq htimg (mem_univ _) (mem_univ _) h
  obtain ⟨z,x,l,a,b,hzx,hab,hzP,hxP,hlP,haP,hbP,hComp,hNz,hNx,hLo⟩ :=
    canonical_two_low_structure G hshape (by omega) hi
  let N := cutNbrs G
  let P := r.pool
  let C := r.centers
  let L : Finset V := {x}
  let c := r.center 1
  have hM : r.mask=cap61Mask := cap61_mask_of_code _ (by rwa [alwaysMask35_eq] at hm)
  have hI : alwaysIndices (countSet G).card r.mask={1} := by
    rw [ht,hM]
    decide +kernel
  have hC : C={c} := by
    change (alwaysIndices (countSet G).card r.mask).image r.center={r.center 1}
    rw [hI,image_singleton]
  have hc : c∈C := hC.symm ▸ mem_singleton_self _
  have hxNoc : Disjoint (N x) C := r.lowNoCenters x hxP
  have hcNoX : c≠x := fun h => hxP (h ▸ r.centerHigh hc)
  have hxNoP : x∉P := fun h => hxP (mem_sdiff.mp h).1
  have hP : P.card=32 := by
    change (highVertices G\C).card=32
    have hCH : C⊆highVertices G := r.centerHigh
    rw [card_sdiff_of_subset hCH,hh,hC,card_singleton]
  have hPC : Disjoint P C := Finset.disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have hPCL : Disjoint (P∪C) L := Finset.disjoint_left.mpr (by
    intro v hv hvL
    have he : v=x := mem_singleton.mp hvL
    subst v
    exact (mem_union.mp hv).elim hxNoP (fun h => hxP (r.centerHigh h)))
  have hcD : (N c).card=4 := (r.cap 1 (hI.symm ▸ mem_singleton_self _)).1
  have hxD : (N x).card=2 := by change (cutNbrs G x).card=2; rw [hNx]; simp [hab]
  have hS : N c⊆P := r.centerNeighbors c hc
  have hX : N x⊆P := by
    intro v hv
    have hHi : v∈highVertices G := by
      change v∈cutNbrs G x at hv
      rw [hNx] at hv
      rcases mem_insert.mp hv with rfl | hb
      · exact haP
      · exact (mem_singleton.mp hb).symm ▸ hbP
    exact mem_sdiff.mpr ⟨hHi,fun h => (Finset.disjoint_left.mp hxNoc) hv h⟩
  let U (w : V) : Finset V := (if w∈N c then {c} else ∅)∪(if w∈N x then {x} else ∅)
  let e : Fin 33 ≃ (highVertices G : Set V) := (finCongr hh.symm).trans r.e
  let d (w : V) := if hw : w∈highVertices G then cap61Nom up (r.e.symm ⟨w,hw⟩).val else 0
  have hDEq (w : V) (hw : w∈highVertices G) : d w=cap61Nom up (r.e.symm ⟨w,hw⟩).val := dif_pos hw
  let val (w : V) := availableSlotWeight 32 (d w) 20 (U w).card
  have hUC (w : V) : (U w).card=(if w∈N c then 1 else 0)+(if w∈N x then 1 else 0) := by
    by_cases u : w∈N c <;> by_cases v : w∈N x <;> simp [U,u,v,hcNoX]
  have hUP (w : V) : Disjoint (U w) P := by
    have hcN : c∉P := fun h => (mem_sdiff.mp h).2 hc
    by_cases u : w∈N c <;> by_cases v : w∈N x <;>
      simp [U,u,v,Finset.disjoint_left,hcN,hxNoP]
  have hUN (w : V) : U w⊆N w := by
    have h (y : V) : (if w∈N y then {y} else ∅)⊆N w := by
      by_cases h : w∈N y
      · rw [if_pos h]
        exact singleton_subset_iff.mpr (mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm)
      · simp [h]
    exact union_subset (h c) (h x)
  have hLocal (w : V) (hw : w∈P) : val w≤
      ((P.powersetCard 20).filter (fun K => w∈alwaysOmit N L C K)).card := by
    have hwH : w∈highVertices G := (mem_sdiff.mp hw).1
    let i := r.e.symm ⟨w,hwH⟩
    have hi : i.val<33 := by have h := i.isLt; omega
    have hD0 : d w≤(N w).card := by
      rw [hDEq w hwH]
      change cap61Nom up i.val≤(N w).card
      have he : (r.e i).val=w := congrArg Subtype.val (r.e.apply_symm_apply _)
      by_cases hu : i.val=cap61UpIndex up
      · simpa only [he] using hUp i hu
      · have h := r.degree i
        rw [alwaysDegree,ht,hM,if_pos (show i.val<35-2 from hi),he] at h
        simpa only [cap61Nom,if_neg hu,Nat.add_zero] using h
    have hLo : 3≤d w ∧ d w≤9 := by
      rw [hDEq w hwH]
      exact cap61_degree_bounds up ⟨i.val,hi⟩
    have h :=
      available_slot_marginal P C L (U w) N N w 20 (d w) hw hPC (fun _ => Subset.rfl)
        r.link (fun h => G.irrefl (mem_cutNbrs.mp h)) ⟨by omega,by omega,hD0⟩ (hUN w) (hUP w)
    rwa [hP] at h
  let W (w : V) := if w∈P then val w else if w∈C then alwaysCenterNumerator 32 4 20 else (30:ℕ).choose 20
  have hMarg (w : V) (hw : w∈P∪C∪L) : W w≤
      ((P.powersetCard 20).filter (fun K => w∈alwaysOmit N L C K)).card := by
    rcases mem_union.mp hw with hW | hL
    · rcases mem_union.mp hW with hP' | hC'
      · simpa only [W,if_pos hP'] using hLocal w hP'
      · have he : w=c := mem_singleton.mp (hC ▸ hC')
        subst w
        have h0 : c∉P := fun h => (mem_sdiff.mp h).2 hc
        have h := alwaysCenter_lower P L C N c 20 hc hS hPC
        rw [hP,hcD] at h
        simpa only [W,if_neg h0,if_pos hc] using h
    · have he : w=x := mem_singleton.mp hL
      subst w
      have hcX : x∉C := fun h => hxP (r.centerHigh h)
      have h := alwaysLow_marginal P C L N 20 2 x hL hxNoP hxNoc hxD.ge
        ((card_le_card inter_subset_right).trans hxD.le)
      rw [hP] at h
      simpa only [W,if_neg hxNoP,if_neg hcX] using h
  let cost (w : V) := cap59Floor (d w)
  have hCast : ∑ w∈P,cost w=cap61FloorSum up := by
    let H := highVertices G
    let U' (v : V) : ℤ := if v∈C then 0 else cost v
    have hPf : P=H.filter (fun v=> v∉C) := by ext v; simp [P,AlwaysRanked.pool,H,C]
    rw [hPf,sum_filter]
    have hEq : (∑ w∈H,if w∉C then cost w else 0)=∑ w∈H,U' w := by
      apply sum_congr rfl
      intro v _
      by_cases h : v∈C <;> simp [U',h]
    rw [hEq,←Finset.sum_coe_sort,cap61FloorSum]
    apply Fintype.sum_equiv e.symm
    intro v
    let i := e.symm v
    have hSym : ((finCongr hh.symm) i) = r.e.symm v := by
      apply r.e.injective
      rw [r.e.apply_symm_apply]
      exact e.apply_symm_apply v
    have hi : i.val<33 := i.isLt
    have hi' : (r.e.symm v).val=i.val := congrArg Fin.val hSym.symm
    have hV : v.val∈C ↔ i.val=4 := by
      have h := r.centerAtRank (r.e.symm v)
      rw [Equiv.apply_symm_apply,ht,hM,hi'] at h
      change v.val∈C ↔ i.val∈alwaysSlots 35 cap61Mask at h
      have h' : alwaysSlots 35 cap61Mask={4} := by decide +kernel
      rwa [h',mem_singleton] at h
    have hd : d v.val=cap61Nom up i.val := by
      rw [hDEq v.val v.prop,hi']
    simp only [U',cost,hV,hd,i]
  let roles (i : Fin 2) := if i=0 then N c else N x
  let price (i : Fin 2) := if i=0 then cap59Share else cap59Low
  let goal (i : Fin 2) : ℤ := if i=0 then 4*cap59Share else 2*cap59Low
  have hr (i : Fin 2) : roles i⊆P := by fin_cases i <;> simp [roles,hS,hX]
  have hp (i : Fin 2) : goal i≤((roles i).card : ℤ)*price i := by
    fin_cases i <;> simp [goal,roles,price,hcD,hxD]
  have hFloor (w : V) (_ : w∈P) : cost w+(∑ i : Fin 2,
      if w∈roles i then price i else 0)≤(val w : ℤ) := by
    rw [Fin.sum_univ_two]
    have h := cap59_floor_le (d w) (decide (w∈N c)) (decide (w∈N x))
    simpa [cost,val,hUC,roles,price,cap59Price,decide_eq_true_eq] using h
  have hBound := affine_score_sum P roles price goal cost val hr hp hFloor
  rw [hCast,Fin.sum_univ_two] at hBound
  have hBound' : cap61FloorSum up+(4*cap59Share+2*cap59Low)≤(↑(∑ w∈P,val w) : ℤ) := by
    simpa [goal] using hBound
  have hPos : (32:ℕ).choose 20*17 <
      (∑ w∈P,val w)+alwaysCenterNumerator 32 4 20+(30:ℕ).choose 20 := by
    let A := (32:ℕ).choose 20
    let B := alwaysCenterNumerator 32 4 20
    let X := (30:ℕ).choose 20
    let S := ∑ w∈P,val w
    have he : (A : ℤ)*17<cap61FloorSum up+(4*cap59Share+2*cap59Low)+(B : ℤ)+(X : ℤ) := by
      simpa only [A,B,X,fastChoose_eq,fastAlwaysCenter_eq,Nat.cast_mul,Nat.cast_ofNat,add_assoc]
        using cap61_exact_score up
    have h : (A : ℤ)*17<(S : ℤ)+(B : ℤ)+(X : ℤ) :=
      he.trans_le (add_le_add_left (add_le_add_left hBound' _) _)
    exact_mod_cast h
  have hScore : P.card.choose 20*17<∑ w∈P∪C∪L,W w := by
    rw [hP,sum_union hPCL,sum_union hPC]
    have hp : (∑ w∈P,W w)=∑ w∈P,val w := sum_congr rfl (fun _ h => if_pos h)
    have hcP : c∉P := fun h => (mem_sdiff.mp h).2 hc
    have hxC : x∉C := fun h => hxP (r.centerHigh h)
    rw [hp,hC,sum_singleton,show L={x} from rfl,sum_singleton]
    simpa only [W,if_pos hc,if_neg hcP,if_neg hxNoP,if_neg hxC] using hPos
  exact mixed_always_apply_marginals G P C L 20 17 W (by
    intro a ha b hb
    have e : a=x := mem_singleton.mp ha
    have e' : b=x := mem_singleton.mp hb
    subst a; subst b
    exact fun h => G.irrefl (mem_cutNbrs.mp h)) hMarg hScore

#print axioms order35_high33_cap61_upgrade
end Wowii384b.Kernel
