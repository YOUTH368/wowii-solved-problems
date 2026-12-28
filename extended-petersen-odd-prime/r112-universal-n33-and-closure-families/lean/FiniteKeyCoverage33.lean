/- SPDX-License-Identifier: MIT -/
import FiniteKeyLocalOrbitCodes33
import FiniteKeyOrbitAction33

namespace FiniteKeyCoverage33
open FiniteKeyBase33 FiniteKeyRepresentatives33 FiniteKeyLocalOrbitCodes33
open FiniteKeyOrbitAction33 FiniteKeySymmetry33 Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem side_props (P : List ℕ) (h : GoodIndexed P) (b : Bool) :
    (univ.image (dN P b))⊆domain ∧ (univ.image (dN P b)).card=8 := by
  refine ⟨?_,?_⟩
  · intro d hd
    obtain ⟨i,_,rfl⟩:=mem_image.mp hd
    have hb := dN_bounds P h b i
    exact mem_Icc.mpr ⟨by omega,hb.2⟩
  · have hinj : Function.Injective (dN P b) := by
      intro i j he
      exact congrArg Prod.snd (dN_injective P h (a₁:=(b,i)) (a₂:=(b,j)) he)
    rw [card_image_of_injective _ hinj,card_univ]
    decide

theorem rightN_complement (P : List ℕ) (h : GoodIndexed P) : rightN P=domain\sideN P := by
  have hL : sideN P⊆domain ∧ (sideN P).card=8 := side_props P h false
  have hR : rightN P⊆domain ∧ (rightN P).card=8 := side_props P h true
  have hd : Disjoint (sideN P) (rightN P) := by
    apply disjoint_left.mpr
    intro d hl hr
    obtain ⟨i,_,hi⟩:=mem_image.mp hl
    obtain ⟨j,_,hj⟩:=mem_image.mp hr
    exact Bool.false_ne_true (congrArg Prod.fst (dN_injective P h (a₁:=(false,i)) (a₂:=(true,j)) (hi.trans hj.symm)))
  have hc : (sideN P ∪ rightN P).card=16 := by rw [card_union_of_disjoint hd,hL.2,hR.2]
  have hdom : domain.card=16 := by decide
  have hu : sideN P∪rightN P=domain := eq_of_subset_of_card_le (union_subset hL.1 hR.1) (by omega)
  ext d
  constructor
  · intro hr
    exact mem_sdiff.mpr ⟨hR.1 hr,fun hl=>disjoint_left.mp hd hl hr⟩
  · intro hm
    obtain ⟨hdom,hn⟩:=mem_sdiff.mp hm
    rw [←hu] at hdom
    exact (mem_union.mp hdom).resolve_left hn

theorem choices_exact : choices.toFinset=choicesSet := by decide

theorem rep_left_props (r : Rep) (hr : r∈reps) : r.left.toFinset⊆domain ∧ r.left.toFinset.card=8 := by
  have hg := rep_good r hr
  rw [hg.2.1]
  exact side_props r.P hg.1 false

theorem selected_act (r : Rep) (hr : r∈reps) (p : ℕ×Bool) :
    (selected r p).toFinset=Act p.1 p.2 r.left.toFinset := by
  have hg := rep_good r hr
  have he : r.right.toFinset=domain\r.left.toFinset := by rw [hg.2.2,hg.2.1,rightN_complement _ hg.1]
  cases p with
  | mk u b =>
    cases b
    · simp only [selected,Act,Bool.false_eq_true,if_false]
      ext x
      simp only [List.mem_toFinset,List.mem_map,mem_image]
    · simp only [selected,Act,if_true,←he]
      ext x
      simp only [List.mem_toFinset,List.mem_map,mem_image]

theorem code_orbit_eq (r : Rep) (hr : r∈reps) :
    (localCodes r).toFinset=(orbit r.left.toFinset).image setCode := by
  ext m
  simp only [localCodes,List.mem_toFinset,List.mem_map,mem_image,orbit]
  constructor
  · rintro ⟨p,hp,he⟩
    have hp' : p∈choicesSet := by rw [←choices_exact]; exact List.mem_toFinset.mpr hp
    exact ⟨Act p.1 p.2 r.left.toFinset,⟨p,hp',rfl⟩,by rw [←selected_act r hr p,←code_eq,he]⟩
  · rintro ⟨X,⟨p,hp,rfl⟩,he⟩
    have hp' : p∈choices := by rw [←List.mem_toFinset,choices_exact]; exact hp
    exact ⟨p,hp',by rw [code_eq,selected_act r hr p,he]⟩

theorem local_card_le (r : Rep) (hr : r∈reps) : localCard r≤(orbit r.left.toFinset).card := by
  unfold localCard
  rw [code_orbit_eq r hr]
  exact card_image_le

theorem rep_min (r : Rep) (hr : r∈reps) (S : Finset ℕ) (hS : S∈orbit r.left.toFinset) : repCode r≤setCode S := by
  have hm : setCode S∈(localCodes r).toFinset := by rw [code_orbit_eq r hr]; exact mem_image.mpr ⟨S,hS,rfl⟩
  have hmin := List.all_eq_true.mp all_minimal r hr
  exact of_decide_eq_true (List.all_eq_true.mp hmin _ (List.mem_toFinset.mp hm))

theorem disjoint_orbits (r s : Rep) (hr : r∈reps) (hs : s∈reps) (hne : r≠s) :
    Disjoint (orbit r.left.toFinset) (orbit s.left.toFinset) := by
  apply disjoint_left.mpr
  intro X hx hy
  have hR := rep_left_props r hr
  have hS := rep_left_props s hs
  have he : orbit r.left.toFinset=orbit s.left.toFinset :=
    (orbit_equal_of_mem _ _ hR.1 hx).symm.trans (orbit_equal_of_mem _ _ hS.1 hy)
  have hs' : s.left.toFinset∈orbit r.left.toFinset := by rw [he];exact self_mem_orbit _ hS.1
  have hr' : r.left.toFinset∈orbit s.left.toFinset := by rw [←he];exact self_mem_orbit _ hR.1
  have h1 := rep_min r hr _ hs'
  have h2 := rep_min s hs _ hr'
  rw [←code_eq s.left] at h1
  rw [←code_eq r.left] at h2
  exact hne (List.inj_on_of_nodup_map rep_codes_nodup hr hs (by exact Nat.le_antisymm h1 h2))

def cover : List Rep → Finset (Finset ℕ)
| [] => ∅
| r::L => orbit r.left.toFinset ∪ cover L

theorem mem_cover (X : Finset ℕ) (L : List Rep) : X∈cover L ↔ ∃ r∈L,X∈orbit r.left.toFinset := by
  induction L with
  | nil => simp [cover]
  | cons r L ih => simp [cover,ih]

theorem cover_card_ge (L : List Rep) (hn : L.Nodup) (hL : ∀ r∈L,r∈reps) :
    (L.map localCard).sum≤(cover L).card := by
  induction L with
  | nil => simp [cover]
  | cons r L ih =>
    have hr := hL r List.mem_cons_self
    have hn' := List.nodup_cons.mp hn
    have hL' : ∀ s∈L,s∈reps := fun s hs=>hL s (List.mem_cons_of_mem _ hs)
    have hd : Disjoint (orbit r.left.toFinset) (cover L) := by
      apply disjoint_left.mpr
      intro X hx hy
      obtain ⟨s,hs,hsy⟩:=(mem_cover X L).mp hy
      exact disjoint_left.mp (disjoint_orbits r s hr (hL' s hs) (fun he=>hn'.1 (he.symm ▸ hs))) hx hsy
    rw [cover,card_union_of_disjoint hd,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (local_card_le r hr) (ih hn'.2 hL')

theorem cover_full : cover reps=domain.powersetCard 8 := by
  have hc : (domain.powersetCard 8).card=12870 := by rw [card_powersetCard];decide
  have hlarge := cover_card_ge reps (List.Nodup.of_map _ rep_codes_nodup) (fun r hr=>hr)
  rw [total_local_card] at hlarge
  apply eq_of_subset_of_card_le _ (by omega : (domain.powersetCard 8).card≤(cover reps).card)
  intro X hX
  obtain ⟨r,hr,hX⟩:=(mem_cover X reps).mp hX
  obtain ⟨p,hp,rfl⟩:=mem_image.mp hX
  have hu := (mem_product.mp hp).1
  have hR := rep_left_props r hr
  exact mem_powersetCard.mpr ⟨act_subset _ _ _ hu hR.1,act_card _ _ _ hu hR.1 hR.2⟩

theorem all_sets_indexed (S : Finset ℕ) (hS : S⊆Icc 1 16) (hc : S.card=8) : ∃ P,GoodIndexed P ∧ sideN P=S := by
  have hm : S∈cover reps := by rw [cover_full]; exact mem_powersetCard.mpr ⟨hS,hc⟩
  obtain ⟨r,hr,hm⟩:=(mem_cover S reps).mp hm
  obtain ⟨p,hp,rfl⟩:=mem_image.mp hm
  have hu := unit_info p.1 (mem_product.mp hp).1
  have hg := rep_good r hr
  refine ⟨rotatedScaled r.P p.1 p.2,transform_good r.P hg.1 p.1 hu.1 hu.2 p.2,?_⟩
  rw [transform_side r.P hg.1 p.1 hu.1 p.2,Act,hg.2.1,rightN_complement _ hg.1]

#print axioms code_orbit_eq
#print axioms disjoint_orbits
#print axioms cover_full
#print axioms all_sets_indexed
end FiniteKeyCoverage33
