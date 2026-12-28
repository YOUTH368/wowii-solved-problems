/- SPDX-License-Identifier: MIT -/
import FiniteKeySymmetry33
import Mathlib.Data.Finset.Prod

namespace FiniteKeyOrbitAction33
open Finset FiniteKeyBase33 FiniteKeySymmetry33
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def domain : Finset ℕ := Icc 1 16
def unitSet : Finset ℕ := {1,2,4,5,7,8,10,13,14,16}
def choicesSet : Finset (ℕ×Bool) := unitSet ×ˢ (univ : Finset Bool)
def Act (u : ℕ) (sw : Bool) (S : Finset ℕ) : Finset ℕ :=
  (if sw then domain\S else S).image (foldMul u)
def orbit (S : Finset ℕ) : Finset (Finset ℕ) := choicesSet.image (fun p=>Act p.1 p.2 S)

theorem unit_info (u : ℕ) (h : u∈unitSet) : u<17 ∧ u.Coprime 33 := by
  simp only [unitSet,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem unit_comp_fin : ∀ (u v : Fin 17), u.val∈unitSet → v.val∈unitSet → foldMul u.val v.val∈unitSet := by decide
theorem unit_inverse_fin : ∀ (u : Fin 17), u.val∈unitSet →
    ∃ v : Fin 17, v.val∈unitSet ∧ foldMul v.val u.val=1 := by decide
theorem fold_comp_fin : ∀ (u v d : Fin 17),
    foldMul u.val (foldMul v.val d.val)=foldMul (foldMul u.val v.val) d.val := by decide

theorem unit_comp (u v : ℕ) (hu : u∈unitSet) (hv : v∈unitSet) : foldMul u v∈unitSet :=
  unit_comp_fin ⟨u,(unit_info u hu).1⟩ ⟨v,(unit_info v hv).1⟩ hu hv

theorem unit_inverse (u : ℕ) (hu : u∈unitSet) : ∃ v∈unitSet, foldMul v u=1 := by
  obtain ⟨v,hv,he⟩ := unit_inverse_fin ⟨u,(unit_info u hu).1⟩ hu
  exact ⟨v.val,hv,he⟩

theorem fold_comp (u v d : ℕ) (hu : u∈unitSet) (hv : v∈unitSet) (hd : d∈domain) :
    foldMul u (foldMul v d)=foldMul (foldMul u v) d :=
  fold_comp_fin ⟨u,(unit_info u hu).1⟩ ⟨v,(unit_info v hv).1⟩
    ⟨d,by have := (mem_Icc.mp hd).2; omega⟩

theorem fold_one (d : ℕ) (hd : d∈domain) : foldMul 1 d=d := by
  have hh := mem_Icc.mp hd
  simp [foldMul,Nat.mod_eq_of_lt (show d<33 by omega),min_eq_left (show d≤33-d by omega)]

theorem fold_mem (u d : ℕ) (hu : u∈unitSet) (hd : d∈domain) : foldMul u d∈domain := by
  have h := unit_info u hu
  have hh := mem_Icc.mp hd
  have hb := foldMul_bounds u d h.1 h.2 (by omega) hh.2
  exact mem_Icc.mpr ⟨by omega,hb.2⟩

theorem fold_injOn (u : ℕ) (hu : u∈unitSet) : Set.InjOn (foldMul u) ↑domain := by
  intro a ha b hb he
  exact folded_inj u a b (unit_info u hu).1 (unit_info u hu).2
    (mem_Icc.mp ha).2 (mem_Icc.mp hb).2 he

theorem fold_surj (u : ℕ) (hu : u∈unitSet) : domain.image (foldMul u)=domain := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨d,hd,rfl⟩:=mem_image.mp hx
    exact fold_mem u d hu hd
  · rw [card_image_of_injOn (fold_injOn u hu)]

theorem fold_image_complement (u : ℕ) (hu : u∈unitSet) (S : Finset ℕ) (hS : S⊆domain) :
    (domain\S).image (foldMul u)=domain\(S.image (foldMul u)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
    obtain ⟨ha,hn⟩:=mem_sdiff.mp ha
    refine mem_sdiff.mpr ⟨fold_mem u a hu ha,?_⟩
    intro hh
    obtain ⟨b,hb,he⟩ := mem_image.mp hh
    have he' := fold_injOn u hu (hS hb) ha he
    exact hn (he' ▸ hb)
  · intro hx
    obtain ⟨hx,hn⟩:=mem_sdiff.mp hx
    rw [←fold_surj u hu] at hx
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
    refine mem_image.mpr ⟨a,mem_sdiff.mpr ⟨ha,?_⟩,rfl⟩
    intro hm
    exact hn (mem_image.mpr ⟨a,hm,rfl⟩)

theorem act_subset (u : ℕ) (sw : Bool) (S : Finset ℕ) (hu : u∈unitSet) (hS : S⊆domain) :
    Act u sw S⊆domain := by
  have hF : (if sw then domain\S else S)⊆domain := by cases sw <;> simp [hS,sdiff_subset]
  intro x hx
  obtain ⟨d,hd,rfl⟩:=mem_image.mp hx
  exact fold_mem u d hu (hF hd)

theorem act_card (u : ℕ) (sw : Bool) (S : Finset ℕ) (hu : u∈unitSet) (hS : S⊆domain)
    (hc : S.card=8) : (Act u sw S).card=8 := by
  have hF : (if sw then domain\S else S)⊆domain := by cases sw <;> simp [hS,sdiff_subset]
  unfold Act
  rw [card_image_of_injOn ((fold_injOn u hu).mono hF)]
  cases sw
  · simpa using hc
  · simp only [if_true,card_sdiff_of_subset hS,hc]
    decide

theorem act_one (S : Finset ℕ) (hS : S⊆domain) : Act 1 false S=S := by
  unfold Act
  simp only [Bool.false_eq_true,if_false]
  ext x
  constructor
  · intro hx
    obtain ⟨d,hd,rfl⟩:=mem_image.mp hx
    rwa [fold_one d (hS hd)]
  · intro hx
    exact mem_image.mpr ⟨x,hx,fold_one x (hS hx)⟩

theorem act_comp (u v : ℕ) (sw tw : Bool) (S : Finset ℕ)
    (hu : u∈unitSet) (hv : v∈unitSet) (hS : S⊆domain) :
    Act u sw (Act v tw S)=Act (foldMul u v) (Bool.xor sw tw) S := by
  have hF : (if tw then domain\S else S)⊆domain := by cases tw <;> simp [hS,sdiff_subset]
  have hc (X : Finset ℕ) (hX : X⊆domain) :
      (X.image (foldMul v)).image (foldMul u)=X.image (foldMul (foldMul u v)) := by
    rw [image_image]
    apply image_congr
    intro d hd
    exact fold_comp u v d hu hv (hX hd)
  cases sw
  · change ((if tw then domain\S else S).image (foldMul v)).image (foldMul u)=_
    cases tw <;> exact hc _ hF
  · change (domain\((if tw then domain\S else S).image (foldMul v))).image (foldMul u)=_
    rw [←fold_image_complement v hv _ hF]
    rw [hc _ sdiff_subset]
    cases tw
    · rfl
    · simp only [if_true]
      rw [Finset.sdiff_sdiff_eq_self hS]
      rfl

theorem self_mem_orbit (S : Finset ℕ) (hS : S⊆domain) : S∈orbit S := by
  exact mem_image.mpr ⟨(1,false),mem_product.mpr ⟨by decide,mem_univ _⟩,act_one S hS⟩

theorem orbit_subset_of_mem (S T : Finset ℕ) (hS : S⊆domain) (hT : T∈orbit S) :
    orbit T⊆orbit S := by
  obtain ⟨⟨v,tw⟩,hv,rfl⟩:=mem_image.mp hT
  have hv' := (mem_product.mp hv).1
  intro X hx
  obtain ⟨⟨u,sw⟩,hu,rfl⟩:=mem_image.mp hx
  have hu' := (mem_product.mp hu).1
  exact mem_image.mpr ⟨(foldMul u v,Bool.xor sw tw),mem_product.mpr
    ⟨unit_comp u v hu' hv',mem_univ _⟩,(act_comp u v sw tw S hu' hv' hS).symm⟩

theorem orbit_equal_of_mem (S T : Finset ℕ) (hS : S⊆domain) (hT : T∈orbit S) :
    orbit T=orbit S := by
  apply Subset.antisymm (orbit_subset_of_mem S T hS hT)
  obtain ⟨⟨u,sw⟩,hu,rfl⟩:=mem_image.mp hT
  have hu' := (mem_product.mp hu).1
  obtain ⟨v,hv,he⟩:=unit_inverse u hu'
  apply orbit_subset_of_mem _ _ (act_subset u sw S hu' hS)
  refine mem_image.mpr ⟨(v,sw),mem_product.mpr ⟨hv,mem_univ _⟩,?_⟩
  change Act v sw (Act u sw S)=S
  rw [act_comp v u sw sw S hv hu' hS,he]
  cases sw <;> exact act_one S hS

#print axioms unit_comp
#print axioms unit_inverse
#print axioms fold_image_complement
#print axioms act_subset
#print axioms act_card
#print axioms act_comp
#print axioms self_mem_orbit
#print axioms orbit_equal_of_mem
end FiniteKeyOrbitAction33
