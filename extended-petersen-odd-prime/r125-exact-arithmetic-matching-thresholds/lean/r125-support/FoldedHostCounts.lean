/- SPDX-License-Identifier: MIT -/
import FoldedHost
namespace FoldedHostCounts
open Finset SimpleGraph PrimeSupportCounts FoldedHost BlowupComponents BlowupBounds
noncomputable section

def iso (T : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  T.filter (fun A => ∀ B∈T, ¬Disjoint A B)

def coeff (P : Finset ℕ) (T : Finset (Finset ℕ)) : ℕ :=
  (∑ A∈T,weight P A)+(∑ A∈iso T,weight P A)

def sat {P : Finset ℕ} {m : ℕ} (T : Finset (Finset ℕ)) : Set (V P m) :=
  {x | typ x∈T}

theorem sat_card {P : Finset ℕ} {m : ℕ} (T : Finset (Finset ℕ)) :
    (sat T : Set (V P m)).ncard = ∑ A∈T,(fiber A : Set (V P m)).ncard := by
  classical
  let f : Finset ℕ → Finset (V P m) := fun A => (Set.toFinite (fiber A : Set (V P m))).toFinset
  have he : (sat T : Set (V P m)) = ↑(T.biUnion f) := by
    ext x
    simp only [sat,Set.mem_ofPred_eq,Finset.mem_coe,mem_biUnion]
    constructor
    · intro h
      exact ⟨typ x,h,by simp [f,fiber]⟩
    · rintro ⟨A,hA,hx⟩
      have hh : typ x=A := by simpa [f,fiber] using hx
      rwa [hh]
  rw [he,Set.ncard_coe_finset,card_biUnion]
  · apply Finset.sum_congr rfl
    intro A _
    exact (Set.ncard_eq_toFinset_card (fiber A : Set (V P m))).symm
  · intro A ha B hb hab
    change Disjoint (f A) (f B)
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 : typ x=A := by simpa [f,fiber] using hx
    have h2 : typ x=B := by simpa [f,fiber] using hy
    exact hab (h1.symm.trans h2)

theorem sat_formula {P : Finset ℕ} {m : ℕ} (T : Finset (Finset ℕ))
    (hp : ∀ p∈P,p.Prime) (hT : ∀ A∈T,A⊆P)
    (ho : Odd (prodP P*m)) (hm : 3 ≤ m) :
    2*(sat T : Set (V P m)).ncard + (if P∈T then 1 else 0) =
      m*∑ A∈T,weight P A := by
  have hf (A : Finset ℕ) (ha : A∈T) :
      2*(fiber A : Set (V P m)).ncard + (if A=P then 1 else 0) = m*weight P A := by
    have h := fiber_count (m:=m) hp (hT A ha) ho
    have hw : 0<weight P A := by
      apply Finset.prod_pos
      intro p h
      have := (hp p (mem_sdiff.mp h).1).two_le
      omega
    have hh : m ≤ m*weight P A := by
      simpa using Nat.mul_le_mul_left m (show 1≤weight P A by omega)
    by_cases e : A=P
    · simp only [if_pos e] at h ⊢
      omega
    · simp only [if_neg e] at h ⊢
      omega
  rw [sat_card,Finset.mul_sum,Finset.mul_sum]
  have he := Finset.sum_congr rfl hf
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq'] at he
  exact he

theorem full_iso {P : Finset ℕ} {T : Finset (Finset ℕ)}
    (hT : ∀ A∈T,A⊆P ∧ A.Nonempty) : P∈iso T ↔ P∈T := by
  simp only [iso,mem_filter]
  constructor
  · exact And.left
  · intro hp
    refine ⟨hp,fun B hb hd => ?_⟩
    obtain ⟨p,hp'⟩ := (hT B hb).2
    exact disjoint_left.mp hd ((hT B hb).1 hp') hp'

theorem paired_sat_formula {P : Finset ℕ} {m : ℕ} (T : Finset (Finset ℕ))
    (hp : ∀ p∈P,p.Prime) (hT : ∀ A∈T,A⊆P ∧ A.Nonempty)
    (ho : Odd (prodP P*m)) (hm : 3 ≤ m) :
    2*((sat T : Set (V P m)).ncard+(sat (iso T) : Set (V P m)).ncard) +
      2*(if P∈T then 1 else 0) = m*coeff P T := by
  have h1 := sat_formula T hp (fun A h=> (hT A h).1) ho hm
  have h2 := sat_formula (iso T) hp (fun A h => (hT A (mem_filter.mp h).1).1) ho hm
  simp only [full_iso hT] at h2
  simp only [coeff,Nat.mul_add]
  omega

theorem iso_mem_iff {T : Finset (Finset ℕ)} (hT : ∀ A∈T,A.Nonempty) (A : T) :
    A.val∈iso T ↔ Isolated (TypeGraph.graph T hT) A := by
  simp only [iso,mem_filter,A.prop,true_and,Isolated]
  constructor
  · intro h B
    exact h B.val B.prop
  · intro h B hb
    exact h ⟨B,hb⟩

theorem active_subsets {P : Finset ℕ} {m : ℕ} {W : Set (V P m)}
    (hW : W⊆nonunits P m) : ∀ A∈active W,A⊆P ∧ A.Nonempty := by
  intro A ha
  obtain ⟨x,hx,rfl⟩ := active_mem.mp ha
  exact ⟨typ_subset x,hW hx⟩

theorem W_subset_sat {P : Finset ℕ} {m : ℕ} (W : Set (V P m)) :
    W⊆sat (active W) := fun x hx => active_mem.mpr ⟨x,hx,rfl⟩

theorem isoVerts_image {P : Finset ℕ} {m : ℕ} (W : Set (V P m))
    (hW : W⊆nonunits P m) :
    Subtype.val '' (isoVerts (TypeGraph.graph (active W) (active_nonempty hW)) (activeMap W)) =
      W ∩ sat (iso (active W)) := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.prop,(iso_mem_iff (active_nonempty hW) (activeMap W a)).mpr ha⟩
  · rintro ⟨hx,hi⟩
    exact ⟨⟨x,hx⟩,(iso_mem_iff (active_nonempty hW) (activeMap W ⟨x,hx⟩)).mp hi,rfl⟩

theorem isoVerts_card {P : Finset ℕ} {m : ℕ} (W : Set (V P m))
    (hW : W⊆nonunits P m) :
    (isoVerts (TypeGraph.graph (active W) (active_nonempty hW)) (activeMap W)).ncard =
      (W ∩ sat (iso (active W))).ncard := by
  rw [← isoVerts_image W hW,Set.ncard_image_of_injective _ Subtype.val_injective]

theorem active_sat {P : Finset ℕ} {m : ℕ} (T : Finset (Finset ℕ))
    (hp : ∀ p∈P,p.Prime) (hT : ∀ A∈T,A⊆P)
    (ho : Odd (prodP P*m)) (hm : 3 ≤ m) :
    active (sat T : Set (V P m))=T := by
  ext A
  rw [active_mem]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro ha
    obtain ⟨x,hx⟩ := fiber_nonempty hp (hT A ha) ho hm
    exact ⟨x,by change typ x∈T; rw [show typ x=A from hx]; exact ha,hx⟩

#print axioms sat_card
#print axioms sat_formula
#print axioms full_iso
#print axioms paired_sat_formula
#print axioms iso_mem_iff
#print axioms active_subsets
#print axioms isoVerts_card
#print axioms active_sat
end
end FoldedHostCounts
