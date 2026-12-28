/- SPDX-License-Identifier: MIT -/
import HadwigerLean.Quantitative.MatchingApplication
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Sigma

namespace RationalMultiedges
open Finset HadwigerLean
variable {V E : Type*} [Fintype E]

def scale (L : ℕ) (w : E→ℚ) : ℕ := L * ∏ e, (w e).den

def multiplicity (L : ℕ) (w : E→ℚ) (e : E) : ℕ :=
    (scale L w / (w e).den) * (w e).num.toNat

theorem scale_pos (L : ℕ) (w : E→ℚ) (hL : 0<L) : 0<scale L w := by
  exact Nat.mul_pos hL (Finset.prod_pos fun e _=>(w e).den_pos)

theorem den_dvd_scale (L : ℕ) (w : E→ℚ) (e : E) : (w e).den∣scale L w := by
  unfold scale
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun e=> (w e).den) (mem_univ e)) L

/-- Exact rational denominator clearing on a finite family of weights. -/
theorem multiplicity_eq (L : ℕ) (w : E→ℚ) (hw : ∀ e,0≤w e) (e : E) :
    (multiplicity L w e:ℚ)=(scale L w:ℚ)*w e := by
  have hq := den_dvd_scale L w e
  have hden : ((w e).den:ℚ)≠0 := by exact_mod_cast (w e).den_nz
  have hnum : 0≤(w e).num := Rat.num_nonneg.mpr (hw e)
  have he : scale L w / (w e).den * (w e).den=scale L w := Nat.div_mul_cancel hq
  have he' : ((scale L w / (w e).den:ℕ):ℚ)*((w e).den:ℚ)=(scale L w:ℚ) := by exact_mod_cast he
  unfold multiplicity
  rw [Nat.cast_mul, show ((w e).num.toNat:ℚ) = ((w e).num:ℚ) by exact_mod_cast Int.toNat_of_nonneg hnum]
  calc
    _ = (scale L w:ℚ)*((w e).num:ℚ)/((w e).den:ℚ) := by
      apply (eq_div_iff hden).mpr
      linear_combination ((w e).num:ℚ)*he'
    _ = _ := by rw [mul_div_assoc,Rat.num_div_den]

abbrev Copy (L : ℕ) (w : E→ℚ) := Σ e:E,Fin (multiplicity L w e)

def expand (H : IndexedHypergraph V E) (L : ℕ) (w : E→ℚ) :
    IndexedHypergraph V (Copy L w) where
  vertices := H.vertices
  edges := H.edges.sigma (fun _=>univ)
  edge p := H.edge p.1
  edge_subset p hp := H.edge_subset p.1 (mem_sigma.mp hp).1

variable [DecidableEq V]

def weightedDegree (H : IndexedHypergraph V E) (w : E→ℚ) (v : V) : ℚ :=
    ∑ e ∈ H.edges.filter (fun e=> v∈H.edge e),w e

def weightedCodegree (H : IndexedHypergraph V E) (w : E→ℚ) (u v : V) : ℚ :=
    ∑ e ∈ H.edges.filter (fun e=>u∈H.edge e ∧ v∈H.edge e),w e

omit [DecidableEq V] in
theorem expanded_filter {P : E→Prop} [DecidablePred P]
    (H : IndexedHypergraph V E) (L : ℕ) (w : E→ℚ) :
    (expand H L w).edges.filter (fun p=>P p.1) =
      (H.edges.filter P).sigma (fun _=>univ) := by
  ext p
  simp [expand,mem_sigma]

theorem expand_degree (H : IndexedHypergraph V E) (L : ℕ) (w : E→ℚ) (hw : ∀ e,0≤w e) (v : V) :
    ((expand H L w).degree v:ℚ)=(scale L w:ℚ)*weightedDegree H w v := by
  unfold IndexedHypergraph.degree
  change (((expand H L w).edges.filter (fun p=>v∈H.edge p.1)).card:ℚ)=_
  rw [expanded_filter (P := fun e=>v∈H.edge e),card_sigma,Nat.cast_sum]
  simp only [card_univ,Fintype.card_fin,multiplicity_eq L w hw,weightedDegree,mul_sum]

theorem expand_codegree (H : IndexedHypergraph V E) (L : ℕ) (w : E→ℚ) (hw : ∀ e,0≤w e) (u v : V) :
    ((expand H L w).codegree u v:ℚ)=(scale L w:ℚ)*weightedCodegree H w u v := by
  unfold IndexedHypergraph.codegree
  change (((expand H L w).edges.filter (fun p=>u∈H.edge p.1 ∧ v∈H.edge p.1)).card:ℚ)=_
  rw [expanded_filter (P := fun e=>u∈H.edge e ∧ v∈H.edge e),card_sigma,Nat.cast_sum]
  simp only [card_univ,Fintype.card_fin,multiplicity_eq L w hw,weightedCodegree,mul_sum]

omit [DecidableEq V] in
theorem expand_uniform (H : IndexedHypergraph V E) (L : ℕ) (w : E→ℚ) {r : ℕ}
    (hr : H.IsUniform r) : (expand H L w).IsUniform r := by
  intro e he
  exact hr _ (mem_sigma.mp he).1

variable [DecidableEq E]

/-- Any matching of the indexed copies projects to a matching of original
edge occurrences, with exactly the same covered vertex set. -/
theorem project_matching (H : IndexedHypergraph V E) (L : ℕ) (w : E→ℚ)
    (M : Finset (Copy L w)) (hm : (expand H L w).IsMatching M) :
    H.IsMatching (M.image Sigma.fst) ∧ H.covered (M.image Sigma.fst)=(expand H L w).covered M := by
  constructor
  · refine ⟨?_,?_⟩
    · intro e he
      obtain ⟨p,hp,rfl⟩:=mem_image.mp he
      exact (mem_sigma.mp (hm.1 hp)).1
    · intro e he f hf hne
      obtain ⟨p,hp,rfl⟩:=mem_image.mp he
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hf
      exact hm.2 hp hq (fun h=>hne (congrArg Sigma.fst h))
  · ext v
    constructor
    · intro hv
      obtain ⟨e,he,hv⟩:=mem_biUnion.mp hv
      obtain ⟨p,hp,rfl⟩:=mem_image.mp he
      exact mem_biUnion.mpr ⟨p,hp,hv⟩
    · intro hv
      obtain ⟨p,hp,hv⟩:=mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨p.1,mem_image.mpr ⟨p,hp,rfl⟩,hv⟩

#print axioms scale_pos
#print axioms den_dvd_scale
#print axioms multiplicity_eq
#print axioms expand_degree
#print axioms expand_codegree
#print axioms expand_uniform
#print axioms project_matching
end RationalMultiedges
