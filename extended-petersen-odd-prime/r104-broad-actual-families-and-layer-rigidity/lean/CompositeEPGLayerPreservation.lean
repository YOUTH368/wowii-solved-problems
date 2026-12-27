/- SPDX-License-Identifier: MIT -/
import CompositePrismCut
import CompositeIsomorphismQuotient
import ExtendedPetersenDegree

namespace CompositeEPGLayerPreservation
open Finset EPGOrbit EPGGraph CompositePrismCut CompositeIsomorphismQuotient CompositeMultiplierCandidates
abbrev V (k : ℕ) := ZMod (4*k+1)

def horiz {k:ℕ} (R : Finset (V k)) (b : Bool) (x y : V k) : Prop :=
  y-x∈sideLengths R b ∨ x-y∈sideLengths R b

theorem horiz_cover (k:ℕ) (R:Finset (V k)) (x y:V k) (hxy:x≠y) (b:Bool) :
    horiz R b x y ∨ horiz R (!b) x y := by
  have hh := (positiveLengths_complete_iff (n:=4*k+1) (by omega) x y).mpr hxy
  rw [edgeCover_mem_iff] at hh
  rcases hh with ha|ha
  · by_cases h : y-x∈R
    · cases b <;> simp [horiz,sideLengths,h]
    · have he:y-x∈otherLengths R:=mem_sdiff.mpr ⟨ha,h⟩
      cases b <;> simp [horiz,sideLengths,he]
  · by_cases h : x-y∈R
    · cases b <;> simp [horiz,sideLengths,h]
    · have he:x-y∈otherLengths R:=mem_sdiff.mpr ⟨ha,h⟩
      cases b <;> simp [horiz,sideLengths,he]

theorem horiz_symm {k:ℕ} (R:Finset (V k)) (b:Bool) (x y:V k) :
    horiz R b x y→horiz R b y x := Or.symm

theorem horiz_loop {k:ℕ} (R:Finset (V k)) (hR:R⊆positiveLengths (4*k+1)) (b:Bool) (x:V k) :
    ¬horiz R b x x := by
  simp only [horiz,sub_self,or_self]
  intro h
  exact sideLengths_noOpposite hR b 0 h (by simpa using h)

theorem horiz_degree (k:ℕ) (R:Finset (V k)) (hR:R⊆positiveLengths (4*k+1)) (hc:R.card=k)
    (b:Bool) (x:V k) : (nbrs (horiz R) b x).card=2*k := by
  classical
  have he : (nbrs (horiz R) b x).image (fun y=>(b,y))=horizontalNeighbors (sideLengths R b) b x := by
    ext ⟨c,y⟩
    rw [horizontalNeighbors_mem_iff]
    constructor
    · intro h
      obtain ⟨z,hz,he⟩ := mem_image.mp h
      have hbc := congrArg Prod.fst he
      have hzy : z=y := congrArg Prod.snd he
      exact ⟨hbc,hzy ▸ (nbrs_mem _ _ _ _).mp hz⟩
    · rintro ⟨rfl,h⟩
      exact mem_image.mpr ⟨y,(nbrs_mem _ _ _ _).mpr h,rfl⟩
  rw [←card_image_of_injective (f:=fun y=>(b,y)) _ (fun u v h=>congrArg Prod.snd h),he,
      horizontalNeighbors_card _ (sideLengths_noOpposite hR b)]
  cases b
  · simp [sideLengths,hc]
  · simp only [sideLengths,otherLengths,card_sdiff_of_subset hR,card_positiveLengths,hc]
    omega

theorem horiz_prism_adj {k:ℕ} (R:Finset (V k)) (hR:R⊆positiveLengths (4*k+1))
    (v w : Bool×V k) : prismAdj (horiz R) v w ↔ (extendedPetersen R).Adj v w := by
  rcases v with ⟨b,x⟩;rcases w with ⟨c,y⟩
  exact (extendedPetersen_adj_iff hR b c x y).symm

theorem iso_cut_one {k:ℕ} (R S:Finset (V k)) (hR:R⊆positiveLengths (4*k+1))
    (hS:S⊆positiveLengths (4*k+1)) (e:extendedPetersen R ≃g extendedPetersen S) :
    OneCross (horiz R) (fun v=>(e v).1) := by
  intro v w z hw hz hfw hfz
  have hwa := e.map_adj_iff.mpr ((horiz_prism_adj R hR v w).mp hw)
  have hza := e.map_adj_iff.mpr ((horiz_prism_adj R hR v z).mp hz)
  have hew := (extendedPetersen_adj_iff hS (e v).1 (e w).1 (e v).2 (e w).2).mp hwa
  have hez := (extendedPetersen_adj_iff hS (e v).1 (e z).1 (e v).2 (e z).2).mp hza
  have hew' := hew.resolve_left (fun h=>hfw h.1)
  have hez' := hez.resolve_left (fun h=>hfz h.1)
  apply e.injective
  apply Prod.ext
  · cases h1:(e v).1 <;> cases h2:(e w).1 <;> cases h3:(e z).1 <;> simp_all
  · exact hew'.2.symm.trans hez'.2

theorem iso_layer_orientation (k:ℕ) (hk:2 ≤ k) (R S:Finset (V k))
    (hR:R⊆positiveLengths (4*k+1)) (hS:S⊆positiveLengths (4*k+1)) (hc:R.card=k)
    (e:extendedPetersen R ≃g extendedPetersen S) :
    ∃ q:Bool,∀ x:V k,(e (false,x)).1=q ∧ (e (true,x)).1= !q := by
  have hnon : ∃ v w,(e v).1≠(e w).1 := by
    obtain ⟨v,hv⟩ := e.surjective (false,0)
    obtain ⟨w,hw⟩ := e.surjective (true,0)
    exact ⟨v,w,by rw [hv,hw];simp⟩
  exact unique_layer_cut (2*k) (iso_cut_one R S hR hS e) (horiz_cover k R)
    (horiz_symm R) (horiz_loop R hR) (horiz_degree k R hR hc) (by omega)
    (by rw [ZMod.card];omega) hnon


/-- Actual circulant graph on one layer (no spokes). -/
def circulantGraph {k:ℕ} (R:Finset (V k)) (hR:R⊆positiveLengths (4*k+1)) : SimpleGraph (V k) where
  Adj x y := y-x∈R ∨ x-y∈R
  symm := ⟨fun _ _ h=>Or.symm h⟩
  loopless := by
    constructor
    intro x h
    exact horiz_loop R hR false x h

theorem induced_layer_iso (k:ℕ) (R S:Finset (V k))
    (hR:R⊆positiveLengths (4*k+1)) (hS:S⊆positiveLengths (4*k+1))
    (e:extendedPetersen R ≃g extendedPetersen S) (q:Bool)
    (hq:∀ x:V k,(e (false,x)).1=q ∧ (e (true,x)).1= !q) :
    Nonempty (circulantGraph R hR ≃g circulantGraph (sideLengths S q) (sideLengths_subset hS q)) := by
  classical
  let g : V k→V k := fun x=>(e (false,x)).2
  have hg : Function.Bijective g := by
    constructor
    · intro x y he
      have heq:e (false,x)=e (false,y) := Prod.ext ((hq x).1.trans (hq y).1.symm) he
      exact congrArg Prod.snd (e.injective heq)
    · intro y
      obtain ⟨⟨b,x⟩,he⟩ := e.surjective (q,y)
      cases b
      · exact ⟨x,congrArg Prod.snd he⟩
      · have hf:(e (true,x)).1=q := congrArg Prod.fst he
        have hh:(!q)=q := (hq x).2.symm.trans hf
        cases q <;> simp at hh
  refine ⟨{ toEquiv:=Equiv.ofBijective g hg, map_rel_iff':=?_ }⟩
  intro x y
  have hx:e (false,x)=(q,g x) := Prod.ext (hq x).1 rfl
  have hy:e (false,y)=(q,g y) := Prod.ext (hq y).1 rfl
  have he := e.map_adj_iff (v:=(false,x)) (w:=(false,y))
  rw [hx,hy,extendedPetersen_adj_iff hS,extendedPetersen_adj_iff hR] at he
  simpa [circulantGraph,sideLengths] using he

/-- Only the classical circulant multiplier classification is assumed
in this property; the EPG-specific layer reduction is proved separately. -/
def CirculantMultiplierProperty (k : ℕ) : Prop :=
  ∀ (R S:Finset (V k)) (hR:R⊆positiveLengths (4*k+1)) (hS:S⊆positiveLengths (4*k+1)),
    R.card=k → S.card=k → Nonempty (circulantGraph R hR ≃g circulantGraph S hS) →
    ∃ u : (V k)ˣ,S=multiplierSet u R

theorem hr_from_circulant (k:ℕ) (hk:2 ≤ k) (hM:CirculantMultiplierProperty k) :
    HRMultiplierProperty (4*k+1) k := by
  intro R S hR hS hcR hcS ⟨e⟩
  obtain ⟨q,hq⟩ := iso_layer_orientation k hk R S hR hS hcR e
  have hcard:(sideLengths S q).card=k := by
    cases q
    · simpa [sideLengths] using hcS
    · simp only [sideLengths,otherLengths,card_sdiff_of_subset hS,card_positiveLengths,hcS]
      omega
  obtain ⟨u,hu⟩ := hM R (sideLengths S q) hR (sideLengths_subset hS q) hcR hcard
    (induced_layer_iso k R S hR hS e q hq)
  refine ⟨u,q,?_⟩
  cases q
  · exact hu
  · change positiveLengths (4*k+1) \ S=multiplierSet u R at hu
    change S=positiveLengths (4*k+1) \ multiplierSet u R
    rw [←hu,Finset.sdiff_sdiff_eq_self hS]

#print axioms horiz_cover
#print axioms horiz_symm
#print axioms horiz_loop
#print axioms horiz_degree
#print axioms horiz_prism_adj
#print axioms iso_cut_one
#print axioms iso_layer_orientation
#print axioms induced_layer_iso
#print axioms hr_from_circulant
end CompositeEPGLayerPreservation
