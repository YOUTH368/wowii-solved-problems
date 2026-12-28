/- SPDX-License-Identifier: MIT -/
import ThreeSupportGrouping
import PrimePackingObstruction
import CompositeVariablePairPrimeThree
set_option maxHeartbeats 2000000


namespace ThreeSupportNecessity
open Finset CompositeReserveCompletion CompositePairingAssembly ThreeSupportPeel ThreeSupportInventory

/-- A paired family has at most half its members in any pairwise incompatible
support class. This applies to multis on a universe of size three. -/
theorem marked_capacity (s : ℕ → Finset ℕ) (X : Finset ℕ) (eps : ℕ)
    (h : Grouping s X eps) (P : ℕ→Prop) [DecidablePred P]
    (hr : ∀ a∈X,s a=∅ → ¬P a)
    (hp : ∀ a∈X,∀ b∈X, Disjoint (s a) (s b) → ¬(P a ∧ P b)) :
    (X.filter P).card≤X.card/2 := by
  obtain ⟨R,hR,_,hRu,A,B,hAB,hdis,e,he⟩ := h
  apply PrimePackingObstruction.packing_capacity X R A B P hR hAB hdis e
  · intro a ha
    exact hr a (hR ha) (hRu a ha)
  · intro a
    have ha : a.val∈A∪B := mem_union_left _ a.property
    have hb : (e a).val∈A∪B := mem_union_right _ (e a).property
    rw [hAB] at ha hb
    exact hp a.val (mem_sdiff.mp ha).1 (e a).val (mem_sdiff.mp hb).1 (he a)

theorem multi_capacity (s : ℕ → Finset ℕ) (X P : Finset ℕ) (eps : ℕ)
    (hP : P.card≤3) (hs : ∀ a∈X,s a⊆P)
    (h : Grouping s X eps) : (multis s X).card≤X.card/2 := by
  apply marked_capacity s X eps h (fun a=>2≤(s a).card)
  · intro a _ he
    simp [he]
  · intro a ha b hb hd ⟨ha2,hb2⟩
    have hcard := card_le_card (union_subset (hs a ha) (hs b hb))
    rw [card_union_of_disjoint hd] at hcard
    omega

/-- If all supports are contained in P, every member of the full-P support
class must be paired with a unit, not one of the reserved units. -/
theorem whole_support_unit_capacity (s : ℕ → Finset ℕ) (X P : Finset ℕ) (eps : ℕ)
    (hne : P≠∅) (hs : ∀ a∈X,s a⊆P) (h : Grouping s X eps) :
    (cls s X P).card + eps ≤ (units s X).card := by
  classical
  obtain ⟨R,hR,hRc,hRu,A,B,hAB,hdis,e,he⟩ := h
  have hAX : A⊆X := fun a ha => (mem_sdiff.mp (hAB ▸ mem_union_left B ha)).1
  have hBX : B⊆X := fun a ha => (mem_sdiff.mp (hAB ▸ mem_union_right A ha)).1
  have hAR : Disjoint A R := disjoint_left.mpr fun a ha hr =>
    (mem_sdiff.mp (hAB ▸ mem_union_left B ha)).2 hr
  have hBR : Disjoint B R := disjoint_left.mpr fun a ha hr =>
    (mem_sdiff.mp (hAB ▸ mem_union_right A ha)).2 hr
  have partner_unit (a b : ℕ) (hxb : b∈X) (hsa : s a=P) (hd : Disjoint (s a) (s b)) : s b=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    rw [hsa] at hd
    exact disjoint_left.mp hd (hs b hxb hv) hv
  let f : (cls s A P) → (units s B) := fun a =>
    let a' : A := ⟨a.val,(mem_filter.mp a.property).1⟩
    ⟨(e a').val,mem_filter.mpr ⟨(e a').property,
      partner_unit a.val (e a').val (hBX (e a').property) (mem_filter.mp a.property).2 (he a')⟩⟩
  have hf : Function.Injective f := by
    intro a b heq
    apply Subtype.ext
    have hh := congrArg Subtype.val heq
    exact congrArg (fun x : A => x.val) (e.injective (Subtype.ext hh))
  let g : (cls s B P) → (units s A) := fun b =>
    let b' : B := ⟨b.val,(mem_filter.mp b.property).1⟩
    let a := e.symm b'
    ⟨a.val,mem_filter.mpr ⟨a.property,
      partner_unit b.val a.val (hAX a.property) (mem_filter.mp b.property).2
        (by
          have hd := (he a).symm
          change Disjoint (s (e (e.symm b')).val) (s a.val) at hd
          rw [e.apply_symm_apply] at hd
          exact hd)⟩⟩
  have hg : Function.Injective g := by
    intro a b heq
    apply Subtype.ext
    have hh := congrArg Subtype.val heq
    exact congrArg (fun x : B => x.val) (e.symm.injective (Subtype.ext hh))
  have hfcard : (cls s A P).card≤(units s B).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hgcard : (cls s B P).card≤(units s A).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg
  have hF : cls s X P = cls s A P∪cls s B P := by
    ext a
    simp only [cls,mem_filter,mem_union]
    constructor
    · rintro ⟨ha,haP⟩
      have hnr : a∉R := fun hr=>hne (haP.symm.trans (hRu a hr))
      have hab : a∈A∪B := hAB.symm ▸ mem_sdiff.mpr ⟨ha,hnr⟩
      rcases mem_union.mp hab with hA|hB
      · exact Or.inl ⟨hA,haP⟩
      · exact Or.inr ⟨hB,haP⟩
    · rintro (⟨ha,heq⟩|⟨ha,heq⟩)
      · exact ⟨hAX ha,heq⟩
      · exact ⟨hBX ha,heq⟩
  have hFd : Disjoint (cls s A P) (cls s B P) := hdis.mono (cls_subset s A P) (cls_subset s B P)
  have hU : units s X = (units s A ∪ units s B)∪R := by
    ext a
    simp only [units,mem_filter,mem_union]
    constructor
    · rintro ⟨ha,haU⟩
      by_cases hR' : a∈R
      · exact Or.inr hR'
      · have hab : a∈A∪B := hAB.symm ▸ mem_sdiff.mpr ⟨ha,hR'⟩
        rcases mem_union.mp hab with hA|hB
        · exact Or.inl (Or.inl ⟨hA,haU⟩)
        · exact Or.inl (Or.inr ⟨hB,haU⟩)
    · rintro ((⟨ha,heq⟩|⟨ha,heq⟩)|hr)
      · exact ⟨hAX ha,heq⟩
      · exact ⟨hBX ha,heq⟩
      · exact ⟨hR hr,hRu a hr⟩
  have hUd : Disjoint (units s A) (units s B) := hdis.mono (filter_subset _ _) (filter_subset _ _)
  have hURd : Disjoint (units s A∪units s B) R :=
    disjoint_union_left.mpr ⟨hAR.mono_left (filter_subset _ _),hBR.mono_left (filter_subset _ _)⟩
  rw [hF,card_union_of_disjoint hFd,hU,card_union_of_disjoint hURd,card_union_of_disjoint hUd,hRc]
  omega

/-- Exact iff for finite supports on a three-element universe. The
conditions concern compatible pair/single-unit decomposition only. -/
theorem three_support_iff (s : ℕ → Finset ℕ) (X : Finset ℕ) (p q r : ℕ)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) (hs : ∀ a∈X,s a⊆{p,q,r}) :
    Grouping s X (X.card%2) ↔
    (∀ w∈({p,q,r}:Finset ℕ), (X.filter (fun a=>w∈s a)).card≤X.card/2) ∧
    (multis s X).card≤X.card/2 ∧
    C s X p q r 7+X.card%2≤(units s X).card := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro w _
      apply marked_capacity s X (X.card%2) h (fun a=>w∈s a)
      · intro a _ he; simp [he]
      · intro a _ b _ hd hpair
        exact disjoint_left.mp hd hpair.1 hpair.2
    · exact multi_capacity s X {p,q,r} _ (by simp [hpq,hpr,hqr,card_insert_of_notMem]) hs h
    · exact whole_support_unit_capacity s X {p,q,r} _ (by simp) hs h
  · rintro ⟨hpr',hm,hu⟩
    exact ThreeSupportGrouping.three_support_sufficient s X p q r hpq hpr hqr hs hpr' hm hu

#print axioms marked_capacity
#print axioms multi_capacity
#print axioms whole_support_unit_capacity
#print axioms three_support_iff
end ThreeSupportNecessity


namespace ThreePrimeGrouping
open Finset ThreeSupportPeel ThreeSupportInventory CompositeSupportBridge
open CompositeVariablePairCapacity CompositeReserveCompletion CompositePairingAssembly

/-- Exact support-capacity criterion for any finite positive-length family whose
modulus has precisely the three distinct indicated prime factors. -/
theorem three_prime_grouping_iff (n p q r : ℕ) (X : Finset ℕ)
    (hn : n≠0) (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (hP : n.primeFactors=({p,q,r}:Finset ℕ)) :
    CoprimeGrouping n X ↔ PrimeCapacity n X ∧
      (multis (support n.primeFactors) X).card≤X.card/2 ∧
      (cls (support n.primeFactors) X n.primeFactors).card+X.card%2≤(units (support n.primeFactors) X).card := by
  have hPd : ∀ a,a∈n.primeFactors↔a.Prime∧a∣n := fun _=>Nat.mem_primeFactors_of_ne_zero hn
  have hs : ∀ a∈X, support n.primeFactors a⊆{p,q,r} := by
    intro a _
    rw [←hP]
    exact filter_subset _ _
  have hgroup : CoprimeGrouping n X ↔ Grouping (support n.primeFactors) X (X.card%2) := by
    constructor
    · rintro ⟨R,A,B,hR,hRc,hRu,hAB,hdis,e,he⟩
      exact ⟨R,hR,hRc,fun a ha => (coprime_iff_empty _ hPd).mp (hRu a ha),
        A,B,hAB,hdis,e,fun a => (gcd_eq_one_iff_disjoint _ hPd).mp (he a)⟩
    · rintro ⟨R,hR,hRc,hRu,A,B,hAB,hdis,e,he⟩
      exact ⟨R,A,B,hR,hRc,fun a ha => (coprime_iff_empty _ hPd).mpr (hRu a ha),
        hAB,hdis,e,fun a => (gcd_eq_one_iff_disjoint _ hPd).mpr (he a)⟩
  rw [hgroup,ThreeSupportNecessity.three_support_iff (support n.primeFactors) X p q r hpq hpr hqr hs]
  have hcap : (∀ w∈({p,q,r}:Finset ℕ), (X.filter (fun a=>w∈support n.primeFactors a)).card≤X.card/2) ↔ PrimeCapacity n X := by
    rw [←hP]
    unfold PrimeCapacity
    constructor <;> intro h w hw <;> have hh := h w hw <;> simpa [support,hw] using hh
  rw [hcap]
  have he : C (support n.primeFactors) X p q r 7=(cls (support n.primeFactors) X n.primeFactors).card := by
    unfold C
    rw [hP]
    rfl
  rw [he]

#print axioms three_prime_grouping_iff
end ThreePrimeGrouping


namespace ThreePrimeGrouping
open Finset ThreeSupportPeel ThreeSupportInventory CompositeSupportBridge
open CompositeVariablePairCapacity CompositeReserveCompletion CompositePairingAssembly

theorem odd_distinct_prime_product (k p q : ℕ)
    (hp : p∈(4*k+1).primeFactors) (hq : q∈(4*k+1).primeFactors) (hne : p≠q) : 15≤p*q := by
  have hp1 := (Nat.mem_primeFactors.mp hp).1.two_le
  have hq1 := (Nat.mem_primeFactors.mp hq).1.two_le
  have hp2 := (CompositePrimeSupportBound.odd_modulus_prime_factor k p hp).2
  have hq2 := (CompositePrimeSupportBound.odd_modulus_prime_factor k q hq).2
  have hp3 : 3≤p := by omega
  have hq3 : 3≤q := by omega
  by_cases hp5 : 5≤p
  · exact Nat.mul_le_mul hp5 hq3
  · have hq5 : 5≤q := by omega
    exact Nat.mul_le_mul hp3 hq5

/-- In the reduced positive-direction range multi-support capacity is automatic
for three distinct primes (each pair product is at least fifteen). -/
theorem three_multi_capacity (k p q r : ℕ) (X : Finset ℕ)
    (hk : X.card=k) (hX : X⊆Icc 1 (2*k))
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (hP : (4*k+1).primeFactors=({p,q,r}:Finset ℕ)) :
    (multis (support (4*k+1).primeFactors) X).card≤X.card/2 := by
  let P := (4*k+1).primeFactors
  let F := fun m => X.filter (fun a=>m∣a)
  have hp : p∈P := by dsimp [P]; rw [hP]; simp
  have hq : q∈P := by dsimp [P]; rw [hP]; simp
  have hr : r∈P := by dsimp [P]; rw [hP]; simp
  have hprod (x y : ℕ) (hx : x∈P) (hy : y∈P) (hxy : x≠y) : ∀ a,x∣a → y∣a → x*y∣a := by
    intro a hxd hyd
    have hpx := (Nat.mem_primeFactors.mp hx).1
    have hpy := (Nat.mem_primeFactors.mp hy).1
    have hc : x.Coprime y := hpx.coprime_iff_not_dvd.mpr (fun hd=>
      hxy ((Nat.dvd_prime hpy).mp hd |>.resolve_left hpx.ne_one))
    exact hc.mul_dvd_of_dvd_of_dvd hxd hyd
  have hs : multis (support P) X⊆F (p*q) ∪ F (p*r) ∪ F (q*r) := by
    intro a ha
    obtain ⟨haX,hm⟩ := mem_filter.mp ha
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1<(support P a).card by omega)
    have hiP := (mem_filter.mp hi).1
    have hjP := (mem_filter.mp hj).1
    have hid := (mem_filter.mp hi).2
    have hjd := (mem_filter.mp hj).2
    change i∈(4*k+1).primeFactors at hiP
    change j∈(4*k+1).primeFactors at hjP
    rw [hP] at hiP hjP
    simp only [mem_insert,mem_singleton] at hiP hjP
    rcases hiP with he1|he1|he1 <;> rcases hjP with he2|he2|he2
    all_goals rw [he1] at hid; rw [he2] at hjd
    all_goals try exact False.elim (hij (he1.trans he2.symm))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨haX,hprod p q hp hq hpq a hid hjd⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨haX,hprod p r hp hr hpr a hid hjd⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨haX,hprod p q hp hq hpq a hjd hid⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨haX,hprod q r hq hr hqr a hid hjd⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨haX,hprod p r hp hr hpr a hjd hid⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨haX,hprod q r hq hr hqr a hjd hid⟩)
  have hv (m : ℕ) (hm : 15 ≤ m) : (F m).card≤(2*k)/15 :=
    (CompositeOrdinaryCriterion.divisor_card_bound hX m).trans
      (Nat.div_le_div_left hm (by decide))
  have hpqb := hv (p*q) (odd_distinct_prime_product k p q hp hq hpq)
  have hprb := hv (p*r) (odd_distinct_prime_product k p r hp hr hpr)
  have hqrb := hv (q*r) (odd_distinct_prime_product k q r hq hr hqr)
  have hcb := card_le_card hs
  have hu1 := card_union_le (F (p*q)) (F (p*r))
  have hu2 := card_union_le (F (p*q)∪F (p*r)) (F (q*r))
  change (multis (support P) X).card≤X.card/2
  omega

theorem three_prime_reduced_iff (k p q r : ℕ) (X : Finset ℕ)
    (hk : X.card=k) (hX : X⊆Icc 1 (2*k))
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (hP : (4*k+1).primeFactors=({p,q,r}:Finset ℕ)) :
    CoprimeGrouping (4*k+1) X ↔
      (3∣4*k+1 → (X.filter (fun a=>3∣a)).card≤k/2) ∧
      (cls (support (4*k+1).primeFactors) X (4*k+1).primeFactors).card+X.card%2
        ≤(units (support (4*k+1).primeFactors) X).card := by
  rw [three_prime_grouping_iff (4*k+1) p q r X (by omega) hpq hpr hqr hP,
    CompositeVariablePairPrimeThree.prime_capacity_iff_three k X hX hk]
  have hm := three_multi_capacity k p q r X hk hX hpq hpr hqr hP
  tauto

#print axioms odd_distinct_prime_product
#print axioms three_multi_capacity
#print axioms three_prime_reduced_iff
end ThreePrimeGrouping
namespace ThreePrimeActual
open Finset CompositeVariablePairCapacity CompositeVariablePairGraph
open CompositeSupportBridge CompositeReserveCompletion ThreeSupportPeel
open CompositeBroadSignedFamily CompositeSignedEvenKey CompositeSafeSwapCount
open CompositeIsolatedRankLayers CompositeOddPowerSwapCount EPGGraph EPGHole CompositeAbstractKeyedEPG OddEPG EvenEPG

theorem three_prime_even_actual (h p q r : ℕ) (sw : ℤ→Bool) (hh : 1≤h)
    (ha : admissibleDependent h sw)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (hP : (4*(2*h)+1).primeFactors=({p,q,r}:Finset ℕ))
    (hc : ∀ b, PrimeCapacity (4*(2*h)+1) (evenLayerSet h sw b) ∧
       (multis (support (4*(2*h)+1).primeFactors) (evenLayerSet h sw b)).card≤(evenLayerSet h sw b).card/2 ∧
       (cls (support (4*(2*h)+1).primeFactors) (evenLayerSet h sw b) (4*(2*h)+1).primeFactors).card+
         (evenLayerSet h sw b).card%2≤(units (support (4*(2*h)+1).primeFactors) (evenLayerSet h sw b)).card) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) (2*(2*h)+1) :=
  grouped_even_actual h sw hh ha (fun b=>(ThreePrimeGrouping.three_prime_grouping_iff _ p q r _ (by omega) hpq hpr hqr hP).mpr (hc b))

theorem three_prime_odd_actual (k p q r : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (T : Finset ℕ) (h0 : 0∉T) (hS : ∀ i∈T,oddAllowed k (i:ℤ))
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (hP : (4*k+1).primeFactors=({p,q,r}:Finset ℕ))
    (hc : ∀ b, PrimeCapacity (4*k+1) (oddLayerSet k T b) ∧
       (multis (support (4*k+1).primeFactors) (oddLayerSet k T b)).card≤(oddLayerSet k T b).card/2 ∧
       (cls (support (4*k+1).primeFactors) (oddLayerSet k T b) (4*k+1).primeFactors).card+
         (oddLayerSet k T b).card%2≤(units (support (4*k+1).primeFactors) (oddLayerSet k T b)).card) :
    HasChromaticIndex (extendedPetersen (oddSafeLayer k T)) (2*k+1) :=
  grouped_odd_actual k hk hodd T h0
    (fun b=>(ThreePrimeGrouping.three_prime_grouping_iff _ p q r _ (by omega) hpq hpr hqr hP).mpr (hc b)) hS

#print axioms three_prime_even_actual
#print axioms three_prime_odd_actual
end ThreePrimeActual
