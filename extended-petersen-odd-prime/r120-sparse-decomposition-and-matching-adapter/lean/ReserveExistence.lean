/- SPDX-License-Identifier: MIT -/
import ReserveTail
import ReserveRepair

namespace ReserveExistence
open Finset ReserveMoment ReserveTail ReserveRepair

variable {Ω G T : Type*} [Fintype Ω] [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T]

noncomputable def p0 : ℝ := 1/128
noncomputable def c0 : ℝ := p0^8/256

def markSet (mark : Ω→G→Bool) (ω : Ω) : Finset G := univ.filter (fun g=>mark ω g=true)

omit [AddCommGroup G] [DecidableEq G] in
theorem markSet_size_avg (w : Ω→ℝ) (p : ℝ) (mark : Ω→G→Bool)
    (joint : ∀ A : Finset G,avg w (indicator A mark)=p^A.card) :
    avg w (fun ω=>((markSet mark ω).card:ℝ))=p*Fintype.card G := by
  classical
  have hsize (ω : Ω) : ((markSet mark ω).card:ℝ)=∑ g : G,indicator {g} mark ω := by
    simp [markSet,indicator,sum_boole]
  simp_rw [hsize]
  rw [avg_sum]
  simp_rw [joint,card_singleton,pow_one]
  simp [mul_comm]

omit [DecidableEq G] in
theorem prob_large_reserve (w : Ω→ℝ) (mark : Ω→G→Bool) (hw : ∀ ω,0≤w ω)
    (joint : ∀ A : Finset G,avg w (indicator A mark)=p0^A.card) (_hn : 0<Fintype.card G) :
    prob w (fun ω=>(Fintype.card G:ℝ)/32<((markSet mark ω).card:ℝ))≤1/4 := by
  classical
  have hpoint (ω : Ω) : ((Fintype.card G:ℝ)/32)*
      (if (Fintype.card G:ℝ)/32<((markSet mark ω).card:ℝ) then 1 else 0)≤((markSet mark ω).card:ℝ) := by
    split
    · simp only [mul_one]; linarith
    · simp only [mul_zero]; positivity
  have h1 := avg_mono w _ _ hw hpoint
  rw [avg_const_mul,markSet_size_avg w p0 mark joint] at h1
  change ((Fintype.card G:ℝ)/32)*prob w _≤p0*Fintype.card G at h1
  have hpos : 0<(Fintype.card G:ℝ)/32 := by positivity
  apply (le_of_mul_le_mul_left _ hpos)
  calc
    _ ≤ p0*Fintype.card G := h1
    _ = _ := by unfold p0;ring

theorem prob_small_success (w : Ω→ℝ) (mark : Ω→G→Bool) (hw : ∀ ω,0≤w ω)
    (joint : ∀ A : Finset G,avg w (indicator A mark)=p0^A.card)
    (Q B : Finset G) (hQ : Q.card≤8)
    (hd : ∀ a∈B,∀ b∈B,a≠b→Disjoint (shifted a Q) (shifted b Q))
    (hDensity : Fintype.card G≤64*B.card) :
    prob w (fun ω=>(successCount B (fun a=>shifted a Q) mark ω:ℝ)<c0*Fintype.card G)≤
      Real.exp (-c0*Fintype.card G) := by
  have hp0 : 0≤p0 := by unfold p0;norm_num
  have hp1 : p0≤1 := by unfold p0;norm_num
  have hq : ∀ a∈B,p0^8≤p0^(shifted a Q).card := by
    intro a _
    rw [shifted_card]
    exact pow_le_pow_of_le_one hp0 hp1 hQ
  have he := success_lower_tail w p0 (p0^8) (c0*Fintype.card G) mark hw joint B
    (fun a=>shifted a Q) hd hp0 hp1 hq
  refine he.trans (Real.exp_le_exp.mpr ?_)
  have hD : (Fintype.card G:ℝ)≤64*B.card := by exact_mod_cast hDensity
  have hqpos : 0≤p0^8 := pow_nonneg hp0 _
  unfold c0
  nlinarith [mul_le_mul_of_nonneg_left hD hqpos]

omit [Fintype Ω] [Fintype G] in
theorem success_count_subset (B A Q R : Finset G) (mark : Ω→G→Bool) (ω : Ω)
    (hBA : B⊆A) (hR : ∀ z,mark ω z=true → z∈R) :
    successCount B (fun a=>shifted a Q) mark ω≤(A.filter (fun a=>shifted a Q⊆R)).card := by
  unfold successCount
  apply card_le_card
  intro a ha
  obtain ⟨hB,hMark⟩:=mem_filter.mp ha
  exact mem_filter.mpr ⟨hBA hB,fun z hz=>hR z (hMark z hz)⟩

omit [DecidableEq T] in
/-- No independent-distribution implementation is assumed here: only
the normalized nonnegative finite weights and joint all-marked moments.
The numerical threshold makes the union of all bad events have mass <1. -/
theorem reserve_exists_from_joint (w : Ω→ℝ) (mark : Ω→G→Bool)
    (hw : ∀ ω,0≤w ω) (hw1 : ∑ ω,w ω=1)
    (joint : ∀ A : Finset G,avg w (indicator A mark)=p0^A.card)
    (Q : T→Finset G) (hQ : ∀ t,(Q t).card≤8)
    (hn : 0<Fintype.card G)
    (hTag : (Fintype.card T:ℝ)*Real.exp (-c0*Fintype.card G)<3/4) :
    ∃ R : Finset G, (R.card:ℝ)≤(Fintype.card G:ℝ)/32 ∧
      ∀ t,c0*Fintype.card G≤((univ.filter (fun a=>shifted a (Q t)⊆R)).card:ℝ) := by
  classical
  have htrans (t : T) := disjoint_translates_density (Q t) (univ : Finset G) (hQ t)
  choose B hB hDensity hDisjoint using htrans
  have hDensity' (t : T) : Fintype.card G≤64*(B t).card := by simpa using hDensity t
  let badSize : Ω→Prop := fun ω=>(Fintype.card G:ℝ)/32<((markSet mark ω).card:ℝ)
  let badTag : T→Ω→Prop := fun t ω=>(successCount (B t) (fun a=>shifted a (Q t)) mark ω:ℝ)<c0*Fintype.card G
  have hSize : prob w badSize≤1/4 := prob_large_reserve w mark hw joint hn
  have hTagProb (t : T) : prob w (badTag t)≤Real.exp (-c0*Fintype.card G) :=
    prob_small_success w mark hw joint (Q t) (B t) (hQ t) (hDisjoint t) (hDensity' t)
  have hGood : ∃ ω, ¬badSize ω ∧ ∀ t,¬badTag t ω := by
    by_contra hnone
    have hall (ω : Ω) : badSize ω ∨ ∃ t,badTag t ω := by
      by_cases h : badSize ω
      · exact Or.inl h
      · right
        by_contra ht
        exact hnone ⟨ω,h,fun t h=>ht ⟨t,h⟩⟩
    have hpoint (ω : Ω) : (1:ℝ) ≤
         (if badSize ω then 1 else 0)+∑ t : T,(if badTag t ω then 1 else 0) := by
      have hN : ∀ t : T,0≤(if badTag t ω then (1:ℝ) else 0) := by intro t;split <;> norm_num
      have hSum := sum_nonneg (fun t (_:t∈(univ:Finset T))=>hN t)
      rcases hall ω with h|⟨t,ht⟩
      · rw [if_pos h]; linarith
      · have hle : (if badTag t ω then (1:ℝ) else 0)≤∑ t : T,(if badTag t ω then 1 else 0) :=
          single_le_sum (fun j _=>hN j) (mem_univ t)
        rw [if_pos ht] at hle
        split <;> linarith
    have h1 := avg_mono w _ _ hw hpoint
    rw [avg_const w 1 hw1] at h1
    have hEq : avg w (fun ω=>(if badSize ω then 1 else 0)+∑ t : T,(if badTag t ω then 1 else 0))=
        prob w badSize+∑ t : T,prob w (badTag t) := by
      unfold prob avg
      simp only [mul_add,sum_add_distrib,mul_sum]
      rw [sum_comm (s:=(univ:Finset Ω)) (t:=(univ:Finset T))]
    rw [hEq] at h1
    have hsum : (∑ t : T,prob w (badTag t))≤(Fintype.card T:ℝ)*Real.exp (-c0*Fintype.card G) := by
      calc
        _ ≤ ∑ _t : T,Real.exp (-c0*Fintype.card G) := sum_le_sum (fun t _=>hTagProb t)
        _ = _ := by simp
    linarith
  obtain ⟨ω,hω,hωTag⟩:=hGood
  let R:=markSet mark ω
  refine ⟨R,le_of_not_gt hω,?_⟩
  intro t
  have hSuccess : c0*Fintype.card G≤(successCount (B t) (fun a=>shifted a (Q t)) mark ω:ℝ) :=
    le_of_not_gt (hωTag t)
  refine hSuccess.trans ?_
  apply Nat.cast_le.mpr
  exact success_count_subset (B t) univ (Q t) R mark ω (subset_univ _) (fun z hz=>mem_filter.mpr ⟨mem_univ _,hz⟩)

#print axioms markSet_size_avg
#print axioms prob_large_reserve
#print axioms prob_small_success
#print axioms success_count_subset
#print axioms reserve_exists_from_joint
end ReserveExistence
