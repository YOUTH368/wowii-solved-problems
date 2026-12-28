/- SPDX-License-Identifier: MIT -/
import ProperGap

namespace BooleanMeasure
open Finset
open scoped BigOperators
variable {n:ℕ}

theorem prod_extend_false (q:Fin (n+1)→ℚ) (S:Cube n) :
    ∏ i∈extend false S,q i = ∏ i∈S,tail q i := by
  simp [extend,Finset.prod_map,tail]

theorem prod_extend_true (q:Fin (n+1)→ℚ) (S:Cube n) :
    ∏ i∈extend true S,q i = q 0*(∏ i∈S,tail q i) := by
  simp [extend,Finset.prod_map,tail,Fin.succ_ne_zero]

theorem mu_conj (q:Fin n→ℚ) (S:Cube n) : mu q (conj S)=∏ i∈S,q i := by
  induction n with
  | zero =>
    have he:S=∅:=by ext i;exact Fin.elim0 i
    rw [he,conj_empty,sum_weight,prod_empty]
  | succ n ih =>
    have he:=extend_drop S
    let b:=decide ((0:Fin (n+1))∈S)
    let A:=drop S
    change extend b A=S at he
    rw [←he]
    cases b
    · rw [mu_sections,section_conj_false,section_conj_true,ih,prod_extend_false]
      ring
    · rw [mu_sections,section_conj_added_false,section_conj_added_true,mu_empty,ih,prod_extend_true]
      ring

theorem mu_disj (q:Fin n→ℚ) (S:Cube n) :
    mu q (disj S)=1-∏ i∈S,(1-q i) := by
  rw [←dual_conj,mu_dual,mu_conj]
  rfl

def andGap (p h:Fin n→ℚ) (S:Cube n) :=
  (∏i∈S,h i)-(∏i∈S,p i)

def orGap (p h:Fin n→ℚ) (S:Cube n) :=
  (∏i∈S,(1-p i))-(∏i∈S,(1-h i))

theorem conj_gap_value (p h:Fin n→ℚ) (S:Cube n) : gap p h (conj S)=andGap p h S := by
  simp [gap,andGap,mu_conj]

theorem disj_gap_value (p h:Fin n→ℚ) (S:Cube n) : gap p h (disj S)=orGap p h S := by
  simp only [gap,orGap,mu_disj]
  ring

def gapValues (p h:Fin n→ℚ) : Finset ℚ :=
  (univ.filter fun S:Cube n=>S.Nonempty).image (andGap p h) ∪
  (univ.filter fun S:Cube n=>S.Nonempty).image (orGap p h)

theorem gapValues_nonempty {n:ℕ} (hn:0<n) (p h:Fin n→ℚ) : (gapValues p h).Nonempty := by
  let i:Fin n:=⟨0,hn⟩
  exact ⟨_,mem_union_left _ (mem_image.mpr ⟨{i},mem_filter.mpr ⟨mem_univ _,singleton_nonempty _⟩,rfl⟩)⟩

theorem gapValues_mem (p h:Fin n→ℚ) (S:Cube n) (hS:S.Nonempty) :
    andGap p h S∈gapValues p h ∧ orGap p h S∈gapValues p h :=
  ⟨mem_union_left _ (mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,hS⟩,rfl⟩),
   mem_union_right _ (mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,hS⟩,rfl⟩)⟩

theorem gap_lower (p h:Fin n→ℚ) (hh:Ordered p h) (hn:0<n) (F:Family n)
    (hF:Increasing F) (hN:F.Nonempty) (hP:F≠univ) :
    (gapValues p h).min' (gapValues_nonempty hn p h)≤gap p h F := by
  obtain ⟨S,hS,hc|hd⟩:=gap_reduce p h hh F hF hN hP
  · have hv : (gapValues p h).min' (gapValues_nonempty hn p h) ≤ andGap p h S := min'_le _ _ (gapValues_mem p h S hS).1
    rw [←conj_gap_value] at hv
    exact hv.trans hc.1
  · have hv : (gapValues p h).min' (gapValues_nonempty hn p h) ≤ orGap p h S := min'_le _ _ (gapValues_mem p h S hS).2
    rw [←disj_gap_value] at hv
    exact hv.trans hd.1

/-- Exact minimum and complete equality classification for heterogeneous
coordinatewise strictly ordered measures. -/
theorem gap_equal_iff (p h:Fin n→ℚ) (hh:Ordered p h) (hn:0<n) (F:Family n)
    (hF:Increasing F) (hN:F.Nonempty) (hP:F≠univ) :
    gap p h F=(gapValues p h).min' (gapValues_nonempty hn p h) ↔
      ∃S:Cube n,S.Nonempty∧
        ((F=conj S ∧ andGap p h S=(gapValues p h).min' (gapValues_nonempty hn p h)) ∨
         (F=disj S ∧ orGap p h S=(gapValues p h).min' (gapValues_nonempty hn p h))) := by
  constructor
  · intro he
    obtain ⟨S,hS,hc|hd⟩:=gap_reduce p h hh F hF hN hP
    · have hv : (gapValues p h).min' (gapValues_nonempty hn p h) ≤ andGap p h S := min'_le _ _ (gapValues_mem p h S hS).1
      rw [←conj_gap_value] at hv
      have heq:=le_antisymm hc.1 (he ▸ hv)
      exact ⟨S,hS,Or.inl ⟨hc.2 heq,by rw [←conj_gap_value,heq,he]⟩⟩
    · have hv : (gapValues p h).min' (gapValues_nonempty hn p h) ≤ orGap p h S := min'_le _ _ (gapValues_mem p h S hS).2
      rw [←disj_gap_value] at hv
      have heq:=le_antisymm hd.1 (he ▸ hv)
      exact ⟨S,hS,Or.inr ⟨hd.2 heq,by rw [←disj_gap_value,heq,he]⟩⟩
  · rintro ⟨S,_,⟨rfl,he⟩|⟨rfl,he⟩⟩
    · rw [conj_gap_value,he]
    · rw [disj_gap_value,he]

theorem gap_attained (p h:Fin n→ℚ) (hn:0<n) :
    ∃ F:Family n,Increasing F∧F.Nonempty∧F≠univ∧
      gap p h F=(gapValues p h).min' (gapValues_nonempty hn p h) := by
  have hm:=min'_mem (gapValues p h) (gapValues_nonempty hn p h)
  rcases mem_union.mp hm with hh|hh
  · obtain ⟨S,hs,he⟩:=mem_image.mp hh
    have hS: S.Nonempty:=(mem_filter.mp hs).2
    exact ⟨conj S,conj_inc S,conj_nonempty S,conj_proper hS,(conj_gap_value p h S).trans he⟩
  · obtain ⟨S,hs,he⟩:=mem_image.mp hh
    have hS: S.Nonempty:=(mem_filter.mp hs).2
    exact ⟨disj S,disj_inc S,disj_nonempty hS,disj_proper S,(disj_gap_value p h S).trans he⟩

theorem complementary_ordered (p:Fin n→ℚ) (hp:∀ i,0<p i∧p i<1/2) :
    Ordered p (complementBias p) := by
  intro i
  obtain ⟨h1,h2⟩:=hp i
  simp only [complementBias]
  exact ⟨h1,by linarith,by linarith⟩

theorem complementary_same_gap (p:Fin n→ℚ) (S:Cube n) :
    orGap p (complementBias p) S=andGap p (complementBias p) S := by
  simp [orGap,andGap,complementBias]

/-- Complementary ordered measure lower bound and equality rigidity in
the form needed by the prime-support arithmetic reduction. -/
theorem complementary_reduce (p:Fin n→ℚ) (hp:∀i,0<p i∧p i<1/2)
    (F:Family n) (hF:Increasing F) (hN:F.Nonempty) (hP:F≠univ) :
    ∃S:Cube n,S.Nonempty∧andGap p (complementBias p) S≤gap p (complementBias p) F∧
      (andGap p (complementBias p) S=gap p (complementBias p) F→
        F=conj S∨F=disj S) := by
  obtain ⟨S,hS,hc|hd⟩:=gap_reduce p (complementBias p) (complementary_ordered p hp) F hF hN hP
  · rw [conj_gap_value] at hc
    exact ⟨S,hS,hc.1,fun h=>Or.inl (hc.2 h)⟩
  · rw [disj_gap_value,complementary_same_gap] at hd
    exact ⟨S,hS,hd.1,fun h=>Or.inr (hd.2 h)⟩

#print axioms mu_conj
#print axioms mu_disj
#print axioms gap_lower
#print axioms gap_equal_iff
#print axioms gap_attained
#print axioms complementary_reduce
end BooleanMeasure
