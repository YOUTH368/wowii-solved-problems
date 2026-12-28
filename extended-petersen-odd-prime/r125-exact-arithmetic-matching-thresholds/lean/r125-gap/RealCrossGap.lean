/- SPDX-License-Identifier: MIT -/
import RealBooleanGap
noncomputable section
namespace RealBooleanMeasure
open Finset
open scoped BigOperators
variable {n:ℕ}
def CrossIntersecting (A B:Family n) : Prop :=
  ∀ X∈A,∀ Y∈B, ¬ Disjoint X Y

theorem cross_dual_subset (A B:Family n) (h:CrossIntersecting A B) : B⊆dual A := by
  intro Y hy
  apply (dual_mem A Y).mpr
  intro hx
  exact h _ hx _ hy (by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (mem_compl.mp hi) hj)

theorem cross_proper (A B:Family n) (h:CrossIntersecting A B) (hB:B.Nonempty) : A≠univ := by
  obtain ⟨Y,hy⟩:=hB
  intro he
  have hx : (∅:Cube n)∈A:=he ▸ mem_univ _
  exact h _ hx _ hy (Finset.disjoint_empty_left Y)

theorem cross_dual (A:Family n) (hA:Increasing A) : CrossIntersecting A (dual A) := by
  intro X hx Y hy hdis
  have hs : X⊆Yᶜ:=by
    intro i hi
    simp only [mem_compl]
    intro hj
    exact disjoint_left.mp hdis hi hj
  exact (dual_mem A Y).mp hy (hA _ hx _ hs)

theorem cross_ordered (p q:Fin n→ℝ) (hpq:∀ i,0<p i∧0<q i∧p i+q i<1) :
    Ordered p (complementBias q) := by
  intro i
  obtain ⟨a,b,c⟩:=hpq i
  simp only [complementBias]
  exact ⟨a,by linarith,by linarith⟩

theorem cross_sum_bound (p q:Fin n→ℝ) (hn:0<n)
    (hpq:∀ i,0<p i∧0<q i∧p i+q i<1)
    (A B:Family n) (hA:Increasing A) (hNA:A.Nonempty) (hNB:B.Nonempty) (hAB:CrossIntersecting A B) :
    mu p A+mu q B ≤ 1-(gapValues p (complementBias q)).min' (gapValues_nonempty hn p (complementBias q)) := by
  have hpB : ∀ i,0<q i∧q i<1 := fun i=>⟨(hpq i).2.1,by linarith [(hpq i).1,(hpq i).2.2]⟩
  have hle:=mu_mono q hpB (cross_dual_subset A B hAB)
  rw [mu_dual] at hle
  have hg:=gap_lower p (complementBias q) (cross_ordered p q hpq) hn A hA hNA (cross_proper A B hAB hNB)
  unfold gap at hg
  linarith

theorem cross_sum_equal_iff (p q:Fin n→ℝ) (hn:0<n)
    (hpq:∀ i,0<p i∧0<q i∧p i+q i<1)
    (A B:Family n) (hA:Increasing A) (hNA:A.Nonempty) (hNB:B.Nonempty) (hAB:CrossIntersecting A B) :
    mu p A+mu q B = 1-(gapValues p (complementBias q)).min' (gapValues_nonempty hn p (complementBias q)) ↔
    B=dual A ∧ ∃S:Cube n,S.Nonempty∧
      ((A=conj S ∧ andGap p (complementBias q) S=(gapValues p (complementBias q)).min' (gapValues_nonempty hn p (complementBias q))) ∨
       (A=disj S ∧ orGap p (complementBias q) S=(gapValues p (complementBias q)).min' (gapValues_nonempty hn p (complementBias q)))) := by
  have hpB : ∀ i,0<q i∧q i<1 := fun i=>⟨(hpq i).2.1,by linarith [(hpq i).1,(hpq i).2.2]⟩
  have hsub:=cross_dual_subset A B hAB
  have hg:=gap_lower p (complementBias q) (cross_ordered p q hpq) hn A hA hNA (cross_proper A B hAB hNB)
  have hiff:=gap_equal_iff p (complementBias q) (cross_ordered p q hpq) hn A hA hNA (cross_proper A B hAB hNB)
  constructor
  · intro he
    have hB : B=dual A := by
      by_contra hne
      have hstrict:=mu_strict q hpB (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
      rw [mu_dual] at hstrict
      unfold gap at hg
      linarith
    refine ⟨hB,hiff.mp ?_⟩
    rw [hB,mu_dual] at he
    unfold gap
    linarith
  · rintro ⟨rfl,hs⟩
    rw [mu_dual]
    have he:=hiff.mpr hs
    unfold gap at he
    linarith

theorem cross_sum_attained (p q:Fin n→ℝ) (hn:0<n) :
    ∃ A B:Family n,Increasing A∧Increasing B∧A.Nonempty∧B.Nonempty∧CrossIntersecting A B∧
      mu p A+mu q B=1-(gapValues p (complementBias q)).min' (gapValues_nonempty hn p (complementBias q)) := by
  obtain ⟨A,hA,hN,hP,hg⟩:=gap_attained p (complementBias q) hn
  refine ⟨A,dual A,hA,dual_inc _ hA,hN,dual_nonempty _ hP,cross_dual _ hA,?_⟩
  rw [mu_dual]
  unfold gap at hg
  linarith
def upward (A:Family n) : Family n := univ.filter fun X => ∃ Y∈A,Y⊆X

theorem upward_mem (A:Family n) (X:Cube n) : X∈upward A ↔ ∃Y∈A,Y⊆X := by
  simp [upward]

theorem subset_upward (A:Family n) : A⊆upward A := by
  intro X hx
  exact (upward_mem A X).mpr ⟨X,hx,le_rfl⟩

theorem upward_inc (A:Family n) : Increasing (upward A) := by
  intro X hx Y hxy
  obtain ⟨Z,hz,hzx⟩:=(upward_mem A X).mp hx
  exact (upward_mem A Y).mpr ⟨Z,hz,hzx.trans hxy⟩

theorem cross_upward (A B:Family n) (h:CrossIntersecting A B) :
    CrossIntersecting (upward A) (upward B) := by
  intro X hx Y hy hd
  obtain ⟨U,hu,hux⟩:=(upward_mem A X).mp hx
  obtain ⟨V,hv,hvy⟩:=(upward_mem B Y).mp hy
  exact h U hu V hv (Disjoint.mono hux hvy hd)

theorem cross_general_equal_iff (p q:Fin n→ℝ) (hn:0<n)
    (hpq:∀ i,0<p i∧0<q i∧p i+q i<1)
    (A B:Family n) (hNA:A.Nonempty) (hNB:B.Nonempty) (hAB:CrossIntersecting A B) :
    mu p A+mu q B = 1-(gapValues p (complementBias q)).min' (gapValues_nonempty hn p (complementBias q)) ↔
    B=dual A ∧ ∃S:Cube n,S.Nonempty∧
      ((A=conj S ∧ andGap p (complementBias q) S=(gapValues p (complementBias q)).min' (gapValues_nonempty hn p (complementBias q))) ∨
       (A=disj S ∧ orGap p (complementBias q) S=(gapValues p (complementBias q)).min' (gapValues_nonempty hn p (complementBias q)))) := by
  have hpA : ∀i,0<p i∧p i<1 := fun i=>⟨(hpq i).1,by linarith [(hpq i).2.1,(hpq i).2.2]⟩
  have hpB : ∀i,0<q i∧q i<1 := fun i=>⟨(hpq i).2.1,by linarith [(hpq i).1,(hpq i).2.2]⟩
  have hsubA:=subset_upward A
  have hsubB:=subset_upward B
  have ha:=mu_mono p hpA hsubA
  have hb:=mu_mono q hpB hsubB
  have hbound:=cross_sum_bound p q hn hpq (upward A) (upward B) (upward_inc A)
    (hNA.mono hsubA) (hNB.mono hsubB) (cross_upward A B hAB)
  constructor
  · intro he
    have hEqA : A=upward A := by
      by_contra hne
      have hlt:=mu_strict p hpA (Finset.ssubset_iff_subset_ne.mpr ⟨hsubA,hne⟩)
      linarith
    have hInc : Increasing A := hEqA ▸ upward_inc A
    exact (cross_sum_equal_iff p q hn hpq A B hInc hNA hNB hAB).mp he
  · intro he
    have hInc : Increasing A := by
      rcases he.2 with ⟨S,_,⟨h,_⟩|⟨h,_⟩⟩
      · rw [h]; exact conj_inc _
      · rw [h]; exact disj_inc _
    exact (cross_sum_equal_iff p q hn hpq A B hInc hNA hNB hAB).mpr he

theorem cross_general_bound (p q:Fin n→ℝ) (hn:0<n)
    (hpq:∀ i,0<p i∧0<q i∧p i+q i<1)
    (A B:Family n) (hNA:A.Nonempty) (hNB:B.Nonempty) (hAB:CrossIntersecting A B) :
    mu p A+mu q B ≤ 1-(gapValues p (complementBias q)).min' (gapValues_nonempty hn p (complementBias q)) := by
  have hpA : ∀i,0<p i∧p i<1 := fun i=>⟨(hpq i).1,by linarith [(hpq i).2.1,(hpq i).2.2]⟩
  have hpB : ∀i,0<q i∧q i<1 := fun i=>⟨(hpq i).2.1,by linarith [(hpq i).1,(hpq i).2.2]⟩
  have hsubA:=subset_upward A
  have hsubB:=subset_upward B
  have ha:=mu_mono p hpA hsubA
  have hb:=mu_mono q hpB hsubB
  have hbound:=cross_sum_bound p q hn hpq (upward A) (upward B) (upward_inc A)
    (hNA.mono hsubA) (hNB.mono hsubB) (cross_upward A B hAB)
  linarith

#print axioms cross_general_equal_iff
#print axioms cross_general_bound
#print axioms cross_sum_bound
#print axioms cross_sum_equal_iff
#print axioms cross_sum_attained
end RealBooleanMeasure
