/- SPDX-License-Identifier: MIT -/
import RationalMultiedges

namespace RationalNearPerfect
open Finset HadwigerLean HadwigerLean.Theorem2 RationalMultiedges
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V]

omit [Fintype V] [DecidableEq E] in
theorem real_degree (H : IndexedHypergraph V E) (L : ℕ) (w : E→ℚ) (hw:∀e,0≤w e) (v:V) :
    ((expand H L w).degree v:ℝ)=(scale L w:ℝ)*(weightedDegree H w v:ℝ) := by
  exact_mod_cast expand_degree H L w hw v

omit [Fintype V] [DecidableEq E] in
theorem real_codegree (H : IndexedHypergraph V E) (L : ℕ) (w : E→ℚ) (hw:∀e,0≤w e) (u v:V) :
    ((expand H L w).codegree u v:ℝ)=(scale L w:ℝ)*(weightedCodegree H w u v:ℝ) := by
  exact_mod_cast expand_codegree H L w hw u v

theorem natSup_le_real {α : Type*} (s : Finset α) (f : α→ℕ) (R : ℝ)
    (hR : 0≤R) (h : ∀ a∈s,(f a:ℝ)≤R) : ((s.sup f:ℕ):ℝ)≤R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hR
  | @insert a s ha ih =>
    simp only [Finset.sup_insert,Nat.cast_max,max_le_iff]
    exact ⟨h a (mem_insert_self _ _),ih (fun b hb=>h b (mem_insert_of_mem hb))⟩

omit [Fintype V] [DecidableEq E] [Fintype E] in
theorem maxCodegree_bound (H : IndexedHypergraph V E) (R : ℝ) (hR : 0≤R)
    (h : ∀ u∈H.vertices,∀v∈H.vertices,u≠v→(H.codegree u v:ℝ)≤R) :
    (H.maxCodegree:ℝ)≤R := by
  unfold IndexedHypergraph.maxCodegree
  apply natSup_le_real _ _ _ hR
  intro u hu
  apply natSup_le_real _ _ _ hR
  intro v hv
  exact h u hu v (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm

/-- Clearing rational weights reduces an approximately regular fractional
uniform hypergraph to the checked Norin--Steiner indexed-copy matching
theorem. No random sampling or additional axioms are used here. -/
theorem weighted_nearPerfect (H : IndexedHypergraph V E) (w : E→ℚ) (hw : ∀ e,0≤w e)
    {r : ℕ} {ξ : ℝ} (hr : 2≤r) (hξ : 0<ξ) (hξ1 : ξ≤1)
    (hunif : H.IsUniform r)
    (hdeg : ∀ v∈H.vertices,
      1-matchingMu r ξ≤(weightedDegree H w v:ℝ) ∧ (weightedDegree H w v:ℝ)≤1)
    (hcode : ∀ u∈H.vertices,∀v∈H.vertices,u≠v→
      (weightedCodegree H w u v:ℝ)≤matchingMu r ξ) :
    ∃ M : Finset E,H.IsMatching M ∧
      (1-ξ)*(H.vertices.card:ℝ)≤(H.covered M).card := by
  let μ := matchingMu r ξ
  have hμ : 0<μ := by
    dsimp [μ,matchingMu]
    positivity
  let L := ⌈1/μ⌉₊+1
  have hL : 0<L:=by dsimp [L];omega
  let D := scale L w
  have hD : 0<D:=scale_pos L w hL
  have hLD : L≤D:=by
    dsimp [D,scale]
    have hp : 0<∏ e,(w e).den:=prod_pos fun e _=>(w e).den_pos
    simpa using Nat.mul_le_mul_left L (show 1≤∏ e,(w e).den by omega)
  have hceil : 1/μ≤(L:ℝ) := by
    have hh : 1/μ≤(⌈1/μ⌉₊:ℝ):=Nat.le_ceil _
    dsimp [L]
    push_cast
    linarith
  have hμD : 1≤μ*(D:ℝ) := by
    have hh : 1/μ≤(D:ℝ):=hceil.trans (by exact_mod_cast hLD)
    rw [div_le_iff₀ hμ] at hh
    simpa [mul_comm] using hh
  let K := expand H L w
  have hcap : ∀ v∈K.vertices,K.degree v≤D := by
    intro v hv
    have hh: v∈H.vertices:=hv
    have h := (hdeg v hh).2
    have hR : (K.degree v:ℝ)≤(D:ℝ) := by
      change ((expand H L w).degree v:ℝ)≤_
      rw [real_degree H L w hw v]
      exact mul_le_of_le_one_right (by positivity) h
    exact_mod_cast hR
  have hmin : ∀ v∈K.vertices,(1-μ)*(D:ℝ)≤(K.degree v:ℝ) := by
    intro v hv
    have hh: v∈H.vertices:=hv
    change _≤((expand H L w).degree v:ℝ)
    rw [real_degree H L w hw v]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hdeg v hh).1 (show (0:ℝ)≤D by positivity)
  have hpair : ∀ u∈K.vertices,∀v∈K.vertices,u≠v→(K.codegree u v:ℝ)≤μ*D := by
    intro u hu v hv hne
    have hu':u∈H.vertices:=hu
    have hv':v∈H.vertices:=hv
    change ((expand H L w).codegree u v:ℝ)≤_
    rw [real_codegree H L w hw u v]
    simpa [μ,mul_comm] using mul_le_mul_of_nonneg_left (hcode u hu' v hv' hne) (show (0:ℝ)≤D by positivity)
  have hmax : (K.maxCodegree:ℝ)≤μ*D :=
    maxCodegree_bound K _ (by positivity) hpair
  let B := max 1 K.maxCodegree
  have hBmin : 1≤B:=le_max_left _ _
  have hBmax : (B:ℝ)≤μ*D := by
    dsimp [B]
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le hμD hmax
  have hB : K.maxCodegree≤B:=le_max_right _ _
  obtain ⟨M,hM,hcov⟩:=exists_almostPerfectMatching_of_degree_bounds K
    hr hξ hξ1 hD hBmin hBmax (expand_uniform H L w hunif) hcap hmin hB
  obtain ⟨hm,he⟩:=project_matching H L w M hM
  refine ⟨M.image Sigma.fst,hm,?_⟩
  rw [he]
  exact hcov

#print axioms real_degree
#print axioms real_codegree
#print axioms maxCodegree_bound
#print axioms weighted_nearPerfect
end RationalNearPerfect
