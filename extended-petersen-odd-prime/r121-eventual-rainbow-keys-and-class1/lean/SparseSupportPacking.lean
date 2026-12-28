/- SPDX-License-Identifier: MIT -/
import CompleteMatchingProject
import MainExtraction
import ReserveBernoulliAdapter
import Mathlib.Data.Nat.Sqrt

namespace SparseSupportPacking
open Finset HadwigerLean HadwigerLean.Theorem2 CompleteMatchingProject RationalMultiedges RationalPadding MainHypergraph MainExtraction TranslationDegrees

noncomputable def xi : ℝ := ReserveExistence.c0/3000
noncomputable def mu : ℝ := matchingMu 9 xi

theorem c0_pos : 0<ReserveExistence.c0 := by unfold ReserveExistence.c0 ReserveExistence.p0;positivity

theorem xi_pos : 0<xi := div_pos c0_pos (by norm_num)

theorem xi_le_one : xi≤1 := by norm_num [xi,ReserveExistence.c0,ReserveExistence.p0]

theorem mu_pos : 0<mu := by unfold mu matchingMu;have:=xi_pos;positivity

/-- Elementary uniform thresholds for the O(√n) active count and the
1/M padding codegree, with M=2n. No asymptotic estimate is assumed. -/
theorem sparse_threshold : ∃ N:ℕ,∀ n≥N,0<n ∧
    (32*(12*(n.sqrt+1)+11:ℕ):ℝ)/(3*(n:ℝ))≤mu ∧
    1/((2*n:ℕ):ℝ)≤mu := by
  let B : ℕ := ⌈400/mu⌉₊+1
  have hB : 0<B:=by dsimp [B];omega
  have hBreal : (0:ℝ)<B:=by exact_mod_cast hB
  have hceil : 400/mu≤(B:ℝ) := by
    have hh:400/mu≤(⌈400/mu⌉₊:ℝ):=Nat.le_ceil _
    dsimp [B];push_cast;linarith
  have hBmu : 400≤mu*(B:ℝ) := by
    rw [div_le_iff₀ mu_pos] at hceil
    simpa [mul_comm] using hceil
  refine ⟨B^2,?_⟩
  intro n hn
  have hsB : B≤n.sqrt := Nat.le_sqrt'.mpr hn
  have hs : 0<n.sqrt:=hB.trans_le hsB
  have hnpos : 0<n := hs.trans_le (Nat.sqrt_le_self _)
  have hsr : (0:ℝ)<n.sqrt:=by exact_mod_cast hs
  have hnR : (0:ℝ)<n:=by exact_mod_cast hnpos
  have hsμ : 400≤mu*(n.sqrt:ℝ):=hBmu.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsB) mu_pos.le)
  have hsq : (n.sqrt:ℝ)^2≤n := by exact_mod_cast Nat.sqrt_le' n
  have hNμ : 400*(n.sqrt:ℝ)≤mu*(n:ℝ) := by
    have h1:=mul_le_mul_of_nonneg_right hsμ hsr.le
    have h2:=mul_le_mul_of_nonneg_left hsq mu_pos.le
    nlinarith
  have h1 : 1≤(n.sqrt:ℝ):=by exact_mod_cast hs
  have hnμ : 1≤mu*(n:ℝ):=by nlinarith
  refine ⟨hnpos,?_,?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    nlinarith
  · apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    nlinarith

variable {G T : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T]

/-- Given a reserve with sufficiently many translates and a sparse support
system, the rational exact-load matching adapter and repair theorem pack
all supports. The result concerns actual vertex-disjoint translates. -/
theorem pack_with_reserve (U:T→Finset G) (R:Finset G) (C:ℕ)
    (hn:0<Fintype.card G) (hT:Fintype.card T≤Fintype.card G)
    (hU:∀t,(U t).card≤8) (hSum:2*(∑t,(U t).card)≤Fintype.card G)
    (hR:32*R.card≤Fintype.card G)
    (hCount:∀t,ReserveExistence.c0*Fintype.card G≤
      ((univ.filter fun a=>shifted (U t) a⊆R).card:ℝ))
    (hC:∀δ:G,δ≠0→(active U δ).card≤C) (hC1:1≤C)
    (hBudget:(32*C:ℝ)/(3*(Fintype.card G:ℝ))≤mu)
    (hInv:1/((2*Fintype.card G:ℕ):ℝ)≤mu) :
    ∃ f:T→G,∀ i j,i≠j→Disjoint (shifted (U i) (f i)) (shifted (U j) (f j)) := by
  let n:=Fintype.card G
  let M:=2*n
  let H0:=H U R
  let w:=W U R
  have hM:0<M:=by dsimp [M,n];omega
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hP:padMass H0 w≤9*(M:ℚ) := by
    have hp:=main_pad_budget U R hn hU hR hSum hT
    simpa [H0,w,M,n] using hp
  have hcard:H0.vertices.card≤2*n:=by
    change (univ:Finset (Vertex T G)).card≤_
    simp only [card_univ,Fintype.card_sum]
    dsimp [n];omega
  have hcR : (H0.vertices.card:ℝ)≤2*n:=by exact_mod_cast hcard
  have hcod:∀u∈H0.vertices,∀v∈H0.vertices,u≠v→
      (weightedCodegree H0 w u v:ℝ)≤matchingMu 9 xi := by
    intro u _ v _ hne
    have he:=codegree_upper U R C hn hU hR hC hC1 u v hne
    have hh := (Rat.cast_le (K:=ℝ)).mpr he
    have hh': (weightedCodegree H0 w u v:ℝ)≤(32*C:ℝ)/(3*(Fintype.card G:ℝ)):=by simpa [H0,w] using hh
    exact hh'.trans hBudget
  obtain ⟨N,hN,hMiss⟩:=exact_load_nearPerfect H0 w M hM xi_pos xi_le_one
    (W_nonneg U R hn hU hR hSum)
    (fun e _=>(edge_card_bounds U hU e).2)
    (fun v _=>degree_exact U R hn hU hR v)
    hP hcod hInv
  have h20 : (H0.vertices.card:ℝ)+9*(M:ℝ)≤20*n := by
    dsimp [M];push_cast
    linarith
  have hmiss' : (((H0.vertices \ H0.covered N).card):ℝ)≤xi*(20*n) :=
    hMiss.trans (mul_le_mul_of_nonneg_left h20 xi_pos.le)
  have h64:64*((((H0.vertices \ H0.covered N).card)):ℝ)<ReserveExistence.c0*n := by
    unfold xi at hmiss'
    have hpos:=mul_pos c0_pos hnR
    nlinarith
  exact complete_from_matching U R N hN hU hCount h64

/-- Uniform asymptotic translated packing for arbitrary finite abelian
groups and sparse bounded-size support systems. Note: this theorem
requires the supplied support inventory and difference sparsity; it
does not generate a rainbow block family from a direction partition. -/
theorem asymptotic_sparse_packing :
    ∃ N:ℕ,∀ (G T:Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T],
      N≤Fintype.card G → Fintype.card T≤Fintype.card G →
      ∀ U:T→Finset G,(∀ t,(U t).card≤8) → 2*(∑t,(U t).card)≤Fintype.card G →
      (∀δ:G,δ≠0→(active U δ).card≤12*((Fintype.card G).sqrt+1)+11) →
      ∃ f:T→G,∀i j,i≠j→Disjoint (shifted (U i) (f i)) (shifted (U j) (f j)) := by
  obtain ⟨N1,hN1⟩:=sparse_threshold
  obtain ⟨N2,hN2⟩:=ReserveBernoulliAdapter.asymptotic_reserve_exists
  refine ⟨max N1 N2,?_⟩
  intro G T _ _ _ _ _ hn hT U hU hSum hC
  have hn1:N1≤Fintype.card G:=(le_max_left _ _).trans hn
  have hn2:N2≤Fintype.card G:=(le_max_right _ _).trans hn
  obtain ⟨hnpos,hBudget,hInv⟩:=hN1 _ hn1
  obtain ⟨R,hR,hCount⟩:=hN2 G T hn2 hnpos hT U hU
  have hR' : 32*R.card≤Fintype.card G := by
    have hR'' : (32:ℝ)*R.card≤Fintype.card G := by linarith
    exact_mod_cast hR''
  exact pack_with_reserve U R _ hnpos hT hU hSum hR' hCount hC (by omega) hBudget hInv

#print axioms c0_pos
#print axioms xi_pos
#print axioms mu_pos
#print axioms sparse_threshold
#print axioms pack_with_reserve
#print axioms asymptotic_sparse_packing
end SparseSupportPacking
