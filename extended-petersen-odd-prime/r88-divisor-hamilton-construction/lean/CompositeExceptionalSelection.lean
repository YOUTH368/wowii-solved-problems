import CompositeSupportBridge
import CompositeComplementaryPools
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

namespace CompositeExceptionalSelection
open Finset CompositeFoldedCounts CompositeSupportBridge

/-- Missing elements in a filtered subset have exactly the missing cardinality. -/
theorem filter_loss {α : Type*} [DecidableEq α]
    (S X : Finset α) (p : α → Prop) [DecidablePred p] (hX : X ⊆ S) :
    ((S.filter p) \ X).card + (X.filter p).card = (S.filter p).card := by
  have he : (S.filter p) \ X = (S.filter p) \ (X.filter p) := by
    ext a
    simp only [mem_sdiff,mem_filter]
    tauto
  have hs : X.filter p ⊆ S.filter p := by
    intro a ha
    obtain ⟨haX,hap⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hX haX,hap⟩
  rw [he,Finset.card_sdiff_of_subset hs]
  have hc := Finset.card_le_card hs
  omega

/-- Exact exceptional pair demand for the actual subset. -/
def demand (X : Finset ℕ) (eps : ℕ) :=
  ((X.filter nonunit).card + (X.filter multi).card + eps - X.card + 1)/2

theorem poolA_implies_multi (a : ℕ) (ha : poolA a) : multi a := by
  unfold poolA at ha
  unfold multi weight
  rcases ha with ⟨h5,h7,h11,h13⟩
  simp [h5,h7,h11,h13]
theorem poolB_implies_multi (a : ℕ) (ha : poolB a) : multi a := by
  unfold poolB at ha
  unfold multi weight
  rcases ha with ⟨h5,h7,h11,h13⟩
  simp [h5,h7,h11,h13]
theorem multi_implies_nonunit (a : ℕ) (ha : multi a) : nonunit a := by
  unfold multi at ha
  unfold nonunit
  omega

/-- Missing members of any multi-support pool cost twice in the weighted deficit. -/
theorem pool_loss_bound (S X : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ a, p a → multi a) (hX : X ⊆ S) :
    2*((S.filter p).card-(X.filter p).card)  ≤ 
      (S.filter multi).card-(X.filter multi).card +
      ((S.filter nonunit).card-(X.filter nonunit).card) := by
  have hpLoss := filter_loss S X p hX
  have hmLoss := filter_loss S X multi hX
  have hnLoss := filter_loss S X nonunit hX
  have hmSub : (S.filter p \ X) ⊆ (S.filter multi \ X) := by
    intro a ha
    simp only [mem_sdiff,mem_filter] at ha ⊢
    exact ⟨⟨ha.1.1,hp a ha.1.2⟩,ha.2⟩
  have hnSub : (S.filter multi \ X) ⊆ (S.filter nonunit \ X) := by
    intro a ha
    simp only [mem_sdiff,mem_filter] at ha ⊢
    exact ⟨⟨ha.1.1,multi_implies_nonunit a ha.1.2⟩,ha.2⟩
  have hcM := card_le_card hmSub
  have hcN := card_le_card hnSub
  omega

theorem demand_arithmetic (q k eps n m a b nx mx ax bx : ℕ)
    (hn : 5005*(2*q+1)=4*k+1) (he : eps ≤ 1)
    (hN : 2*n=2125*(2*q+1)-1) (hM : 2*m=397*(2*q+1)-1)
    (hA : a=60*(2*q+1)) (hB : b=12*(2*q+1))
    (hnx : nx ≤ n) (hmx : mx ≤ m) (hax : ax ≤ a) (hbx : bx ≤ b)
    (hlA : 2*(a-ax) ≤ m-mx+(n-nx)) (hlB : 2*(b-bx) ≤ m-mx+(n-nx)) :
    (nx+mx+eps-k+1)/2 ≤ ax ∧ (nx+mx+eps-k+1)/2 ≤ bx ∧ nx < k := by
  have hNp : 1 ≤ 2125*(2*q+1) := Nat.succ_le_of_lt (by positivity)
  have hMp : 1 ≤ 397*(2*q+1) := Nat.succ_le_of_lt (by positivity)
  have hNs : 2*n+1=2125*(2*q+1) := by rw [hN,Nat.sub_add_cancel hNp]
  have hMs : 2*m+1=397*(2*q+1) := by rw [hM,Nat.sub_add_cancel hMp]
  have hlim : n+m+eps+1 ≤ k+2*b := by
    linarith only [hn,he,hNs,hMs,hB,Nat.zero_le q]
  have hba : b ≤ a := by linarith only [hA,hB,Nat.zero_le q]
  have hNbound : n<k := by linarith only [hn,hNs,Nat.zero_le q]
  clear hn he hN hM hA hB hNp hMp hNs hMs
  have hlimA : n+m+eps+1 ≤ k+2*a := by omega
  have hA' : nx+mx+2*a ≤ n+m+2*ax := by omega
  have hB' : nx+mx+2*b ≤ n+m+2*bx := by omega
  have hcA : (nx+mx+eps-k+1)/2 ≤ ax := by omega
  have hcB : (nx+mx+eps-k+1)/2 ≤ bx := by omega
  exact ⟨hcA,hcB,by omega⟩

theorem demand_from_counts (q k eps : ℕ) (S X : Finset ℕ)
    (hn : 5005*(2*q+1)=4*k+1) (he : eps ≤ 1)
    (hX : X ⊆ S) (hk : X.card=k)
    (hN : 2*(S.filter nonunit).card=2125*(2*q+1)-1)
    (hM : 2*(S.filter multi).card=397*(2*q+1)-1)
    (hA : (S.filter poolA).card=60*(2*q+1))
    (hB : (S.filter poolB).card=12*(2*q+1)) :
    demand X eps ≤ (X.filter poolA).card ∧
    demand X eps ≤ (X.filter poolB).card ∧
    (X.filter nonunit).card < k := by
  have hlA := pool_loss_bound S X poolA poolA_implies_multi hX
  have hlB := pool_loss_bound S X poolB poolB_implies_multi hX
  have hnx : (X.filter nonunit).card ≤ (S.filter nonunit).card := card_le_card (filter_subset_filter _ hX)
  have hmx : (X.filter multi).card ≤ (S.filter multi).card := card_le_card (filter_subset_filter _ hX)
  have hax : (X.filter poolA).card ≤ (S.filter poolA).card := card_le_card (filter_subset_filter _ hX)
  have hbx : (X.filter poolB).card ≤ (S.filter poolB).card := card_le_card (filter_subset_filter _ hX)
  unfold demand
  rw [hk]
  exact demand_arithmetic q k eps _ _ _ _ _ _ _ _ hn he hN hM hA hB
    hnx hmx hax hbx hlA hlB

/-- Actual exceptional subset count theorem.
The odd-multiple and 4k+1 constraints are explicit; no extra-prime exclusion
is needed just for these four-prime support counts. -/
theorem demand_bound (q k eps : ℕ) (X : Finset ℕ)
    (hn : 5005*(2*q+1)=4*k+1) (he : eps ≤ 1)
    (hX : X ⊆ Icc 1 ((5005*(2*q+1)-1)/2)) (hk : X.card=k) :
    demand X eps ≤ (X.filter poolA).card ∧
    demand X eps ≤ (X.filter poolB).card ∧
    (X.filter nonunit).card < k := by
  obtain ⟨hN,hM,hA,hB⟩ := exceptional_counts q
  rw [foldedCount_eq_card] at hN
  rw [foldedCount_eq_card] at hM
  rw [foldedCount_eq_card] at hA
  rw [foldedCount_eq_card] at hB
  exact demand_from_counts q k eps _ X hn he hX hk hN hM hA hB

/-- The actual complementary pair selection repairs the positive demand in
the actual finite subset. Coprimality of these pairs holds if the modulus
has exactly the four specified prime divisors. -/
theorem exceptional_select (q k eps : ℕ) (X : Finset ℕ)
    (hn : 5005*(2*q+1)=4*k+1) (he : eps ≤ 1)
    (hX : X ⊆ Icc 1 ((5005*(2*q+1)-1)/2)) (hk : X.card=k)
    (hP : ∀ p, p ∈ P4 ↔ p.Prime ∧ p ∣ (4*k+1)) :
    ∃ A B : Finset ℕ, A ⊆ X.filter poolA ∧ B ⊆ X.filter poolB ∧
      A.card=demand X eps ∧ B.card=demand X eps ∧ Disjoint A B ∧
      (X \ (A∪B)).card=X.card-2*demand X eps ∧
      (∃ e : A ≃ B, ∀ a : A, (4*k+1).gcd (a.val.gcd (e a).val)=1) := by
  obtain ⟨ha,hb,_⟩ := demand_bound q k eps X hn he hX hk
  have hAB : Disjoint (X.filter poolA) (X.filter poolB) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    exact h2.1 h1.1
  have hs : ∀ a ∈ X.filter poolA, ∀ b ∈ X.filter poolB,
      Disjoint (support P4 a) (support P4 b) := by
    intro a ha b hb
    rw [(poolA_iff_support a).mp (mem_filter.mp ha).2,
      (poolB_iff_support b).mp (mem_filter.mp hb).2]
    decide
  obtain ⟨A,B,hA,hB,hAc,hBc,hdis,hremove,e,hes⟩ :=
    CompositeComplementaryPools.complementary_pool_pairing X (X.filter poolA)
      (X.filter poolB) (support P4) (demand X eps)
      (filter_subset _ _) (filter_subset _ _) hAB ha hb hs
  exact ⟨A,B,hA,hB,hAc,hBc,hdis,hremove,e,
    fun a => (gcd_eq_one_iff_disjoint P4 hP).mpr (hes a)⟩

#print axioms filter_loss
#print axioms poolA_implies_multi
#print axioms poolB_implies_multi
#print axioms multi_implies_nonunit
#print axioms pool_loss_bound
#print axioms demand_arithmetic
#print axioms demand_from_counts
#print axioms demand_bound
#print axioms exceptional_select

end CompositeExceptionalSelection
