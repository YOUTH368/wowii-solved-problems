/- SPDX-License-Identifier: MIT -/
import BlockSignature
set_option warningAsError true
set_option maxHeartbeats 0
namespace ParityBlock
variable {V : Type*} [DecidableEq V]

/-- An actual finite vertex order may be represented by integer ranks,
injective on the relevant finite vertex set. -/
def RankDistinct (S : Finset V) (f : V → ℤ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y

/-- Glue two rank orders at their shared root. Left ranks are even,
right non-root ranks are odd; their relative positions about the root
are preserved. -/
def gluedRank (S : Finset V) (r : V) (f g : V → ℤ) (x : V) : ℤ :=
  if x ∈ S then 2 * (f x - f r) else 2 * (g x - g r) + 1

theorem gluedRank_lt_left {S : Finset V} {r x y : V} (f g : V → ℤ)
    (hx : x ∈ S) (hy : y ∈ S) :
    gluedRank S r f g x < gluedRank S r f g y ↔ f x < f y := by
  simp only [gluedRank, if_pos hx, if_pos hy]
  omega

theorem gluedRank_lt_right {S T : Finset V} {r x y : V} (f g : V → ℤ)
    (hrS : r ∈ S) (hrT : r ∈ T)
    (hover : ∀ u ∈ S, u ∈ T → u = r)
    (hg : RankDistinct T g) (hx : x ∈ T) (hy : y ∈ T) :
    gluedRank S r f g x < gluedRank S r f g y ↔ g x < g y := by
  by_cases hxr : x = r
  · subst x
    by_cases hyr : y = r
    · subst y
      simp
    · have hyS : y ∉ S := fun h => hyr (hover y h hy)
      have hgneq : g y ≠ g r := fun h => hyr (hg y hy r hrT h)
      simp only [gluedRank, if_pos hrS, if_neg hyS, sub_self, mul_zero]
      omega
  · have hxS : x ∉ S := fun h => hxr (hover x h hx)
    by_cases hyr : y = r
    · subst y
      have hgneq : g x ≠ g r := fun h => hxr (hg x hx r hrT h)
      simp only [gluedRank, if_pos hrS, if_neg hxS, sub_self, mul_zero]
      omega
    · have hyS : y ∉ S := fun h => hyr (hover y h hy)
      simp only [gluedRank, if_neg hxS, if_neg hyS]
      omega

theorem gluedRank_distinct {S T : Finset V} {r : V} (f g : V → ℤ)
    (hf : RankDistinct S f) (hg : RankDistinct T g) :
    RankDistinct (S ∪ T) (gluedRank S r f g) := by
  intro x hx y hy hxy
  by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
  · apply hf x hxS y hyS
    simp only [gluedRank, if_pos hxS, if_pos hyS] at hxy
    omega
  · simp only [gluedRank, if_pos hxS, if_neg hyS] at hxy
    omega
  · simp only [gluedRank, if_neg hxS, if_pos hyS] at hxy
    omega
  · have hxT : x ∈ T := (Finset.mem_union.mp hx).resolve_left hxS
    have hyT : y ∈ T := (Finset.mem_union.mp hy).resolve_left hyS
    apply hg x hxT y hyT
    simp only [gluedRank, if_neg hxS, if_neg hyS] at hxy
    omega

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def comesBefore (backward : Bool) (f : V → ℤ) (x y : V) : Prop :=
  if backward then f y < f x else f x < f y

instance (backward : Bool) (f : V → ℤ) (x y : V) :
    Decidable (comesBefore backward f x y) := by
  unfold comesBefore
  split_ifs <;> infer_instance

def rankedNeighbors (backward : Bool) (S : Finset V)
    (f : V → ℤ) (v : V) : Finset V :=
  S.filter (fun u => G.Adj v u ∧ comesBefore backward f u v)

def rankCount (backward : Bool) (S : Finset V) (f : V → ℤ) (v : V) : ℕ :=
  (rankedNeighbors G backward S f v).card

theorem rankedNeighbors_glued_left {S : Finset V} {r v : V} (f g : V → ℤ)
    (backward : Bool) (hv : v ∈ S) :
    rankedNeighbors G backward S (gluedRank S r f g) v =
    rankedNeighbors G backward S f v := by
  ext u
  simp only [rankedNeighbors, Finset.mem_filter]
  by_cases hu : u ∈ S
  · cases backward <;> simp [comesBefore, hu, gluedRank_lt_left f g hu hv,
      gluedRank_lt_left f g hv hu]
  · simp [hu]

theorem rankedNeighbors_glued_right {S T : Finset V} {r v : V} (f g : V → ℤ)
    (backward : Bool) (hrS : r ∈ S) (hrT : r ∈ T)
    (hover : ∀ u ∈ S, u ∈ T → u = r)
    (hg : RankDistinct T g) (hv : v ∈ T) :
    rankedNeighbors G backward T (gluedRank S r f g) v =
    rankedNeighbors G backward T g v := by
  ext u
  simp only [rankedNeighbors, Finset.mem_filter]
  by_cases hu : u ∈ T
  · cases backward <;> simp [comesBefore, hu,
      gluedRank_lt_right f g hrS hrT hover hg hu hv,
      gluedRank_lt_right f g hrS hrT hover hg hv hu]
  · simp [hu]

/-- The two local vertex sets meet in at most the shared root, so the
root's actual earlier (or later) neighbor sets are disjoint. -/
theorem rankCount_glued_at_root {S T : Finset V} {r : V} (f g : V → ℤ)
    (backward : Bool) (hrS : r ∈ S) (hrT : r ∈ T)
    (hover : ∀ u ∈ S, u ∈ T → u = r)
    (hg : RankDistinct T g) :
    rankCount G backward (S ∪ T) (gluedRank S r f g) r =
    rankCount G backward S f r + rankCount G backward T g r := by
  have hu : rankedNeighbors G backward (S ∪ T) (gluedRank S r f g) r =
      rankedNeighbors G backward S (gluedRank S r f g) r ∪
      rankedNeighbors G backward T (gluedRank S r f g) r := by
    ext x
    simp only [rankedNeighbors,Finset.mem_filter,Finset.mem_union]
    tauto
  have hd : Disjoint (rankedNeighbors G backward S f r)
      (rankedNeighbors G backward T g r) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [rankedNeighbors, Finset.mem_filter] at hx hy
    have hxr : x = r := hover x hx.1 hy.1
    subst x
    exact G.irrefl hx.2.1
  unfold rankCount
  rw [hu,rankedNeighbors_glued_left G f g backward hrS,
    rankedNeighbors_glued_right G f g backward hrS hrT hover hg hrT,
    Finset.card_union_of_disjoint hd]

/-- No graph edge crosses from the strict left piece to the strict
right piece. This assumption is implied by a genuine graph one-sum. -/
def EdgesWithinPieces (S T : Finset V) : Prop :=
  ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, G.Adj x y →
    (x ∈ S ∧ y ∈ S) ∨ (x ∈ T ∧ y ∈ T)

theorem rankCount_glued_away_left {S T : Finset V} {r v : V} (f g : V → ℤ)
    (backward : Bool) (hvS : v ∈ S) (hvT : v ∉ T)
    (hE : EdgesWithinPieces G S T) :
    rankCount G backward (S ∪ T) (gluedRank S r f g) v =
    rankCount G backward S f v := by
  have hu : rankedNeighbors G backward (S ∪ T) (gluedRank S r f g) v =
      rankedNeighbors G backward S (gluedRank S r f g) v := by
    ext u
    simp only [rankedNeighbors, Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hu,ha,hb⟩
      rcases hE v (Finset.mem_union.mpr (Or.inl hvS)) u (Finset.mem_union.mpr hu) ha with h | h
      · exact ⟨h.2,ha,hb⟩
      · exact (hvT h.1).elim
    · rintro ⟨hm,ha,hb⟩
      exact ⟨Or.inl hm,ha,hb⟩
  unfold rankCount
  rw [hu,rankedNeighbors_glued_left G f g backward hvS]

theorem rankCount_glued_away_right {S T : Finset V} {r v : V} (f g : V → ℤ)
    (backward : Bool) (hrS : r ∈ S) (hrT : r ∈ T)
    (hover : ∀ u ∈ S, u ∈ T → u = r) (hg : RankDistinct T g)
    (hvT : v ∈ T) (hvS : v ∉ S) (hE : EdgesWithinPieces G S T) :
    rankCount G backward (S ∪ T) (gluedRank S r f g) v =
    rankCount G backward T g v := by
  have hu : rankedNeighbors G backward (S ∪ T) (gluedRank S r f g) v =
      rankedNeighbors G backward T (gluedRank S r f g) v := by
    ext u
    simp only [rankedNeighbors, Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hu,ha,hb⟩
      rcases hE v (Finset.mem_union.mpr (Or.inr hvT)) u (Finset.mem_union.mpr hu) ha with h | h
      · exact (hvS h.1).elim
      · exact ⟨h.2,ha,hb⟩
    · rintro ⟨hm,ha,hb⟩
      exact ⟨Or.inr hm,ha,hb⟩
  unfold rankCount
  rw [hu,rankedNeighbors_glued_right G f g backward hrS hrT hover hg hvT]

def orderSignature (S : Finset V) (f : V → ℤ) (v : V) : Sig :=
  signature (rankCount G false S f v) (rankCount G true S f v)

theorem orderSignature_glued_root {S T : Finset V} {r : V} (f g : V → ℤ)
    (hrS : r ∈ S) (hrT : r ∈ T) (hover : ∀ u ∈ S, u ∈ T → u = r)
    (hg : RankDistinct T g) :
    orderSignature G (S ∪ T) (gluedRank S r f g) r =
    merge (orderSignature G S f r) (orderSignature G T g r) := by
  unfold orderSignature
  rw [rankCount_glued_at_root G f g false hrS hrT hover hg,
    rankCount_glued_at_root G f g true hrS hrT hover hg,merge_signature]

theorem orderSignature_glued_left {S T : Finset V} {r v : V} (f g : V → ℤ)
    (hvS : v ∈ S) (hvT : v ∉ T) (hE : EdgesWithinPieces G S T) :
    orderSignature G (S ∪ T) (gluedRank S r f g) v =
    orderSignature G S f v := by
  unfold orderSignature
  rw [rankCount_glued_away_left G f g false hvS hvT hE,
    rankCount_glued_away_left G f g true hvS hvT hE]

theorem orderSignature_glued_right {S T : Finset V} {r v : V} (f g : V → ℤ)
    (hrS : r ∈ S) (hrT : r ∈ T) (hover : ∀ u ∈ S, u ∈ T → u = r)
    (hg : RankDistinct T g) (hvT : v ∈ T) (hvS : v ∉ S)
    (hE : EdgesWithinPieces G S T) :
    orderSignature G (S ∪ T) (gluedRank S r f g) v =
    orderSignature G T g v := by
  unfold orderSignature
  rw [rankCount_glued_away_right G f g false hrS hrT hover hg hvT hvS hE,
    rankCount_glued_away_right G f g true hrS hrT hover hg hvT hvS hE]

/-- Genuine one-vertex gluing of arbitrary actual finite graph orders.
A single injective rank function realizes both pieces' signatures, and
the shared vertex's signature is exactly the signature merge. -/
theorem actual_one_sum_order {S T : Finset V} {r : V} (f g : V → ℤ)
    (hrS : r ∈ S) (hrT : r ∈ T) (hover : ∀ u ∈ S, u ∈ T → u = r)
    (hf : RankDistinct S f) (hg : RankDistinct T g)
    (hE : EdgesWithinPieces G S T) :
    ∃ F : V → ℤ, RankDistinct (S ∪ T) F ∧
      orderSignature G (S ∪ T) F r =
        merge (orderSignature G S f r) (orderSignature G T g r) ∧
      (∀ v ∈ S, v ≠ r → orderSignature G (S ∪ T) F v = orderSignature G S f v) ∧
      (∀ v ∈ T, v ≠ r → orderSignature G (S ∪ T) F v = orderSignature G T g v) := by
  refine ⟨gluedRank S r f g,gluedRank_distinct f g hf hg,
    orderSignature_glued_root G f g hrS hrT hover hg,?_,?_⟩
  · intro v hv hvn
    exact orderSignature_glued_left G f g hv (fun ht => hvn (hover v hv ht)) hE
  · intro v hv hvn
    exact orderSignature_glued_right G f g hrS hrT hover hg hv
      (fun hs => hvn (hover v hs hv)) hE


/-- Restricting an arbitrary actual rank order to either piece gives
the same non-root counts and additive root counts. -/
theorem orderSignature_restrict_root {S T : Finset V} {r : V} (f : V → ℤ)
    (hover : ∀ u ∈ S, u ∈ T → u = r) :
    orderSignature G (S ∪ T) f r =
      merge (orderSignature G S f r) (orderSignature G T f r) := by
  have hc (b : Bool) : rankCount G b (S ∪ T) f r =
      rankCount G b S f r + rankCount G b T f r := by
    have hu : rankedNeighbors G b (S ∪ T) f r =
        rankedNeighbors G b S f r ∪ rankedNeighbors G b T f r := by
      ext u
      simp only [rankedNeighbors,Finset.mem_filter,Finset.mem_union]
      tauto
    have hd : Disjoint (rankedNeighbors G b S f r) (rankedNeighbors G b T f r) := by
      apply Finset.disjoint_left.mpr
      intro u hu ht
      simp only [rankedNeighbors,Finset.mem_filter] at hu ht
      have hur : u = r := hover u hu.1 ht.1
      subst u
      exact G.irrefl hu.2.1
    unfold rankCount
    rw [hu,Finset.card_union_of_disjoint hd]
  unfold orderSignature
  rw [hc false,hc true,merge_signature]

theorem orderSignature_restrict_left {S T : Finset V} {v : V} (f : V → ℤ)
    (hv : v ∈ S) (hn : v ∉ T) (hE : EdgesWithinPieces G S T) :
    orderSignature G (S ∪ T) f v = orderSignature G S f v := by
  have hc (b : Bool) : rankedNeighbors G b (S ∪ T) f v = rankedNeighbors G b S f v := by
    ext u
    simp only [rankedNeighbors,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hu,ha,hb⟩
      rcases hE v (Finset.mem_union.mpr (Or.inl hv)) u (Finset.mem_union.mpr hu) ha with h | h
      · exact ⟨h.2,ha,hb⟩
      · exact (hn h.1).elim
    · rintro ⟨hu,ha,hb⟩
      exact ⟨Or.inl hu,ha,hb⟩
  unfold orderSignature rankCount
  rw [hc false,hc true]

theorem orderSignature_restrict_right {S T : Finset V} {v : V} (f : V → ℤ)
    (hv : v ∈ T) (hn : v ∉ S) (hE : EdgesWithinPieces G S T) :
    orderSignature G (S ∪ T) f v = orderSignature G T f v := by
  have hc (b : Bool) : rankedNeighbors G b (S ∪ T) f v = rankedNeighbors G b T f v := by
    ext u
    simp only [rankedNeighbors,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hu,ha,hb⟩
      rcases hE v (Finset.mem_union.mpr (Or.inr hv)) u (Finset.mem_union.mpr hu) ha with h | h
      · exact (hn h.1).elim
      · exact ⟨h.2,ha,hb⟩
    · rintro ⟨hu,ha,hb⟩
      exact ⟨Or.inr hu,ha,hb⟩
  unfold orderSignature rankCount
  rw [hc false,hc true]

/-- Exact feasibility of any prescribed signature profile on a finite
graph one-sum. Unlike an abstract minimum recurrence, this theorem
quantifies over actual vertex orders, and is an iff. -/
theorem actual_one_sum_signature_iff {S T : Finset V} {r : V} (target : V → Sig)
    (hrS : r ∈ S) (hrT : r ∈ T) (hover : ∀ u ∈ S, u ∈ T → u = r)
    (hE : EdgesWithinPieces G S T) :
    (∃ F : V → ℤ, RankDistinct (S ∪ T) F ∧
      ∀ v ∈ S ∪ T, orderSignature G (S ∪ T) F v = target v) ↔
    (∃ f g : V → ℤ, RankDistinct S f ∧ RankDistinct T g ∧
      merge (orderSignature G S f r) (orderSignature G T g r) = target r ∧
      (∀ v ∈ S, v ≠ r → orderSignature G S f v = target v) ∧
      (∀ v ∈ T, v ≠ r → orderSignature G T g v = target v)) := by
  constructor
  · rintro ⟨F,hF,hTarget⟩
    refine ⟨F,F,?_,?_,?_,?_,?_⟩
    · intro x hx y hy hxy
      exact hF x (Finset.mem_union.mpr (Or.inl hx)) y
        (Finset.mem_union.mpr (Or.inl hy)) hxy
    · intro x hx y hy hxy
      exact hF x (Finset.mem_union.mpr (Or.inr hx)) y
        (Finset.mem_union.mpr (Or.inr hy)) hxy
    · rw [←orderSignature_restrict_root G F hover]
      exact hTarget r (Finset.mem_union.mpr (Or.inl hrS))
    · intro v hv hn
      rw [←orderSignature_restrict_left G F hv (fun ht => hn (hover v hv ht)) hE]
      exact hTarget v (Finset.mem_union.mpr (Or.inl hv))
    · intro v hv hn
      rw [←orderSignature_restrict_right G F hv (fun hs => hn (hover v hs hv)) hE]
      exact hTarget v (Finset.mem_union.mpr (Or.inr hv))
  · rintro ⟨f,g,hf,hg,hr,hl,ht⟩
    obtain ⟨F,hF,hRoot,hL,hT⟩ := actual_one_sum_order G f g hrS hrT hover hf hg hE
    refine ⟨F,hF,?_⟩
    intro v hv
    by_cases hvR : v = r
    · subst v
      exact hRoot.trans hr
    · rcases Finset.mem_union.mp hv with hs | hT'
      · exact (hL v hs hvR).trans (hl v hs hvR)
      · exact (hT v hT' hvR).trans (ht v hT' hvR)

#print axioms gluedRank_lt_left
#print axioms gluedRank_lt_right
#print axioms gluedRank_distinct
#print axioms rankCount_glued_at_root
#print axioms rankCount_glued_away_left
#print axioms rankCount_glued_away_right
#print axioms orderSignature_glued_root
#print axioms actual_one_sum_order
#print axioms orderSignature_restrict_root
#print axioms actual_one_sum_signature_iff
end ParityBlock
