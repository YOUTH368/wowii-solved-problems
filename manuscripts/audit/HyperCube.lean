import HyperCycles

noncomputable section
namespace HyperCycles
open Finset

abbrev Bits (n : Cycles) := Fin n.q → Bool
variable {n : Cycles}

def selectEdge (x : Bits n) (i : I n) := if x i.1 then S i else R i
def matching (x : Bits n) : HG n := univ.image (selectEdge x)
def graph (x : Bits n) := pos n ∪ matching x

lemma choiceA (x : Bits n) (i j : I n) : A i ∈ selectEdge x j ↔ j = i := by
  unfold selectEdge
  split <;> simp [eq_comm]

lemma choiceInj (x : Bits n) : Function.Injective (selectEdge x) := by
  intro i j h
  have hi := (choiceA x i i).mpr rfl
  rw [h] at hi
  exact ((choiceA x i j).mp hi).symm

lemma matching_sub (x : Bits n) : matching x ⊆ zero n := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  rw [zero_mem, selectEdge]
  split
  · exact Or.inr ⟨i,rfl⟩
  · exact Or.inl ⟨i,rfl⟩

lemma matching_degree (x : Bits n) (v : V n) : degree (matching x) v = 1 := by
  rcases v with ⟨a,i⟩
  fin_cases a
  · exact degree_image_single _ _ i (choiceA x i)
  · apply degree_image_single (selectEdge x) (B i) (if x i.1 then prev i else i)
    intro j
    by_cases h : j.1 = i.1
    · simp only [selectEdge,h]
      split
      · exact (B_mem_S _ _).trans (index_eq i j)
      · exact (B_mem_R _ _).trans eq_comm
    · have h1 : j ≠ i := fun he => h (congrArg Sigma.fst he)
      have h2 : j ≠ prev i := fun he => h (show j.1 = (prev i).1 from congrArg Sigma.fst he)
      unfold selectEdge
      split <;> split <;> simp [B_mem_S, B_mem_R, index_eq, h2, h1, Ne.symm h1]
  · apply degree_image_single (selectEdge x) (C i) (if x i.1 then i else prev i)
    intro j
    by_cases h : j.1 = i.1
    · simp only [selectEdge,h]
      split
      · exact (C_mem_S _ _).trans eq_comm
      · exact (C_mem_R _ _).trans (index_eq i j)
    · have h1 : j ≠ i := fun he => h (congrArg Sigma.fst he)
      have h2 : j ≠ prev i := fun he => h (show j.1 = (prev i).1 from congrArg Sigma.fst he)
      unfold selectEdge
      split <;> split <;> simp [C_mem_R, C_mem_S, index_eq, h2, h1, Ne.symm h1]

lemma graph_valid (x : Bits n) : graph x ⊆ allEdges n :=
  union_subset pos_valid (fun _ he => (zero_sound (matching_sub x he)).1)

lemma graph_degree (x : Bits n) (v : V n) : degree (graph x) v = degree (Gred n) v := by
  have dd : Disjoint (pos n) (matching x) := pos_zero_disj.mono_right (matching_sub x)
  rw [graph, Gred, degree_union dd, degree_union red_pos_disj, matching_degree, red_degree]

theorem graph_distinct_degrees (x : Bits n) :
    Function.Injective (degree (graph x)) := by
  intro u v h
  rw [graph_degree, graph_degree] at h
  exact distinct_degrees h

lemma select_R (x : Bits n) (i j : I n) :
    selectEdge x j = R i ↔ j = i ∧ x i.1 = false := by
  constructor
  · intro h
    have hji := (choiceA x i j).mp (by rw [h]; simp)
    subst j
    unfold selectEdge at h
    cases hc : x i.1 <;> simp [hc] at h ⊢
    exact (R_ne_S _ _ h.symm).elim
  · rintro ⟨rfl,h⟩; simp [selectEdge,h]

lemma select_S (x : Bits n) (i j : I n) :
    selectEdge x j = S i ↔ j = i ∧ x i.1 = true := by
  constructor
  · intro h
    have hji := (choiceA x i j).mp (by rw [h]; simp)
    subst j
    unfold selectEdge at h
    cases hc : x i.1 <;> simp [hc] at h ⊢
    exact (R_ne_S _ _ h).elim
  · rintro ⟨rfl,h⟩; simp [selectEdge,h]

@[simp] lemma R_matching (x : Bits n) (i : I n) :
    R i ∈ matching x ↔ x i.1 = false := by simp [matching, select_R]

@[simp] lemma S_matching (x : Bits n) (i : I n) :
    S i ∈ matching x ↔ x i.1 = true := by simp [matching, select_S]

@[simp] lemma R_graph (x : Bits n) (i : I n) :
    R i ∈ graph x ↔ x i.1 = false := by simp [graph,pos,R_weight]

@[simp] lemma S_graph (x : Bits n) (i : I n) :
    S i ∈ graph x ↔ x i.1 = true := by simp [graph,pos,S_weight]

theorem graph_inj : Function.Injective (@graph n) := by
  intro x z h
  funext j
  have hh : x j = true ↔ z j = true := by
    rw [← show S (n := n) ⟨j,0⟩ ∈ graph x ↔ x j = true from S_graph _ _,
        ← show S (n := n) ⟨j,0⟩ ∈ graph z ↔ z j = true from S_graph _ _, h]
  cases hx : x j <;> cases hz : z j <;> simp [hx,hz] at hh ⊢

lemma classify_zero (D : HG n) (hD : D ⊆ zero n)
    (hd : ∀ v, degree D v = 1) : ∃ x : Bits n, D = matching x := by
  have ha (i : I n) : picked D (R i) + picked D (S i) = 1 := by
    rw [← degree_eq_pair hD (A i) (links_A i) (R_ne_S i i), hd]
  have hb (i : I n) : picked D (R (succ i)) + picked D (S i) = 1 := by
    rw [← degree_eq_pair hD (B (succ i)) (links_B i) (R_ne_S (succ i) i), hd]
  have hs (i : I n) : picked D (S (succ i)) = picked D (S i) := by
    linarith only [ha (succ i), hb i]
  have hall (i : I n) : picked D (S i) = picked D (S ⟨i.1,0⟩) :=
    cyclic_constant (fun j => picked D (S j)) hs i
  let x : Bits n := fun j => decide (S (n := n) ⟨j,0⟩ ∈ D)
  have hS (i : I n) : S i ∈ D ↔ x i.1 = true := by
    have h := hall i
    by_cases h0 : S (n := n) ⟨i.1,0⟩ ∈ D <;> simp [x,picked,h0] at h ⊢ <;> exact h
  have hR (i : I n) : R i ∈ D ↔ x i.1 = false := by
    have h := ha i
    cases hc : x i.1 <;> simp [picked,hS i,hc] at h ⊢ <;> exact h
  refine ⟨x, ?_⟩
  ext e
  by_cases he : e ∈ zero n
  · rcases zero_mem.mp he with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (hR i).trans (R_matching x i).symm
    · exact (hS i).trans (S_matching x i).symm
  · exact iff_of_false (fun h => he (hD h)) (fun h => he (matching_sub x h))

theorem fiber_iff (H : HG n) :
    (H ⊆ allEdges n ∧ ∀ v, degree H v = degree (Gred n) v) ↔ ∃ x : Bits n, H = graph x := by
  constructor
  · rintro ⟨hv,hd⟩
    have ⟨hpos, hn⟩ := pos_forced hv hd
    let D := H \ (pos n)
    have hDH : D ∪ (pos n) = H := Finset.sdiff_union_of_subset hpos
    have hdisj : Disjoint D (pos n) := Finset.disjoint_left.mpr (fun _ he =>
      (Finset.mem_sdiff.mp he).2)
    have hDzero : D ⊆ (zero n) := by
      intro e he
      rw [← zero_exact]
      obtain ⟨heH, hnp⟩ := Finset.mem_sdiff.mp he
      refine Finset.mem_filter.mpr ⟨hv heH, le_antisymm ?_ (hn e heH)⟩
      by_contra! h
      exact hnp (Finset.mem_filter.mpr ⟨hv heH,h⟩)
    have hDdeg (v : V n) : degree D v = 1 := by
      have he := hd v
      rw [← hDH, degree_union hdisj, Gred, degree_union red_pos_disj, red_degree] at he
      omega
    obtain ⟨x,hx⟩ := classify_zero D hDzero hDdeg
    exact ⟨x, by rw [← hDH,hx,graph,Finset.union_comm]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨graph_valid x, graph_degree x⟩

def fiberEquiv (n : Cycles) :
    Bits n ≃ {H : HG n // H ⊆ allEdges n ∧ ∀ v, degree H v = degree (Gred n) v} :=
  Equiv.ofBijective (fun x : Bits n => ⟨graph x,graph_valid x,graph_degree x⟩)
    ⟨fun _ _ he => graph_inj (congrArg Subtype.val he), by
      rintro ⟨H, hh⟩
      obtain ⟨x,hx⟩ := (fiber_iff H).mp hh
      exact ⟨x,Subtype.ext hx.symm⟩⟩

theorem fiber_card (n : Cycles) :
    Fintype.card {H : HG n // H ⊆ allEdges n ∧ ∀ v, degree H v = degree (Gred n) v} =
      2^n.q := by
  rw [← Fintype.card_congr (fiberEquiv n)]
  simp [Bits]

theorem vertex_card (n : Cycles) :
    Fintype.card (V n) = 3 * ∑ j, (n.r j + 3) := by
  simp [V,I,Fintype.card_sigma]

lemma choice_other (x z : Bits n) (i : I n) :
    selectEdge x i ∈ graph z ↔ x i.1 = z i.1 := by
  unfold selectEdge
  cases hx : x i.1 <;> cases hz : z i.1 <;> simp only [Bool.false_eq_true, ↓reduceIte, S_graph, R_graph, hz, iff_self, Bool.true_eq_false]

lemma difference (x z : Bits n) :
    graph x \ graph z = (univ.filter fun i : I n => x i.1 ≠ z i.1).image (selectEdge x) := by
  ext e
  constructor
  · intro he
    obtain ⟨hx,hz⟩ := mem_sdiff.mp he
    rcases mem_union.mp hx with hp | hm
    · exact (hz (mem_union_left _ hp)).elim
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mt (choice_other _ _ i).mpr hz⟩,rfl⟩
  · intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact mem_sdiff.mpr ⟨(choice_other x x i).mpr rfl,mt (choice_other x z i).mp (mem_filter.mp hi).2⟩

def cost (x z : Bits n) : ℕ := ∑ j, if x j = z j then 0 else n.r j + 3

theorem exact_cost (x z : Bits n) : (graph x \ graph z).card = cost x z := by
  rw [difference,card_image_of_injective _ (choiceInj x)]
  rw [← Nat.cast_id ((univ.filter fun i : I n => x i.1 ≠ z i.1).card), ← Finset.sum_boole]
  rw [show (univ : Finset (I n)) = univ.sigma (fun j => (univ : Finset (Fin (n.r j + 3)))) by ext; simp]
  rw [Finset.sum_sigma]
  unfold cost
  apply sum_congr rfl
  intro j _
  by_cases h : x j = z j <;> simp [h]

end HyperCycles

