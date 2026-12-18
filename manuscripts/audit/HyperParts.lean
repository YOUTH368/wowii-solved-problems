import HyperPadding
noncomputable section
namespace HyperCycles
open Finset
variable {n : Cycles}

def legal (e : Edge n) : Prop := ∃ i j k : I n, e = triple (A i) (B j) (C k)
open scoped Classical
def tri (x : Bits n) := (graph x).filter legal
def missing (n : Cycles) := (pos n).filter (fun e => ¬ legal e)

lemma legal_zero {e : Edge n} (h : e ∈ zero n) : legal e := by
  rcases zero_mem.mp h with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact ⟨i,i,succ i,rfl⟩
  · exact ⟨i,succ i,i,rfl⟩

lemma full (x : Bits n) : tri x ∪ missing n = graph x := by
  ext e
  by_cases h : legal e
  · simp [tri,missing,h]
  · have hm : e ∉ matching x := fun he => h (legal_zero (matching_sub x he))
    simp [tri,missing,h,graph,hm]

lemma miss_disj {H : HG n} (h : ∀ e ∈ H, legal e) : Disjoint H (missing n) :=
  disjoint_left.mpr fun e he hm => (mem_filter.mp hm).2 (h e he)

lemma tri_legal (x : Bits n) : ∀ e ∈ tri x, legal e := fun _ h => (mem_filter.mp h).2

theorem tri_degree (x z : Bits n) (v : V n) : degree (tri x) v = degree (tri z) v := by
  have h := (graph_degree x v).trans (graph_degree z v).symm
  rw [← full x, ← full z, degree_union (miss_disj (tri_legal x)),
    degree_union (miss_disj (tri_legal z))] at h
  exact Nat.add_right_cancel h

theorem tri_fiber (x : Bits n) (H : HG n) :
    ((∀ e ∈ H, legal e) ∧ ∀ v, degree H v = degree (tri x) v) ↔ ∃ z : Bits n, H = tri z := by
  constructor
  · rintro ⟨hl,hd⟩
    have hv : H ∪ missing n ⊆ allEdges n := by
      refine union_subset ?_ ((filter_subset _ _).trans pos_valid)
      intro e he
      obtain ⟨i,j,k,rfl⟩ := hl e he
      exact (allEdges_iff_card _).mpr (card_eq_three.mpr ⟨_,_,_,by simp [A,B],by simp [A,C],
        by simp [B,C],rfl⟩)
    have hh (v : V n) : degree (H ∪ missing n) v = degree (Gred n) v := by
      rw [degree_union (miss_disj hl),hd,← degree_union (miss_disj (tri_legal x)),full,graph_degree]
    obtain ⟨z,hz⟩ := (fiber_iff _).mp ⟨hv,hh⟩
    refine ⟨z,?_⟩
    ext e
    by_cases h : legal e
    · simp [tri,← hz,missing,h]
    · simp [tri,h,show e ∉ H from fun he => h (hl e he)]
  · rintro ⟨z,rfl⟩
    exact ⟨tri_legal z,tri_degree z x⟩

theorem tri_inj : Function.Injective (@tri n) := by
  intro x z h
  apply graph_inj
  rw [← full x,← full z,h]

theorem tri_difference (x z : Bits n) : tri x \ tri z = graph x \ graph z := by
  ext e
  by_cases h : legal e
  · simp [tri,h]
  · have hm (t : Bits n) : e ∉ matching t := fun he => h (legal_zero (matching_sub t he))
    simp [tri,h,graph,hm]

theorem tri_cost (x z : Bits n) : (tri x \ tri z).card = cost x z := by
  rw [tri_difference,exact_cost]

theorem tri_step (n : Cycles) (b : ℕ) :
    (fun x z : Bits n => (tri x \ tri z).card ≤ b) = edgeStep b := by
  funext x z
  rw [tri_difference]
  rfl

def flip (n : Cycles) : V n ≃ V n := Equiv.prodCongr (Equiv.swap 1 2) (Equiv.refl _)

lemma swap_triple (i j k : I n) :
    HyperPadding.renameEdge (flip n) (triple (A i) (B j) (C k)) = triple (A i) (B k) (C j) := by
  have ha (t : I n) : flip n (A t) = A t := by simp [flip,A,Equiv.swap_apply_def]
  have hb (t : I n) : flip n (B t) = C t := by simp [flip,B,C]
  have hc (t : I n) : flip n (C t) = B t := by simp [flip,B,C]
  simp only [HyperPadding.renameEdge,triple,map_insert,map_singleton,Equiv.toEmbedding_apply,ha,hb,hc]
  rw [Finset.pair_comm]

theorem swap_parts (x : Bits n) :
    HyperPadding.rename (flip n) (tri x) = tri (fun j => !(x j)) := by
  let z : Bits n := fun j => !(x j)
  have sub (t : Bits n) : HyperPadding.rename (flip n) (tri t) ⊆ tri (fun j => !(t j)) := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    change HyperPadding.renameEdge (flip n) f ∈ _
    obtain ⟨hg,hl⟩ := mem_filter.mp hf
    rcases mem_union.mp hg with hp | hm
    · obtain ⟨i,j,k,rfl⟩ := hl
      rw [swap_triple]
      refine mem_filter.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨?_,?_⟩),⟨_,_,_,rfl⟩⟩
      · rw [← swap_triple,allEdges_iff_card,HyperPadding.renameEdge,card_map]
        exact (allEdges_iff_card _).mp (pos_valid hp)
      · have hw := (mem_filter.mp hp).2
        rw [edgeWeight_triple (by simp [A,B]) (by simp [A,C]) (by simp [B,C]), mixed_weight] at hw ⊢
        linarith
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hm
      cases h : t i.1
      · have hs : legal (S i) := ⟨_,_,_,rfl⟩
        simp only [selectEdge,h,Bool.false_eq_true,↓reduceIte,R,swap_triple]
        change S i ∈ tri _
        simp [tri,hs,h]
      · have hr : legal (R i) := ⟨_,_,_,rfl⟩
        simp only [selectEdge,h,↓reduceIte,S,swap_triple]
        change R i ∈ tri _
        simp [tri,hr,h]
  apply eq_of_subset_of_card_le (sub x)
  have h := card_le_card (sub z)
  simpa [HyperPadding.rename,z] using h

