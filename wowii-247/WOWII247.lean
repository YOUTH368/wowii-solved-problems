import Mathlib

namespace Wowii247

open SimpleGraph
open scoped BigOperators

section Definitions

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Every vertex has a neighbor in the selected set. -/
def TotallyDominates (H : SimpleGraph W) (D : Finset W) : Prop :=
  ∀ v : W, ∃ w ∈ D, H.Adj v w

/-- Minimum cardinality of a total dominating set. -/
noncomputable def totalDominationNumber (H : SimpleGraph W) : ℕ :=
  sInf { k : ℕ | ∃ D : Finset W, TotallyDominates H D ∧ D.card = k }

/-- A vertex-disjoint collection of paths containing every vertex.
The members are the vertex sets of the paths. -/
def IsPathCover (H : SimpleGraph W) (P : Finset (Finset W)) : Prop :=
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ A ∈ P, ∃ (u v : W) (p : H.Walk u v), p.IsPath ∧ A = p.support.toFinset)

/-- Minimum number of vertex-disjoint paths covering the graph. -/
noncomputable def pathCoverNumber (H : SimpleGraph W) : ℕ :=
  sInf { k : ℕ | ∃ P : Finset (Finset W), P.card = k ∧ IsPathCover H P }

end Definitions

abbrev V := Fin 37
abbrev I := Fin 4

/-- Branch labels of nonhub vertices; the value at the hub is never used. -/
def branch (v : V) : I := ⟨(v.val-1)/9, by omega⟩

/-- An ordinary, non-port vertex from each branch. -/
def rep (i : I) : V := ⟨9*i+3, by omega⟩

def port (v : V) : Bool := ((v.val-1)%9) < 2

/-- Four K₉ minus edge branches meeting at a hub adjacent to their two ports. -/
def edge (u v : V) : Bool :=
  if u == 0 then v != 0 && port v
  else if v == 0 then port u
  else (u != v) && (branch u == branch v) && !(port u && port v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem edge_symm : ∀ u v : V, edge u v = edge v u := by decide
private theorem edge_irrefl : ∀ u : V, edge u u = false := by decide

def G : SimpleGraph V where
  Adj u v := edge u v = true
  symm.symm u v h := (edge_symm v u).trans h
  loopless.irrefl u h := Bool.false_ne_true ((edge_irrefl u).symm.trans h)

instance : DecidableRel G.Adj := fun u v =>
  inferInstanceAs (Decidable (edge u v = true))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem degree8 : ∀ v : V, G.degree v = 8 := by decide

private def p0 (v : V) : V := ⟨9*(branch v).val+1, by have := (branch v).isLt; omega⟩

private theorem route : ∀ v : V, v = 0 ∨ G.Adj 0 v ∨ G.Adj 0 (p0 v) ∧ G.Adj (p0 v) v := by
  decide

theorem connected : G.Connected := by
  constructor
  intro u v
  suffices h : ∀ w, G.Reachable 0 w by exact (h u).symm.trans (h v)
  intro w
  rcases route w with rfl | h | ⟨h₁,h₂⟩
  · exact SimpleGraph.Reachable.refl _
  · exact h.reachable
  · exact h₁.reachable.trans h₂.reachable

def td : Finset V := {0,1,10,19,28}

theorem tdW : TotallyDominates G td := by
  change ∀ v : V, ∃ u ∈ td, G.Adj v u
  decide

theorem td_upper : totalDominationNumber G ≤ 5 :=
  Nat.sInf_le ⟨td,tdW,by decide⟩

private theorem edge_same_branch : ∀ u v : V, u ≠ 0 → v ≠ 0 → G.Adj u v → branch u = branch v := by
  decide

private theorem rep_ne : ∀ i : I, rep i ≠ 0 := by decide
private theorem rep_label : ∀ i : I, branch (rep i) = i := by decide

/-- The branches visited by a vertex set, with the hub deleted first. -/
def labels (S : Finset V) : Finset I := (S.erase 0).image branch

private theorem labels_start {u v : V} (p : G.Walk u v) (hn : u ≠ 0) :
    branch u ∈ labels p.support.toFinset := by
  exact Finset.mem_image.mpr ⟨u,Finset.mem_erase.mpr ⟨hn,List.mem_toFinset.mpr p.start_mem_support⟩,rfl⟩

private theorem labels_hub_cons (S : Finset V) : labels (insert 0 S) = labels S := by
  simp only [labels,Finset.erase_insert_eq_erase]

private theorem labels_nonhub_cons (S : Finset V) {u : V} (hn : u ≠ 0) :
    labels (insert u S) = insert (branch u) (labels S) := by
  simp only [labels, Finset.erase_insert_of_ne hn, Finset.image_insert]

/-- A path can gain a new branch only on a departure from the hub.
This form also tracks the case that the current path begins at the hub. -/
theorem labels_walk_bound {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    (labels p.support.toFinset).card ≤
      (if 0 ∈ p.support then 1 else 0) + (if u = 0 then 0 else 1) := by
  induction p with
  | nil =>
    rename_i u
    by_cases hu : u = 0
    · subst u
      simp [labels]
    · simp [labels,hu,Ne.symm hu]
  | @cons u z v huz p ih =>
    have hn := hp.support_nodup
    rw [Walk.support_cons,List.nodup_cons] at hn
    have hp' : p.IsPath := Walk.IsPath.mk' hn.2
    have hi := ih hp'
    rw [Walk.support_cons,List.toFinset_cons]
    by_cases hu : u = 0
    · subst u
      rw [labels_hub_cons]
      have hne : z ≠ 0 := fun h => hn.1 (h ▸ p.start_mem_support)
      simpa [hn.1, hne] using hi
    · rw [if_neg hu]
      have hc : (0 ∈ u :: p.support) ↔ 0 ∈ p.support := by simp [Ne.symm hu]
      rw [if_congr hc rfl rfl, labels_nonhub_cons _ hu]
      by_cases hz : z = 0
      · have ht := Finset.card_insert_le (branch u) (labels p.support.toFinset)
        rw [if_pos hz, add_zero] at hi
        exact ht.trans (Nat.add_le_add_right hi 1)
      · have hm := labels_start p hz
        rw [← edge_same_branch u z hu hz huz] at hm
        rw [Finset.insert_eq_of_mem hm]
        simpa only [if_neg hz] using hi

theorem labels_path_bound {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    (labels p.support.toFinset).card ≤ if 0 ∈ p.support.toFinset then 2 else 1 := by
  have h := labels_walk_bound p hp
  simp only [List.mem_toFinset]
  have hlast : (if u = 0 then 0 else 1 : ℕ) ≤ 1 := by split <;> omega
  by_cases hh : (0 : V) ∈ p.support
  · rw [if_pos hh] at h ⊢
    omega
  · rw [if_neg hh] at h ⊢
    omega

theorem cover_lower (P : Finset (Finset V)) (hP : IsPathCover G P) : 3 ≤ P.card := by
  have hlabel (s : Finset V) (hs : s ∈ P) :
      (labels s).card ≤ if 0 ∈ s then 2 else 1 := by
    obtain ⟨u,v,p,hp,rfl⟩ := hP.2.2 s hs
    exact labels_path_bound p hp
  obtain ⟨s₀,h₀,hmem⟩ := Finset.mem_biUnion.mp (hP.2.1 (Finset.mem_univ (0 : V)))
  change (0 : V) ∈ s₀ at hmem
  have hz (s : Finset V) (hs : s ∈ P.erase s₀) : 0 ∉ s := by
    obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hs
    intro hh
    exact (Finset.disjoint_left.mp (hP.1 s hp s₀ h₀ hne)) hh hmem
  have hothers : (∑ s ∈ P.erase s₀, (labels s).card) ≤ (P.erase s₀).card := by
    calc
      (∑ s ∈ P.erase s₀, (labels s).card) ≤ ∑ _s ∈ P.erase s₀, (1 : ℕ) :=
        Finset.sum_le_sum (fun s hs => by simpa [hz s hs] using hlabel s (Finset.mem_of_mem_erase hs))
      _ = (P.erase s₀).card := by simp
  have htotal : 4 ≤ (P.biUnion labels).card := by
    have hall : (Finset.univ : Finset I) ⊆ P.biUnion labels := by
      intro i _
      obtain ⟨s,hs,hrep⟩ := Finset.mem_biUnion.mp (hP.2.1 (Finset.mem_univ (rep i)))
      exact Finset.mem_biUnion.mpr ⟨s,hs,
        Finset.mem_image.mpr ⟨rep i, Finset.mem_erase.mpr ⟨rep_ne i,hrep⟩,rep_label i⟩⟩
    exact Finset.card_le_card hall
  have hsum := htotal.trans (Finset.card_biUnion_le (s := P) (t := labels))
  have hsep := Finset.sum_erase_add P (fun s => (labels s).card) h₀
  have hlast : (labels s₀).card ≤ 2 := by simpa [hmem] using hlabel s₀ h₀
  rw [Finset.card_erase_of_mem h₀] at hothers
  omega

theorem path_cover_lower : 3 ≤ pathCoverNumber G := by
  apply le_csInf
  · refine ⟨Fintype.card V, Finset.univ.image (fun v : V => ({v} : Finset V)), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_univ]
    · refine ⟨?_, ?_, ?_⟩
      · intro s hs t ht hne
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ht
        simpa using (fun h : u = v => hne (congrArg (fun x : V => ({x} : Finset V)) h))
      · intro v _
        exact Finset.mem_biUnion.mpr ⟨{v},Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,by simp⟩
      · intro s hs
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hs
        exact ⟨u,u,Walk.nil,Walk.IsPath.mk' (by simp), by simp⟩
  · rintro k ⟨P,rfl,hP⟩
    exact cover_lower P hP

theorem refute247 :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, H.Connected ∧
      (∀ v : V, H.degree v = 8) ∧ totalDominationNumber H < 2 * pathCoverNumber H := by
  exact ⟨G,inferInstance,connected,degree8,by have h := td_upper; have h' := path_cover_lower; omega⟩

#print axioms refute247
#print axioms cover_lower

end Wowii247
