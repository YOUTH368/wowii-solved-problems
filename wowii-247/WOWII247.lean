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

namespace Wowii247
open SimpleGraph
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem rep_neighbor_branch : ∀ i : I, ∀ w : V,
    G.Adj (rep i) w → w ≠ 0 ∧ branch w = i := by decide

theorem td_lower_card (D : Finset V) (hD : TotallyDominates G D) :
    5 ≤ D.card := by
  classical
  have hex (i : I) : ∃ w : V, w ∈ D ∧ w ≠ 0 ∧ branch w = i := by
    obtain ⟨w, hw, ha⟩ := hD (rep i)
    exact ⟨w, hw, rep_neighbor_branch i w ha⟩
  choose f hf hf0 hfl using hex
  have hinj : Function.Injective f := by
    intro i j e
    simpa only [hfl] using congrArg branch e
  let A : Finset V := Finset.univ.image f
  have hAD : A ⊆ D := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    exact hf i
  have hA : A.card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    rfl
  by_contra h
  have he : A = D := Finset.eq_of_subset_of_card_le hAD (by omega)
  obtain ⟨w, hw, ha⟩ := hD (f 0)
  rw [← he] at hw
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
  have hbranch := edge_same_branch (f 0) (f j) (hf0 0) (hf0 j) ha
  rw [hfl, hfl] at hbranch
  subst j
  exact G.loopless.irrefl _ ha

theorem totalDominationNumber_eq : totalDominationNumber G = 5 := by
  refine le_antisymm td_upper ?_
  apply le_csInf
  · exact ⟨5, td, tdW, by decide⟩
  · rintro k ⟨D, hD, rfl⟩
    exact td_lower_card D hD

private def explicitWalk0 : G.Walk 9 18 :=
Walk.cons (by decide : G.Adj 9 8) (Walk.cons (by decide : G.Adj 8 7) (Walk.cons (by decide : G.Adj 7 6) (Walk.cons (by decide : G.Adj 6 5) (Walk.cons (by decide : G.Adj 5 4) (Walk.cons (by decide : G.Adj 4 2) (Walk.cons (by decide : G.Adj 2 3) (Walk.cons (by decide : G.Adj 3 1) (Walk.cons (by decide : G.Adj 1 0) (Walk.cons (by decide : G.Adj 0 10) (Walk.cons (by decide : G.Adj 10 12) (Walk.cons (by decide : G.Adj 12 11) (Walk.cons (by decide : G.Adj 11 13) (Walk.cons (by decide : G.Adj 13 14) (Walk.cons (by decide : G.Adj 14 15) (Walk.cons (by decide : G.Adj 15 16) (Walk.cons (by decide : G.Adj 16 17) (Walk.cons (by decide : G.Adj 17 18) (Walk.nil))))))))))))))))))
private theorem explicitWalk0_support : explicitWalk0.support = [9,8,7,6,5,4,2,3,1,0,10,12,11,13,14,15,16,17,18] := rfl

private def explicitWalk1 : G.Walk 19 27 :=
Walk.cons (by decide : G.Adj 19 21) (Walk.cons (by decide : G.Adj 21 20) (Walk.cons (by decide : G.Adj 20 22) (Walk.cons (by decide : G.Adj 22 23) (Walk.cons (by decide : G.Adj 23 24) (Walk.cons (by decide : G.Adj 24 25) (Walk.cons (by decide : G.Adj 25 26) (Walk.cons (by decide : G.Adj 26 27) (Walk.nil))))))))
private theorem explicitWalk1_support : explicitWalk1.support = [19,21,20,22,23,24,25,26,27] := rfl

private def explicitWalk2 : G.Walk 28 36 :=
Walk.cons (by decide : G.Adj 28 30) (Walk.cons (by decide : G.Adj 30 29) (Walk.cons (by decide : G.Adj 29 31) (Walk.cons (by decide : G.Adj 31 32) (Walk.cons (by decide : G.Adj 32 33) (Walk.cons (by decide : G.Adj 33 34) (Walk.cons (by decide : G.Adj 34 35) (Walk.cons (by decide : G.Adj 35 36) (Walk.nil))))))))
private theorem explicitWalk2_support : explicitWalk2.support = [28,30,29,31,32,33,34,35,36] := rfl

private def explicitCover : Finset (Finset V) :=
  {explicitWalk0.support.toFinset, explicitWalk1.support.toFinset,
   explicitWalk2.support.toFinset}

theorem explicitCover_isPathCover : IsPathCover G explicitCover := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA B hB hne
    simp only [explicitCover, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    all_goals first | exact (hne rfl).elim | decide
  · decide
  · intro A hA
    simp only [explicitCover, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨_, _, explicitWalk0, Walk.IsPath.mk' (by rw [explicitWalk0_support]; decide), rfl⟩
    · exact ⟨_, _, explicitWalk1, Walk.IsPath.mk' (by rw [explicitWalk1_support]; decide), rfl⟩
    · exact ⟨_, _, explicitWalk2, Walk.IsPath.mk' (by rw [explicitWalk2_support]; decide), rfl⟩

theorem pathCoverNumber_eq : pathCoverNumber G = 3 := by
  refine le_antisymm ?_ path_cover_lower
  exact Nat.sInf_le ⟨explicitCover, by decide, explicitCover_isPathCover⟩

#print axioms totalDominationNumber_eq
#print axioms pathCoverNumber_eq
end Wowii247

namespace Wowii247Family
open SimpleGraph
open scoped BigOperators

abbrev B (m : ℕ) := Fin (m+2)
abbrev J (m : ℕ) := Fin (2*(m+2)+1)
abbrev W (m : ℕ) := Option (B m × J m)

def port {m : ℕ} (j : J m) : Prop := j = 0 ∨ j = 1
instance {m : ℕ} (j : J m) : Decidable (port j) := inferInstanceAs (Decidable (j = 0 ∨ j = 1))

def A {m : ℕ} : W m → W m → Prop
  | none, none => False
  | none, some (_,j) | some (_,j), none => port j
  | some (i,j), some (i',j') => i = i' ∧ j ≠ j' ∧ ¬ (port j ∧ port j')

def G (m : ℕ) : SimpleGraph (W m) where
  Adj := A
  symm := ⟨by
    intro a b h
    cases a with
    | none => cases b <;> exact h
    | some a =>
      cases b with
      | none => exact h
      | some b =>
        obtain ⟨a,j⟩ := a
        obtain ⟨b,k⟩ := b
        exact ⟨h.1.symm,h.2.1.symm,fun hk => h.2.2 hk.symm⟩⟩
  loopless := ⟨by
    intro a h
    cases a with
    | none => exact h
    | some a =>
      obtain ⟨i,j⟩ := a
      exact h.2.1 rfl⟩

instance (m : ℕ) : DecidableRel (G m).Adj := by
  intro a b
  cases a with
  | none => cases b with
    | none => exact isFalse id
    | some b => obtain ⟨i,j⟩ := b; exact inferInstanceAs (Decidable (port j))
  | some a => cases b with
    | none => obtain ⟨i,j⟩ := a; exact inferInstanceAs (Decidable (port j))
    | some b =>
      obtain ⟨i,j⟩ := a
      obtain ⟨i',j'⟩ := b
      exact inferInstanceAs (Decidable (i = i' ∧ j ≠ j' ∧ ¬ (port j ∧ port j')))

@[simp] theorem adj_hub {m : ℕ} (i : B m) (j : J m) :
    (G m).Adj none (some (i,j)) ↔ port j := Iff.rfl

@[simp] theorem adj_hub' {m : ℕ} (i : B m) (j : J m) :
    (G m).Adj (some (i,j)) none ↔ port j := Iff.rfl

@[simp] theorem adj_branch {m : ℕ} (i i' : B m) (j j' : J m) :
    (G m).Adj (some (i,j)) (some (i',j')) ↔ i=i' ∧ j≠j' ∧ ¬ (port j ∧ port j') := Iff.rfl

private theorem port_zero (m : ℕ) : port (0 : J m) := Or.inl rfl
private theorem not_port_two (m : ℕ) : ¬ port (2 : J m) := by
  intro h
  rcases h with h | h
  · have hv := congrArg Fin.val h
    change 2 = 0 at hv
    omega
  · have hv := congrArg Fin.val h
    change 2 = 1 at hv
    omega

theorem connected (m : ℕ) : (G m).Connected := by
  constructor
  have h (u : W m) : (G m).Reachable none u := by
    cases u with
    | none => exact .rfl
    | some p =>
      obtain ⟨i,j⟩ := p
      by_cases h : port j
      · exact ((adj_hub i j).2 h).reachable
      · have h0 := port_zero m
        have hj : (0 : J m) ≠ j := fun e => h (e ▸ h0)
        exact ((adj_hub i 0).2 h0).reachable.trans
          (((adj_branch i i 0 j).2 ⟨rfl,hj,fun hp => h hp.2⟩).reachable)
  exact fun u v => (h u).symm.trans (h v)

noncomputable def pick (m : ℕ) : Finset (W m) :=
  insert none (Finset.univ.image (fun i : B m => some (i, (0 : J m))))

theorem pick_card (m : ℕ) : (pick m).card = m+3 := by
  classical
  unfold pick
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective]
  · simp [B]
  · intro i j h
    simpa using h

theorem pick_dominates (m : ℕ) : Wowii247.TotallyDominates (G m) (pick m) := by
  classical
  intro v
  cases v with
  | none => exact ⟨some (0,0), by simp [pick], (adj_hub _ _).2 (port_zero m)⟩
  | some p =>
    obtain ⟨i,j⟩ := p
    by_cases h : port j
    · exact ⟨none, by simp [pick], (adj_hub' _ _).2 h⟩
    · have hj : j ≠ (0 : J m) := fun e => h (e.symm ▸ port_zero m)
      exact ⟨some (i,0),by simp [pick], (adj_branch _ _ _ _).2 ⟨rfl,hj,fun hp => h hp.1⟩⟩

theorem domination_lower (m : ℕ) (D : Finset (W m)) (hD : Wowii247.TotallyDominates (G m) D) :
    m+3 ≤ D.card := by
  classical
  have hex (i : B m) : ∃ j : J m, some (i,j) ∈ D := by
    obtain ⟨w, hw, ha⟩ := hD (some (i, 2))
    cases w with
    | none => exact (not_port_two m ((adj_hub' _ _).1 ha)).elim
    | some p =>
      obtain ⟨b,j⟩ := p
      have hh := ((adj_branch _ _ _ _).1 ha).1
      subst b
      exact ⟨j,hw⟩
  choose f hf using hex
  let F : B m → W m := fun i => some (i,f i)
  let S : Finset (W m) := Finset.univ.image F
  have hS : S ⊆ D := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    exact hf i
  have hcard : S.card = m+2 := by
    rw [Finset.card_image_of_injective, Finset.card_univ]
    · simp [B]
    · intro i j h
      have hp := Option.some.inj h
      exact congrArg Prod.fst hp
  by_contra hh
  have he : S = D := Finset.eq_of_subset_of_card_le hS (by omega)
  obtain ⟨w, hw, ha⟩ := hD (F 0)
  rw [← he] at hw
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
  change (G m).Adj (some (0,f 0)) (some (i,f i)) at ha
  obtain ⟨hi, hne, -⟩ := (adj_branch _ _ _ _).1 ha
  subst i
  exact hne rfl

theorem totalDominationNumber_eq (m : ℕ) : Wowii247.totalDominationNumber (G m) = m+3 := by
  refine le_antisymm (Nat.sInf_le ⟨pick m, pick_dominates m, pick_card m⟩) ?_
  apply le_csInf
  · exact ⟨m+3, pick m, pick_dominates m, pick_card m⟩
  · rintro k ⟨D,hD,rfl⟩
    exact domination_lower m D hD

end Wowii247Family

namespace Wowii247Family
open SimpleGraph
open scoped BigOperators

private def block (i : B m) : Finset (W m) := Finset.univ.image (fun j : J m => some (i,j))

private def ports (m : ℕ) : Finset (J m) := {0,1}

private theorem mem_ports (j : J m) : j ∈ ports m ↔ port j := by
  simp [ports, port]

private theorem zero_ne_one (m : ℕ) : (0 : J m) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  change 0 = 1 at hv
  omega

private theorem ports_card (m : ℕ) : (ports m).card = 2 := by
  simp [ports, zero_ne_one m]

private theorem block_card (i : B m) : (block i).card = 2*(m+2)+1 := by
  unfold block
  rw [Finset.card_image_of_injective]
  · simp [J]
  · intro k l hh
    exact congrArg Prod.snd (Option.some.inj hh)

private theorem block_some (i b : B m) (j : J m) :
    some (b,j) ∈ block i ↔ b = i := by
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
    exact (congrArg Prod.fst (Option.some.inj hk)).symm
  · rintro rfl
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

private theorem block_none (i : B m) : none ∉ block i := by simp [block]

private def localPorts (i : B m) : Finset (W m) := (ports m).image (fun j => some (i,j))

private theorem localPorts_card (i : B m) : (localPorts i).card = 2 := by
  unfold localPorts
  rw [Finset.card_image_of_injective, ports_card]
  intro k l hh
  exact congrArg Prod.snd (Option.some.inj hh)

private theorem localPorts_sub (i : B m) : localPorts i ⊆ block i := by
  intro w hw
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
  exact (block_some _ _ _).2 rfl

private theorem localPorts_some (i b : B m) (j : J m) :
    some (b,j) ∈ localPorts i ↔ b = i ∧ port j := by
  constructor
  · intro h
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact ⟨rfl,(mem_ports _).1 hk⟩
  · rintro ⟨rfl,h⟩
    exact Finset.mem_image.mpr ⟨j,(mem_ports _).2 h,rfl⟩

theorem regular (m : ℕ) (v : W m) : (G m).degree v = 2*(m+2) := by
  classical
  change ((G m).neighborFinset v).card = _
  cases v with
  | none =>
    let P : Finset (W m) :=
      ((Finset.univ : Finset (B m)).product (ports m)).image (fun p => some p)
    have he : (G m).neighborFinset none = P := by
      ext w
      cases w with
      | none => simp [P]
      | some p =>
        obtain ⟨i,j⟩ := p
        simp [P, mem_ports, SimpleGraph.mem_neighborFinset]
    rw [he, Finset.card_image_of_injective _ (Option.some_injective _)]
    change ((Finset.univ : Finset (B m)) ×ˢ ports m).card = _
    rw [Finset.card_product, Finset.card_univ, ports_card]
    simp [B, Nat.mul_comm]
  | some p =>
    obtain ⟨i,j⟩ := p
    by_cases hp : port j
    · have he : (G m).neighborFinset (some (i,j)) = insert none (block i \ localPorts i) := by
        ext w
        cases w with
        | none => simp [hp]
        | some w =>
          obtain ⟨b,k⟩ := w
          simp only [SimpleGraph.mem_neighborFinset, adj_branch, hp, true_and,
            Finset.mem_insert, Option.some_ne_none, false_or, Finset.mem_sdiff, block_some,
            localPorts_some]
          constructor
          · rintro ⟨rfl, -, hk⟩
            exact ⟨rfl, fun h => hk h.2⟩
          · rintro ⟨rfl,hk⟩
            exact ⟨rfl,fun e => hk ⟨rfl,e ▸ hp⟩,fun h => hk ⟨rfl,h⟩⟩
      rw [he, Finset.card_insert_of_notMem (fun h => block_none i (Finset.mem_sdiff.mp h).1),
        Finset.card_sdiff_of_subset (localPorts_sub i), block_card, localPorts_card]
      omega
    · have he : (G m).neighborFinset (some (i,j)) = (block i).erase (some (i,j)) := by
        ext w
        cases w with
        | none => simp [hp, block_none]
        | some w =>
          obtain ⟨b,k⟩ := w
          simp only [SimpleGraph.mem_neighborFinset, adj_branch, hp, false_and, not_false_eq_true,
            and_true, Finset.mem_erase, block_some]
          constructor
          · rintro ⟨rfl,h⟩
            exact ⟨fun hh => h (congrArg Prod.snd (Option.some.inj hh)).symm,rfl⟩
          · rintro ⟨h,rfl⟩
            exact ⟨rfl,fun e => by cases e; exact h rfl⟩
      rw [he, Finset.card_erase_of_mem ((block_some i i j).2 rfl), block_card]
      omega

end Wowii247Family

namespace Wowii247Family
open SimpleGraph
open scoped BigOperators

private def branch : W m → B m
  | none => 0
  | some (i,_) => i

private def rep (i : B m) : W m := some (i,2)
private theorem rep_ne (i : B m) : rep i ≠ none := Option.some_ne_none _
private theorem rep_label (i : B m) : branch (rep i) = i := rfl

private theorem edge_same_branch : ∀ u v : W m, u ≠ none → v ≠ none →
    (G m).Adj u v → branch u = branch v := by
  intro u v hu hv ha
  cases u with
  | none => exact (hu rfl).elim
  | some u =>
    cases v with
    | none => exact (hv rfl).elim
    | some v =>
      obtain ⟨a,b⟩ := u
      obtain ⟨c,d⟩ := v
      exact ((adj_branch _ _ _ _).1 ha).1

/-- The branches visited by a vertex set, with the hub deleted first. -/
def labels (S : Finset (W m)) : Finset (B m) := (S.erase none).image branch

private theorem labels_start {u v : W m} (p : (G m).Walk u v) (hn : u ≠ none) :
    branch u ∈ labels p.support.toFinset := by
  exact Finset.mem_image.mpr ⟨u,Finset.mem_erase.mpr ⟨hn,List.mem_toFinset.mpr p.start_mem_support⟩,rfl⟩

private theorem labels_hub_cons (S : Finset (W m)) : labels (insert none S) = labels S := by
  simp only [labels,Finset.erase_insert_eq_erase]

private theorem labels_nonhub_cons (S : Finset (W m)) {u : W m} (hn : u ≠ none) :
    labels (insert u S) = insert (branch u) (labels S) := by
  simp only [labels, Finset.erase_insert_of_ne hn, Finset.image_insert]

/-- A path can gain a new branch only on a departure from the hub.
This form also tracks the case that the current path begins at the hub. -/
theorem labels_walk_bound {u v : W m} (p : (G m).Walk u v) (hp : p.IsPath) :
    (labels p.support.toFinset).card ≤
      (if none ∈ p.support then 1 else 0) + (if u = none then 0 else 1) := by
  induction p with
  | nil =>
    rename_i u
    by_cases hu : u = none
    · subst u
      simp [labels]
    · simp [labels,hu,Ne.symm hu]
  | @cons u z v huz p ih =>
    have hn := hp.support_nodup
    rw [Walk.support_cons,List.nodup_cons] at hn
    have hp' : p.IsPath := Walk.IsPath.mk' hn.2
    have hi := ih hp'
    rw [Walk.support_cons,List.toFinset_cons]
    by_cases hu : u = none
    · subst u
      rw [labels_hub_cons]
      have hne : z ≠ none := fun h => hn.1 (h ▸ p.start_mem_support)
      simpa [hn.1, hne] using hi
    · rw [if_neg hu]
      have hc : (none ∈ u :: p.support) ↔ none ∈ p.support := by simp [Ne.symm hu]
      rw [if_congr hc rfl rfl, labels_nonhub_cons _ hu]
      by_cases hz : z = none
      · have ht := Finset.card_insert_le (branch u) (labels p.support.toFinset)
        rw [if_pos hz, add_zero] at hi
        exact ht.trans (Nat.add_le_add_right hi 1)
      · have hm := labels_start p hz
        rw [← edge_same_branch u z hu hz huz] at hm
        rw [Finset.insert_eq_of_mem hm]
        simpa only [if_neg hz] using hi

theorem labels_path_bound {u v : W m} (p : (G m).Walk u v) (hp : p.IsPath) :
    (labels p.support.toFinset).card ≤ if none ∈ p.support.toFinset then 2 else 1 := by
  have h := labels_walk_bound p hp
  simp only [List.mem_toFinset]
  have hlast : (if u = none then 0 else 1 : ℕ) ≤ 1 := by split <;> omega
  by_cases hh : (none : W m) ∈ p.support
  · rw [if_pos hh] at h ⊢
    omega
  · rw [if_neg hh] at h ⊢
    omega

theorem cover_lower (P : Finset (Finset (W m))) (hP : Wowii247.IsPathCover (G m) P) : m+1 ≤ P.card := by
  have hlabel (s : Finset (W m)) (hs : s ∈ P) :
      (labels s).card ≤ if none ∈ s then 2 else 1 := by
    obtain ⟨u,v,p,hp,rfl⟩ := hP.2.2 s hs
    exact labels_path_bound p hp
  obtain ⟨s₀,h₀,hmem⟩ := Finset.mem_biUnion.mp (hP.2.1 (Finset.mem_univ (none : W m)))
  change (none : W m) ∈ s₀ at hmem
  have hz (s : Finset (W m)) (hs : s ∈ P.erase s₀) : none ∉ s := by
    obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hs
    intro hh
    exact (Finset.disjoint_left.mp (hP.1 s hp s₀ h₀ hne)) hh hmem
  have hothers : (∑ s ∈ P.erase s₀, (labels s).card) ≤ (P.erase s₀).card := by
    calc
      (∑ s ∈ P.erase s₀, (labels s).card) ≤ ∑ _s ∈ P.erase s₀, (1 : ℕ) :=
        Finset.sum_le_sum (fun s hs => by simpa [hz s hs] using hlabel s (Finset.mem_of_mem_erase hs))
      _ = (P.erase s₀).card := by simp
  have htotal : m+2 ≤ (P.biUnion labels).card := by
    have hall : (Finset.univ : Finset (B m)) ⊆ P.biUnion labels := by
      intro i _
      obtain ⟨s,hs,hrep⟩ := Finset.mem_biUnion.mp (hP.2.1 (Finset.mem_univ (rep i)))
      exact Finset.mem_biUnion.mpr ⟨s,hs,
        Finset.mem_image.mpr ⟨rep i, Finset.mem_erase.mpr ⟨rep_ne i,hrep⟩,rep_label i⟩⟩
    simpa [B] using Finset.card_le_card hall
  have hsum : m+2 ≤ ∑ s ∈ P, (labels s).card :=
    htotal.trans (Finset.card_biUnion_le (s := P) (t := labels))
  have hsep := Finset.sum_erase_add P (fun s => (labels s).card) h₀
  have hlast : (labels s₀).card ≤ 2 := by simpa [hmem] using hlabel s₀ h₀
  have hcard := Finset.card_erase_add_one h₀
  omega

theorem path_cover_lower : m+1 ≤ Wowii247.pathCoverNumber (G m) := by
  apply le_csInf
  · refine ⟨Fintype.card (W m), Finset.univ.image (fun v : W m => ({v} : Finset (W m))), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_univ]
    · refine ⟨?_, ?_, ?_⟩
      · intro s hs t ht hne
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ht
        simpa using (fun h : u = v => hne (congrArg (fun x : W m => ({x} : Finset (W m))) h))
      · intro v _
        exact Finset.mem_biUnion.mpr ⟨{v},Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,by simp⟩
      · intro s hs
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hs
        exact ⟨u,u,Walk.nil,Walk.IsPath.mk' (by simp), by simp⟩
  · rintro k ⟨P,rfl,hP⟩
    exact cover_lower P hP


theorem card_vertices (m : ℕ) : Fintype.card (W m) = (m+2)*(2*(m+2)+1)+1 := by
  simp [W, B, J]

theorem refute247 (m : ℕ) (hm : 2 ≤ m) :
    ∃ H : SimpleGraph (W m), ∃ _ : DecidableRel H.Adj, H.Connected ∧
      (∀ v : W m, H.degree v = 2*(m+2)) ∧
      Wowii247.totalDominationNumber H < 2 * Wowii247.pathCoverNumber H := by
  exact ⟨G m,inferInstance,connected m,regular m,by
    rw [totalDominationNumber_eq]
    have h := path_cover_lower (m := m)
    omega⟩

theorem unbounded_gap (k : ℕ) : ∃ m : ℕ,
    (G m).Connected ∧
    (∀ v : W m, (G m).degree v = 2*(m+2)) ∧
    Wowii247.totalDominationNumber (G m) + k < 2*Wowii247.pathCoverNumber (G m) := by
  refine ⟨k+2,connected _,regular _,?_⟩
  rw [totalDominationNumber_eq]
  have h := path_cover_lower (m := k+2)
  omega

#print axioms refute247
#print axioms unbounded_gap
end Wowii247Family

namespace Wowii247Family
open SimpleGraph

private def slot (m : ℕ) : Equiv.Perm (J m) := Equiv.swap 1 2
private def row (i : B m) : List (W m) :=
  List.ofFn (fun j : J m => some (i, slot m j))

private theorem slot_zero (m : ℕ) : slot m 0 = 0 := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    have q := congrArg Fin.val h
    change 0 = 1 at q
    omega
  · intro h
    have q := congrArg Fin.val h
    change 0 = 2 at q
    omega

private theorem slot_ports (j : J m) : port (slot m j) ↔ j = 0 ∨ j = 2 := by
  have h0 := slot_zero m
  have h2 : slot m 2 = 1 := Equiv.swap_apply_right 1 2
  change (slot m j = 0 ∨ slot m j = 1) ↔ j = 0 ∨ j = 2
  have e0 : slot m j = 0 ↔ j = 0 := by
    conv_lhs => rw [← h0]
    exact (slot m).injective.eq_iff
  have e2 : slot m j = 1 ↔ j = 2 := by
    conv_lhs => rw [← h2]
    exact (slot m).injective.eq_iff
  exact or_congr e0 e2

private theorem row_chain (i : B m) : (row i).IsChain (G m).Adj := by
  simp only [row, List.isChain_iff_getElem, List.length_ofFn, List.getElem_ofFn]
  intro j hj
  apply (adj_branch _ _ _ _).2
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    have q := congrArg Fin.val ((slot m).injective h)
    simp at q
  · simp only [slot_ports, Fin.ext_iff]
    intro h
    have h₀ : ((0 : J m) : ℕ) = 0 := rfl
    have h₂ : ((2 : J m) : ℕ) = 2 := rfl
    simp only [h₀, h₂] at h
    omega

private theorem row_nodup (i : B m) : (row i).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro a b e
  exact (slot m).injective (congrArg Prod.snd (Option.some.inj e))

private theorem row_finset (i : B m) : (row i).toFinset = block i := by
  classical
  ext v
  simp only [row, block, List.mem_toFinset, List.mem_ofFn, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j,h⟩
    exact ⟨slot m j,h⟩
  · rintro ⟨j,h⟩
    obtain ⟨j',rfl⟩ := (slot m).surjective j
    exact ⟨j',h⟩

private theorem row_head (i : B m) : (row i).head? = some (some (i, 0)) := by
  simp [row, List.head?_eq_getElem?, slot_zero]

private theorem row_ne_nil (i : B m) : row i ≠ [] := by
  intro h
  have hhead := row_head i
  rw [h] at hhead
  cases hhead

private def joined (m : ℕ) : List (W m) :=
  (row (0 : B m)).reverse ++ (none :: row (1 : B m))

private theorem joined_chain (m : ℕ) : (joined m).IsChain (G m).Adj := by
  apply List.IsChain.append
  · exact List.isChain_reverse.mpr ((row_chain (0 : B m)).imp (fun _ _ h => h.symm))
  · apply List.isChain_cons.2
    refine ⟨?_, row_chain (1 : B m)⟩
    intro y hy
    rw [row_head] at hy
    have he : some ((1 : B m), (0 : J m)) = y := Option.some.inj (Option.mem_def.mp hy)
    rw [← he]
    exact (adj_hub _ _).2 (port_zero m)
  · intro x hx y hy
    simp only [List.getLast?_reverse, row_head, List.head?_cons] at hx hy
    have hx' : some ((0 : B m), (0 : J m)) = x := Option.some.inj (Option.mem_def.mp hx)
    have hy' : none = y := Option.some.inj (Option.mem_def.mp hy)
    rw [← hx', ← hy']
    exact (adj_hub' _ _).2 (port_zero m)

private theorem hub_ne (m : ℕ) : (0 : B m) ≠ 1 := by
  intro h
  have q := congrArg Fin.val h
  change 0 = 1 at q
  omega

private theorem block_disj (i j : B m) (h : i ≠ j) : Disjoint (block i) (block j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  cases v with
  | none => exact block_none i hi
  | some p =>
    obtain ⟨b,k⟩ := p
    exact h (((block_some _ _ _).1 hi).symm.trans ((block_some _ _ _).1 hj))

private theorem joined_finset (m : ℕ) :
    (joined m).toFinset = insert none (block 0 ∪ block 1) := by
  simp [joined, List.toFinset_append, row_finset, Finset.union_insert]

private theorem joined_nodup (m : ℕ) : (joined m).Nodup := by
  refine List.nodup_append'.2 ⟨List.nodup_reverse.2 (row_nodup (0 : B m)), ?_, ?_⟩
  · refine List.nodup_cons.2 ⟨?_,row_nodup (1 : B m)⟩
    intro h
    exact block_none (1 : B m) (by rw [← row_finset]; exact List.mem_toFinset.mpr h)
  · intro v ha hb
    have hv : v ∈ block (0 : B m) := by
      rw [← row_finset]
      exact List.mem_toFinset.mpr (List.mem_reverse.mp ha)
    rcases List.mem_cons.mp hb with rfl | h
    · exact block_none _ hv
    · have hv' : v ∈ block (1 : B m) := by
        rw [← row_finset]
        exact List.mem_toFinset.mpr h
      exact (Finset.disjoint_left.mp (block_disj _ _ (hub_ne m))) hv hv'

private theorem hasPath_of_list (l : List (W m)) (hne : l ≠ [])
    (hc : l.IsChain (G m).Adj) (hd : l.Nodup) :
    ∃ (u v : W m) (p : (G m).Walk u v), p.IsPath ∧ l.toFinset = p.support.toFinset := by
  refine ⟨_,_,Walk.ofSupport l hne hc,Walk.IsPath.mk' ?_,?_⟩
  · rw [Walk.support_ofSupport]
    exact hd
  · rw [Walk.support_ofSupport]

private noncomputable def rest (m : ℕ) : Finset (B m) := (Finset.univ.erase 0).erase 1
private noncomputable def P (m : ℕ) : Finset (Finset (W m)) :=
  insert (insert none (block 0 ∪ block 1)) ((rest m).image block)
private theorem block_inj (m : ℕ) : Function.Injective (@block m) := by
  intro i j e
  exact (block_some j i 0).1 (e ▸ (block_some i i 0).2 rfl)
private theorem P_card (m : ℕ) : (P m).card = m+1 := by
  classical
  have hn : insert none (block (0 : B m) ∪ block 1) ∉ (rest m).image block := by
    intro h
    obtain ⟨i, -, he⟩ := Finset.mem_image.mp h
    exact block_none i (he.symm ▸ Finset.mem_insert_self _ _)
  have h1 : (1 : B m) ∈ (Finset.univ.erase 0) :=
    Finset.mem_erase.mpr ⟨(hub_ne m).symm,Finset.mem_univ _⟩
  unfold P
  rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ (block_inj m)]
  unfold rest
  rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp [B]

private theorem P_cover (m : ℕ) : Wowii247.IsPathCover (G m) (P m) := by
  classical
  have hmm (i : B m) (hi : i ∈ rest m) : i ≠ 0 ∧ i ≠ 1 := by
    simpa [rest, and_comm] using hi
  have hJ (i : B m) (hi : i ∈ rest m) :
      Disjoint (insert none (block (0 : B m) ∪ block 1)) (block i) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact block_none _ hw
    · rcases Finset.mem_union.mp hv with h | h
      · exact Finset.disjoint_left.mp (block_disj _ _ (hmm i hi).1.symm) h hw
      · exact Finset.disjoint_left.mp (block_disj _ _ (hmm i hi).2.symm) h hw
  refine ⟨?_,?_,?_⟩
  · intro S hS T hT hne
    rcases Finset.mem_insert.mp hS with rfl | hs
    · rcases Finset.mem_insert.mp hT with rfl | ht
      · exact (hne rfl).elim
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
        exact hJ i hi
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      rcases Finset.mem_insert.mp hT with rfl | ht
      · exact (hJ i hi).symm
      · obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp ht
        exact block_disj i j (fun e => hne (congrArg block e))
  · intro v _
    cases v with
    | none => exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
    | some p =>
      obtain ⟨i,j⟩ := p
      by_cases h0 : i = 0
      · subst i
        exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_union_left _ ((block_some _ _ _).2 rfl))⟩
      by_cases h1 : i = 1
      · subst i
        exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_union_right _ ((block_some _ _ _).2 rfl))⟩
      · exact Finset.mem_biUnion.mpr ⟨block i, Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i, by simp [rest,h0,h1], rfl⟩), (block_some _ _ _).2 rfl⟩
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · rw [← joined_finset]
      apply hasPath_of_list _ ?_ (joined_chain m) (joined_nodup m)
      simp [joined]
    · obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hS
      rw [← row_finset]
      exact hasPath_of_list _ (row_ne_nil i) (row_chain i) (row_nodup i)

theorem pathCoverNumber_eq (m : ℕ) : Wowii247.pathCoverNumber (G m) = m+1 :=
  le_antisymm (Nat.sInf_le ⟨P m, P_card m, P_cover m⟩) path_cover_lower

#print axioms pathCoverNumber_eq

end Wowii247Family

namespace Wowii247Fixed8
open SimpleGraph
open scoped BigOperators

abbrev I (m : ℕ) := Fin (m+3)
abbrev L (m : ℕ) := I m × Fin 4
abbrev V (m : ℕ) := I m ⊕ (L m × Fin 9)

def rot (m : ℕ) : Equiv.Perm (I m) := finRotate (m+3)
def port (j : Fin 9) : Prop := j = 0 ∨ j = 1
instance (j : Fin 9) : Decidable (port j) := inferInstanceAs (Decidable (j = 0 ∨ j = 1))

def endpoint (l : L m) (j : Fin 9) : I m :=
  if j = 1 ∧ l.2 = 3 then rot m l.1 else l.1

def A : V m → V m → Prop
  | .inl _, .inl _ => False
  | .inl i, .inr (l,j) | .inr (l,j), .inl i => port j ∧ endpoint l j = i
  | .inr (l,j), .inr (l',j') => l = l' ∧ j ≠ j' ∧ ¬ (port j ∧ port j')

def G (m : ℕ) : SimpleGraph (V m) where
  Adj := A
  symm := ⟨by
    intro a b h
    cases a with
    | inl a => cases b <;> exact h
    | inr a =>
      cases b with
      | inl b => exact h
      | inr b =>
        obtain ⟨l,j⟩ := a
        obtain ⟨l',j'⟩ := b
        exact ⟨h.1.symm,h.2.1.symm,fun h' => h.2.2 h'.symm⟩⟩
  loopless := ⟨by
    intro a h
    cases a with
    | inl a => exact h
    | inr a =>
      obtain ⟨l,j⟩ := a
      exact h.2.1 rfl⟩

instance (m : ℕ) : DecidableRel (G m).Adj := by
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl _ => exact isFalse id
    | inr p =>
      obtain ⟨l,j⟩ := p
      exact inferInstanceAs (Decidable (port j ∧ endpoint l j = a))
  | inr p =>
    obtain ⟨l,j⟩ := p
    cases b with
    | inl b => exact inferInstanceAs (Decidable (port j ∧ endpoint l j = b))
    | inr q =>
      obtain ⟨l',j'⟩ := q
      exact inferInstanceAs (Decidable (l = l' ∧ j ≠ j' ∧ ¬ (port j ∧ port j')))

@[simp] theorem adj_hubs (i i' : I m) : ¬ (G m).Adj (.inl i) (.inl i') := id
@[simp] theorem adj_hub (i : I m) (l : L m) (j : Fin 9) :
    (G m).Adj (.inl i) (.inr (l,j)) ↔ port j ∧ endpoint l j = i := Iff.rfl
@[simp] theorem adj_hub' (i : I m) (l : L m) (j : Fin 9) :
    (G m).Adj (.inr (l,j)) (.inl i) ↔ port j ∧ endpoint l j = i := Iff.rfl
@[simp] theorem adj_branch (l l' : L m) (j j' : Fin 9) :
    (G m).Adj (.inr (l,j)) (.inr (l',j')) ↔ l=l' ∧ j≠j' ∧ ¬ (port j ∧ port j') := Iff.rfl

theorem endpoint_zero (l : L m) : endpoint l 0 = l.1 := by
  simp [endpoint, (by decide : (0 : Fin 9) ≠ 1)]
theorem endpoint_loop (i : I m) : endpoint (i,0) 1 = i := by
  simp [endpoint, (by decide : (0 : Fin 4) ≠ 3)]
theorem endpoint_next (i : I m) : endpoint (i,3) 1 = rot m i := by
  simp [endpoint]

private theorem zero_port : port 0 := Or.inl rfl
private theorem one_port : port 1 := Or.inr rfl
private theorem two_nonport : ¬ port 2 := by decide
private theorem zero_ne_two : (0 : Fin 9) ≠ 2 := by decide
private theorem two_ne_one : (2 : Fin 9) ≠ 1 := by decide

theorem route_next (i : I m) : (G m).Reachable (.inl i) (.inl (rot m i)) := by
  have h0 : (G m).Adj (.inl i) (.inr ((i,3),0)) := (adj_hub _ _ _).2 ⟨zero_port,endpoint_zero _⟩
  have h1 : (G m).Adj (.inr ((i,3),0)) (.inr ((i,3),2)) :=
    (adj_branch _ _ _ _).2 ⟨rfl,zero_ne_two,fun hp => two_nonport hp.2⟩
  have h2 : (G m).Adj (.inr ((i,3),2)) (.inr ((i,3),1)) :=
    (adj_branch _ _ _ _).2 ⟨rfl,two_ne_one,fun hp => two_nonport hp.1⟩
  have h3 : (G m).Adj (.inr ((i,3),1)) (.inl (rot m i)) :=
    (adj_hub' _ _ _).2 ⟨one_port,endpoint_next _⟩
  exact h0.reachable.trans (h1.reachable.trans (h2.reachable.trans h3.reachable))

theorem connected (m : ℕ) : (G m).Connected := by
  constructor
  have hHub (i : I m) : (G m).Reachable (.inl 0) (.inl i) := by
    generalize he : i.val = n
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      by_cases hz : n = 0
      · have hi : i = 0 := Fin.ext (he.trans hz)
        subst i
        exact .rfl
      · let j : I m := ⟨n-1,by omega⟩
        have hji : rot m j = i := by
          apply Fin.ext
          rw [rot,finRotate_apply,Fin.val_add_one]
          have hj : j ≠ Fin.last (m+2) := by
            intro hh
            have hval := congrArg Fin.val hh
            change n-1 = m+2 at hval
            have hb := i.isLt
            omega
          rw [if_neg hj]
          change n-1+1 = i.val
          omega
        exact (ih (n-1) (by omega) j rfl).trans (hji ▸ route_next j)
  have hall (v : V m) : (G m).Reachable (.inl 0) v := by
    cases v with
    | inl i => exact hHub i
    | inr p =>
      obtain ⟨l,j⟩ := p
      by_cases hp : port j
      · exact (hHub (endpoint l j)).trans (((adj_hub _ _ _).2 ⟨hp,rfl⟩).reachable)
      · have hj : (0 : Fin 9) ≠ j := fun e => hp (e ▸ zero_port)
        exact (hHub l.1).trans
          (((adj_hub _ _ _).2 ⟨zero_port,endpoint_zero l⟩).reachable.trans
          (((adj_branch _ _ _ _).2 ⟨rfl,hj,fun h => hp h.2⟩).reachable))
  exact fun a b => (hall a).symm.trans (hall b)

private def block (l : L m) : Finset (V m) :=
  Finset.univ.image (fun j : Fin 9 => Sum.inr (l,j))

private def localPorts (l : L m) : Finset (V m) := {.inr (l,0), .inr (l,1)}

private theorem block_mem (l a : L m) (j : Fin 9) :
    Sum.inr (a,j) ∈ block l ↔ a=l := by
  constructor
  · intro h
    obtain ⟨k, -, he⟩ := Finset.mem_image.mp h
    exact (congrArg Prod.fst (Sum.inr.inj he)).symm
  · rintro rfl
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

private theorem block_not_hub (l : L m) (i : I m) : Sum.inl i ∉ block l := by simp [block]

private theorem block_card (l : L m) : (block l).card = 9 := by
  unfold block
  rw [Finset.card_image_of_injective]
  · simp
  · intro j k h
    exact congrArg Prod.snd (Sum.inr.inj h)

private theorem mem_localPorts (l a : L m) (j : Fin 9) :
    Sum.inr (a,j) ∈ localPorts l ↔ a=l ∧ port j := by
  simp [localPorts,port,and_or_left]

private theorem localPorts_card (l : L m) : (localPorts l).card = 2 := by
  simp [localPorts, (by decide : (0 : Fin 9) ≠ 1)]

private theorem localPorts_sub (l : L m) : localPorts l ⊆ block l := by
  intro v hv
  simp only [localPorts, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> exact (block_mem _ _ _).2 rfl

private def hubSlot (i : I m) (p : Fin 4 × Bool) : V m :=
  if p.2 then Sum.inr ((if p.1 = 3 then (rot m).symm i else i,p.1),1)
  else Sum.inr ((i,p.1),0)

private theorem hubSlot_inj (i : I m) : Function.Injective (hubSlot i) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ h
  cases p <;> cases q <;> simp [hubSlot] at h ⊢
  all_goals
    first | exact h.2 | exact h

private theorem hub_neighbors (i : I m) :
    (G m).neighborFinset (.inl i) = Finset.univ.image (hubSlot i) := by
  ext v
  cases v with
  | inl v =>
    simp only [SimpleGraph.mem_neighborFinset, adj_hubs, Finset.mem_image, Finset.mem_univ, true_and,
      false_iff, not_exists]
    rintro ⟨b,c⟩
    cases c <;> simp [hubSlot]
  | inr v =>
    obtain ⟨⟨a,b⟩,j⟩ := v
    simp only [SimpleGraph.mem_neighborFinset, adj_hub, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h | h, he⟩
      · subst j
        rw [endpoint_zero] at he
        change a = i at he
        subst a
        exact ⟨(b,false),by simp [hubSlot]⟩
      · subst j
        refine ⟨(b,true),?_⟩
        by_cases hb : b = 3
        · subst b
          rw [endpoint_next] at he
          have h' : (rot m).symm i = a := by rw [← he, Equiv.symm_apply_apply]
          simp [hubSlot,h']
        · have h' : a = i := by simpa [endpoint,hb] using he
          simp [hubSlot,hb,h']
    · rintro ⟨⟨b',c⟩,he⟩
      cases c
      · simp [hubSlot] at he
        rcases he with ⟨⟨rfl,rfl⟩,rfl⟩
        exact ⟨zero_port,endpoint_zero _⟩
      · by_cases hb : b' = 3
        · subst b'
          simp [hubSlot] at he
          rcases he with ⟨⟨rfl,rfl⟩,rfl⟩
          exact ⟨one_port,(endpoint_next _).trans ((rot m).apply_symm_apply _)⟩
        · simp [hubSlot,hb] at he
          rcases he with ⟨⟨rfl,rfl⟩,rfl⟩
          exact ⟨one_port,by simp [endpoint,hb]⟩

theorem regular (m : ℕ) (v : V m) : (G m).degree v = 8 := by
  change ((G m).neighborFinset v).card = _
  cases v with
  | inl i =>
    rw [hub_neighbors i, Finset.card_image_of_injective _ (hubSlot_inj i), Finset.card_univ]
    simp
  | inr p =>
    obtain ⟨l,j⟩ := p
    by_cases hp : port j
    · have he : (G m).neighborFinset (.inr (l,j)) =
          insert (.inl (endpoint l j)) (block l \ localPorts l) := by
        ext w
        cases w with
        | inl i => simp [hp,block_not_hub,eq_comm]
        | inr w =>
          obtain ⟨l',j'⟩ := w
          simp only [SimpleGraph.mem_neighborFinset, adj_branch, hp, true_and, Finset.mem_insert,
            Sum.inr_ne_inl, false_or, Finset.mem_sdiff, block_mem, mem_localPorts]
          constructor
          · rintro ⟨rfl,-,hj⟩
            exact ⟨rfl,fun h => hj h.2⟩
          · rintro ⟨rfl,hj⟩
            exact ⟨rfl,fun e => hj ⟨rfl,e ▸ hp⟩,fun h => hj ⟨rfl,h⟩⟩
      rw [he, Finset.card_insert_of_notMem (fun h => block_not_hub _ _ (Finset.mem_sdiff.mp h).1),
        Finset.card_sdiff_of_subset (localPorts_sub l), block_card, localPorts_card]
    · have he : (G m).neighborFinset (.inr (l,j)) = (block l).erase (.inr (l,j)) := by
        ext w
        cases w with
        | inl i => simp [hp,block_not_hub]
        | inr w =>
          obtain ⟨l',j'⟩ := w
          simp only [SimpleGraph.mem_neighborFinset, adj_branch, hp, false_and, not_false_eq_true,
            and_true, Finset.mem_erase, block_mem]
          constructor
          · rintro ⟨rfl,h⟩
            exact ⟨fun hh => h (congrArg Prod.snd (Sum.inr.inj hh)).symm,rfl⟩
          · rintro ⟨h,rfl⟩
            exact ⟨rfl,fun e => by cases e; exact h rfl⟩
      rw [he, Finset.card_erase_of_mem ((block_mem _ _ _).2 rfl), block_card]

end Wowii247Fixed8

namespace Wowii247Fixed8
open SimpleGraph
open scoped BigOperators

private def localHub : V m → Finset (I m)
  | .inl i => {i}
  | .inr _ => ∅

private def localBranch : V m → Finset (L m)
  | .inl _ => ∅
  | .inr (l,_) => {l}

private def hubs (S : Finset (V m)) : Finset (I m) := S.biUnion localHub
private def branches (S : Finset (V m)) : Finset (L m) := S.biUnion localBranch

private theorem mem_hubs (S : Finset (V m)) (i : I m) :
    i ∈ hubs S ↔ Sum.inl i ∈ S := by
  constructor
  · intro h
    obtain ⟨v,hv,hi⟩ := Finset.mem_biUnion.mp h
    cases v with
    | inl v =>
      have eq : i = v := Finset.mem_singleton.mp hi
      rwa [eq]
    | inr v => simp [localHub] at hi
  · intro h
    exact Finset.mem_biUnion.mpr ⟨.inl i,h,Finset.mem_singleton_self _⟩

private theorem mem_branches (S : Finset (V m)) (l : L m) (j : Fin 9) :
    Sum.inr (l,j) ∈ S → l ∈ branches S :=
  fun h => Finset.mem_biUnion.mpr ⟨.inr (l,j),h,Finset.mem_singleton_self _⟩

private def isBranch : V m → ℕ | .inl _ => 0 | .inr _ => 1

private theorem labels_walk_bound {u v : V m} (p : (G m).Walk u v) (hp : p.IsPath) :
    (branches p.support.toFinset).card ≤ (hubs p.support.toFinset).card + isBranch u := by
  induction p with
  | nil =>
    rename_i u
    cases u with
    | inl i => simp [branches,hubs,localHub,localBranch,isBranch]
    | inr p => obtain ⟨l,j⟩ := p; simp [branches,hubs,localHub,localBranch,isBranch]
  | @cons u z v huz p ih =>
    have hn := hp.support_nodup
    rw [Walk.support_cons,List.nodup_cons] at hn
    have hi := ih (Walk.IsPath.mk' hn.2)
    rw [Walk.support_cons,List.toFinset_cons]
    cases u with
    | inl i =>
      have hh : i ∉ hubs p.support.toFinset := by
        rw [mem_hubs,List.mem_toFinset]
        exact hn.1
      have h1 : isBranch z ≤ 1 := by cases z <;> simp [isBranch]
      change (branches (insert (.inl i) p.support.toFinset)).card ≤
        (hubs (insert (.inl i) p.support.toFinset)).card + 0
      simp only [branches, hubs, Finset.biUnion_insert, localHub, localBranch,
        Finset.empty_union, Finset.singleton_union, add_zero]
      change (branches p.support.toFinset).card ≤ (insert i (hubs p.support.toFinset)).card
      rw [Finset.card_insert_of_notMem hh]
      omega
    | inr u =>
      obtain ⟨l,j⟩ := u
      change (branches (insert (.inr (l,j)) p.support.toFinset)).card ≤
        (hubs (insert (.inr (l,j)) p.support.toFinset)).card + 1
      simp only [branches,hubs,Finset.biUnion_insert,localHub,localBranch,
        Finset.empty_union,Finset.singleton_union]
      change (insert l (branches p.support.toFinset)).card ≤ (hubs p.support.toFinset).card + 1
      cases z with
      | inl i =>
        have hh := Finset.card_insert_le l (branches p.support.toFinset)
        simp only [isBranch,add_zero] at hi
        omega
      | inr z =>
        obtain ⟨l', j'⟩ := z
        obtain ⟨rfl,-,-⟩ := (adj_branch _ _ _ _).1 huz
        have hm := mem_branches p.support.toFinset _ _ (List.mem_toFinset.mpr p.start_mem_support)
        rw [Finset.insert_eq_of_mem hm]
        exact hi

theorem cover_lower (m : ℕ) (P : Finset (Finset (V m))) (hP : Wowii247.IsPathCover (G m) P) :
    3*(m+3) ≤ P.card := by
  have hc (S : Finset (V m)) (hS : S ∈ P) : (branches S).card ≤ (hubs S).card+1 := by
    obtain ⟨u,v,p,hp,rfl⟩ := hP.2.2 S hS
    have h := labels_walk_bound p hp
    have h1 : isBranch u ≤ 1 := by cases u <;> simp [isBranch]
    omega
  have hcov : (Finset.univ : Finset (L m)) ⊆ P.biUnion branches := by
    intro l _
    obtain ⟨S,hS,hv⟩ := Finset.mem_biUnion.mp (hP.2.1 (Finset.mem_univ (Sum.inr (l,0) : V m)))
    exact Finset.mem_biUnion.mpr ⟨S,hS,mem_branches S l 0 hv⟩
  have hcard : (Finset.univ : Finset (L m)).card = 4*(m+3) := by
    simp [L,I,Nat.mul_comm]
  have hb : 4*(m+3) ≤ ∑ S ∈ P, (branches S).card := by
    rw [← hcard]
    exact (Finset.card_le_card hcov).trans (Finset.card_biUnion_le (s:=P) (t:=branches))
  have hd : (P : Set (Finset (V m))).PairwiseDisjoint hubs := by
    intro S hS T hT hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.disjoint_left.mp (hP.1 S hS T hT hne)) ((mem_hubs _ _).mp hi) ((mem_hubs _ _).mp hj)
  have hu : (∑ S ∈ P, (hubs S).card) ≤ m+3 := by
    rw [← Finset.card_biUnion hd]
    simpa [I] using Finset.card_le_univ (P.biUnion hubs)
  have hs : (∑ S ∈ P, (branches S).card) ≤ ∑ S ∈ P, ((hubs S).card+1) :=
    Finset.sum_le_sum hc
  rw [Finset.sum_add_distrib] at hs
  simp at hs
  omega

theorem path_cover_lower (m : ℕ) : 3*(m+3) ≤ Wowii247.pathCoverNumber (G m) := by
  apply le_csInf
  · refine ⟨Fintype.card (V m), Finset.univ.image (fun v : V m => ({v} : Finset (V m))), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_univ]
    · refine ⟨?_, ?_, ?_⟩
      · intro s hs t ht hne
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ht
        simpa using (fun h : u = v => hne (congrArg (fun x : V m => ({x} : Finset (V m))) h))
      · intro v _
        exact Finset.mem_biUnion.mpr ⟨{v},Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,by simp⟩
      · intro s hs
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hs
        exact ⟨u,u,Walk.nil,Walk.IsPath.mk' (by simp), by simp⟩
  · rintro k ⟨P,rfl,hP⟩
    exact cover_lower _ P hP

private def allHubs (m : ℕ) : Finset (V m) := Finset.univ.image Sum.inl
private def allZeroPorts (m : ℕ) : Finset (V m) := Finset.univ.image (fun l : L m => .inr (l,0))
private def pick (m : ℕ) : Finset (V m) := allHubs m ∪ allZeroPorts m

private theorem hub_mem_pick (i : I m) : Sum.inl i ∈ pick m := by
  unfold pick allHubs
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

private theorem port_mem_pick (l : L m) : Sum.inr (l,0) ∈ pick m := by
  unfold pick allZeroPorts
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩)

theorem pick_card (m : ℕ) : (pick m).card = 5*(m+3) := by
  have hd : Disjoint (allHubs m) (allZeroPorts m) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i, -,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨l,-,he⟩ := Finset.mem_image.mp hw
    cases he
  have hi : Function.Injective (fun l : L m => (Sum.inr (l,0) : V m)) :=
    fun _ _ h => congrArg Prod.fst (Sum.inr.inj h)
  unfold pick allHubs allZeroPorts at *
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ hi]
  simp [L,I]
  omega

theorem pick_dominates (m : ℕ) : Wowii247.TotallyDominates (G m) (pick m) := by
  intro v
  cases v with
  | inl i => exact ⟨Sum.inr ((i,0),0),port_mem_pick _,(adj_hub _ _ _).2 ⟨zero_port,endpoint_zero _⟩⟩
  | inr v =>
    obtain ⟨l,j⟩ := v
    by_cases hp : port j
    · exact ⟨Sum.inl (endpoint l j),hub_mem_pick _,(adj_hub' _ _ _).2 ⟨hp,rfl⟩⟩
    · have hj : j ≠ (0 : Fin 9) := fun e => hp (e.symm ▸ zero_port)
      exact ⟨Sum.inr (l,0),port_mem_pick _,(adj_branch _ _ _ _).2 ⟨rfl,hj,fun h => hp h.1⟩⟩

theorem domination_upper (m : ℕ) : Wowii247.totalDominationNumber (G m) ≤ 5*(m+3) :=
  Nat.sInf_le ⟨pick m,pick_dominates m,pick_card m⟩

theorem card_vertices (m : ℕ) : Fintype.card (V m) = 37*(m+3) := by
  simp [V,L,I]
  omega

theorem fixed_degree_unbounded_gap (k : ℕ) :
    ∃ m, 1 < Fintype.card (V m) ∧ (G m).Connected ∧
      (∀ v : V m, (G m).degree v = 8) ∧
      Wowii247.totalDominationNumber (G m) + k < 2 * Wowii247.pathCoverNumber (G m) := by
  refine ⟨k, ?_, connected _, regular _, ?_⟩
  · rw [card_vertices]; omega
  · have hd := domination_upper k
    have hp := path_cover_lower k
    omega

#print axioms connected
#print axioms regular
#print axioms cover_lower
#print axioms fixed_degree_unbounded_gap

end Wowii247Fixed8

namespace Wowii247Fixed8
open SimpleGraph
open scoped BigOperators

private theorem has_branch_witness (D : Finset (V m)) (hD : Wowii247.TotallyDominates (G m) D)
    (l : L m) : ∃ j : Fin 9, Sum.inr (l,j) ∈ D := by
  obtain ⟨v,hv,ha⟩ := hD (.inr (l,2))
  cases v with
  | inl i => exact (two_nonport ((adj_hub' _ _ _).1 ha).1).elim
  | inr v =>
    obtain ⟨l',j⟩ := v
    have he := ((adj_branch _ _ _ _).1 ha).1
    subst l'
    exact ⟨j,hv⟩

private def home : V m → I m
  | .inl i => i
  | .inr (l,_) => l.1

theorem domination_card_lower (m : ℕ) (D : Finset (V m)) (hD : Wowii247.TotallyDominates (G m) D) :
    5*(m+3) ≤ D.card := by
  classical
  choose f hf using has_branch_witness D hD
  let F : L m → V m := fun l => Sum.inr (l,f l)
  let U := Finset.univ.image F
  have hU : U ⊆ D := by
    intro v hv
    obtain ⟨l,-,rfl⟩ := Finset.mem_image.mp hv
    exact hf l
  have hUcard : U.card = 4*(m+3) := by
    have hi : Function.Injective F := fun _ _ h => congrArg Prod.fst (Sum.inr.inj h)
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ]
    simp [L,I,Nat.mul_comm]
  have hmore (i : I m) : ∃ v ∈ D, v ∉ U ∧ home v = i := by
    by_cases hi : Sum.inl i ∈ D
    · refine ⟨.inl i,hi,?_,rfl⟩
      intro h
      obtain ⟨l,-,he⟩ := Finset.mem_image.mp h
      cases he
    · obtain ⟨v,hv,ha⟩ := hD (F (i,0))
      cases v with
      | inl a =>
        have ha' := ((adj_hub' _ _ _).1 ha).2
        have he : a = i := by
          simpa [endpoint,(by decide : (0 : Fin 4) ≠ 3)] using ha'.symm
        exact (hi (he ▸ hv)).elim
      | inr v =>
        obtain ⟨l,j⟩ := v
        obtain ⟨hl,hj,-⟩ := (adj_branch _ _ _ _).1 ha
        subst l
        refine ⟨.inr ((i,0),j),hv,?_,rfl⟩
        intro h
        obtain ⟨l,-,he⟩ := Finset.mem_image.mp h
        obtain ⟨hleft,hright⟩ := Prod.mk.inj (Sum.inr.inj he)
        subst l
        exact hj hright
  choose g hg hgn hgH using hmore
  let T := Finset.univ.image g
  have hT : T ⊆ D := by
    intro v hv
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hv
    exact hg i
  have hTcard : T.card = m+3 := by
    have hi : Function.Injective g := by
      intro i j h
      simpa only [hgH] using congrArg home h
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ]
    simp [I]
  have hDisj : Disjoint U T := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hv'
    exact hgn i hv
  have h := Finset.card_le_card (Finset.union_subset hU hT)
  rw [Finset.card_union_of_disjoint hDisj,hUcard,hTcard] at h
  omega

theorem totalDominationNumber_eq (m : ℕ) : Wowii247.totalDominationNumber (G m) = 5*(m+3) := by
  refine le_antisymm (domination_upper m) ?_
  apply le_csInf
  · exact ⟨5*(m+3),pick m,pick_dominates m,pick_card m⟩
  · rintro k ⟨D,hD,rfl⟩
    exact domination_card_lower m D hD

private def row (l : L m) : List (V m) :=
  [Sum.inr (l,0),.inr (l,2),.inr (l,1),.inr (l,3),.inr (l,4),.inr (l,5),
   .inr (l,6),.inr (l,7),.inr (l,8)]

private theorem row_chain (l : L m) : (row l).IsChain (G m).Adj := by
  simp [row,List.isChain_cons_cons,port]

private theorem row_nodup (l : L m) : (row l).Nodup := by
  simp [row]

private theorem row_finset (l : L m) : (row l).toFinset = block l := by
  ext v
  cases v with
  | inl i => simp [row,block_not_hub]
  | inr p =>
    obtain ⟨l',j⟩ := p
    rw [block_mem,List.mem_toFinset]
    fin_cases j <;> simp [row]

private def joined (i : I m) : List (V m) :=
  (row (i,0)).reverse ++ (.inl i :: row (i,1))

private theorem joined_chain (i : I m) : (joined i).IsChain (G m).Adj := by
  apply List.IsChain.append
  · exact List.isChain_reverse.mpr ((row_chain (i,0)).imp (fun _ _ h => h.symm))
  · apply List.isChain_cons.2
    refine ⟨?_,row_chain (i,1)⟩
    intro v hv
    have he : Sum.inr ((i,1),0) = v := Option.some.inj (Option.mem_def.mp hv)
    rw [← he]
    exact (adj_hub _ _ _).2 ⟨zero_port,endpoint_zero _⟩
  · intro u hu v hv
    have hu' : Sum.inr ((i,0),0) = u := Option.some.inj (Option.mem_def.mp hu)
    have hv' : Sum.inl i = v := Option.some.inj (Option.mem_def.mp hv)
    rw [← hu',← hv']
    exact (adj_hub' _ _ _).2 ⟨zero_port,endpoint_zero _⟩

private theorem joined_finset (i : I m) :
    (joined i).toFinset = insert (.inl i) (block (i,0) ∪ block (i,1)) := by
  simp [joined,List.toFinset_append,row_finset,Finset.union_insert]

private theorem joined_nodup (i : I m) : (joined i).Nodup := by
  refine List.nodup_append'.2 ⟨List.nodup_reverse.2 (row_nodup (i,0)),?_,?_⟩
  · refine List.nodup_cons.2 ⟨?_,row_nodup (i,1)⟩
    intro h
    exact block_not_hub _ _ (by rw [← row_finset]; exact List.mem_toFinset.mpr h)
  · intro v h0 h1
    have hv0 : v ∈ block (i,0) := by
      rw [← row_finset]
      exact List.mem_toFinset.mpr (List.mem_reverse.mp h0)
    rcases List.mem_cons.mp h1 with rfl | h1
    · exact block_not_hub _ _ hv0
    · have hv1 : v ∈ block (i,1) := by
        rw [← row_finset]
        exact List.mem_toFinset.mpr h1
      cases v with
      | inl v => exact block_not_hub _ _ hv0
      | inr v =>
        obtain ⟨l,j⟩ := v
        have he := ((block_mem _ _ _).1 hv0).symm.trans ((block_mem _ _ _).1 hv1)
        exact (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.snd he)

private def owner : V m → I m × Fin 3
  | .inl i => (i,0)
  | .inr (l,_) => (l.1,if l.2 = 2 then 1 else if l.2 = 3 then 2 else 0)
private def piece (p : I m × Fin 3) : Finset (V m) :=
  Finset.univ.filter (fun v => owner v = p)

private theorem piece0 (i : I m) :
    piece (i,0) = insert (.inl i) (block (i,0) ∪ block (i,1)) := by
  ext v
  simp only [piece,Finset.mem_filter,Finset.mem_univ,true_and]
  cases v with
  | inl j => simp [owner,block_not_hub]
  | inr p =>
    obtain ⟨⟨l,b⟩,j⟩ := p
    fin_cases b <;> simp [owner,block_mem]

private theorem piece1 (i : I m) : piece (i,1) = block (i,2) := by
  ext v
  simp only [piece,Finset.mem_filter,Finset.mem_univ,true_and]
  cases v with
  | inl j => simp [owner,block_not_hub]
  | inr p =>
    obtain ⟨⟨l,b⟩,j⟩ := p
    fin_cases b <;> simp [owner,block_mem]

private theorem piece2 (i : I m) : piece (i,2) = block (i,3) := by
  ext v
  simp only [piece,Finset.mem_filter,Finset.mem_univ,true_and]
  cases v with
  | inl j => simp [owner,block_not_hub]
  | inr p =>
    obtain ⟨⟨l,b⟩,j⟩ := p
    fin_cases b <;> simp [owner,block_mem]

private theorem hasPath_of_list (l : List (V m)) (hne : l ≠ [])
    (hc : l.IsChain (G m).Adj) (hd : l.Nodup) :
    ∃ (u v : V m) (p : (G m).Walk u v), p.IsPath ∧ l.toFinset = p.support.toFinset := by
  refine ⟨_,_,Walk.ofSupport l hne hc,Walk.IsPath.mk' ?_,?_⟩
  · rw [Walk.support_ofSupport]
    exact hd
  · rw [Walk.support_ofSupport]

private def pieces (m : ℕ) : Finset (Finset (V m)) :=
  Finset.univ.image piece

theorem pieces_cover (m : ℕ) : Wowii247.IsPathCover (G m) (pieces m) := by
  refine ⟨?_,?_,?_⟩
  · intro A hA B hB hne
    obtain ⟨a,-,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b,-,rfl⟩ := Finset.mem_image.mp hB
    apply Finset.disjoint_left.mpr
    intro v h1 h2
    simp only [piece,Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2
    exact hne (congrArg piece (h1.symm.trans h2))
  · intro v _
    exact Finset.mem_biUnion.mpr ⟨piece (owner v),Finset.mem_image.mpr ⟨owner v,Finset.mem_univ _,rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  · intro S hS
    obtain ⟨⟨i,b⟩,-,rfl⟩ := Finset.mem_image.mp hS
    fin_cases b
    · change ∃ (u v : V m) (p : (G m).Walk u v), p.IsPath ∧ piece (i,0) = p.support.toFinset
      rw [piece0,← joined_finset]
      exact hasPath_of_list _ (by simp [joined]) (joined_chain i) (joined_nodup i)
    · change ∃ (u v : V m) (p : (G m).Walk u v), p.IsPath ∧ piece (i,1) = p.support.toFinset
      rw [piece1,← row_finset]
      exact hasPath_of_list _ (by simp [row]) (row_chain (i,2)) (row_nodup (i,2))
    · change ∃ (u v : V m) (p : (G m).Walk u v), p.IsPath ∧ piece (i,2) = p.support.toFinset
      rw [piece2,← row_finset]
      exact hasPath_of_list _ (by simp [row]) (row_chain (i,3)) (row_nodup (i,3))

theorem pathCoverNumber_eq (m : ℕ) : Wowii247.pathCoverNumber (G m) = 3*(m+3) := by
  apply le_antisymm _ (path_cover_lower m)
  have hu : Wowii247.pathCoverNumber (G m) ≤ (pieces m).card :=
    Nat.sInf_le ⟨pieces m,rfl,pieces_cover m⟩
  refine hu.trans ?_
  have h := Finset.card_image_le (s := (Finset.univ : Finset (I m × Fin 3))) (f := piece)
  simpa [pieces,I,Nat.mul_comm] using h

theorem exact_gap (m : ℕ) :
    2*Wowii247.pathCoverNumber (G m) - Wowii247.totalDominationNumber (G m) = m+3 := by
  rw [pathCoverNumber_eq,totalDominationNumber_eq]
  omega

#print axioms totalDominationNumber_eq
#print axioms pathCoverNumber_eq
#print axioms exact_gap

end Wowii247Fixed8
