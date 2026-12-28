/- SPDX-License-Identifier: MIT -/
import MixedEightPartialSums
import PermutationExposure

namespace MixedBlockExposure
open Finset MixedEightWindows MixedEightAntiConcentration FiniteSparsity PermutationExposure
variable {α B : Type*} [Fintype α] [DecidableEq α] [Fintype B] [DecidableEq B]

def choices (pos : B×Fin 4→α) (χ : α→Bool) (σ : Equiv.Perm α) (b : B) : Fin 4→Bool :=
  fun r=>χ (σ (pos (b,r)))
def bases (k : ℕ) (pos : B×Fin 4→α) (lab : α→Fin k) (σ : Equiv.Perm α) (b : B) : Fin 4→ZMod (4*k+1) :=
  fun r=>((2*(lab (σ (pos (b,r)))).val+1:ℕ):ZMod (4*k+1))

def explicitWindow (k : ℕ) (pos : B×Fin 4→α) (lab : α→Fin k) (χ : α→Bool)
    (σ : Equiv.Perm α) (b : B) (p : Fin 8×Fin 8) : ZMod (4*k+1) :=
  intervalSum (choices pos χ σ b) (bases k pos lab σ b) p.1 p.2

def events (k : ℕ) (pos : B×Fin 4→α) (lab : α→Fin k) (χ : α→Bool)
    (t : ZMod (4*k+1)) (b : B) : Finset (Equiv.Perm α) :=
  univ.filter (fun σ=>∃ p : Fin 8×Fin 8,p.2≠0 ∧ explicitWindow k pos lab χ σ b p=t)

def oldSlots (pos : B×Fin 4→α) (J : Finset B) : Finset α :=
  J.biUnion (fun b=>(univ : Finset (Fin 4)).image (fun r=>pos (b,r)))
def otherSlots (pos : B×Fin 4→α) (b : B) (r : Fin 4) : Finset α :=
  ((univ : Finset (Fin 4)).erase r).image (fun s=>pos (b,s))
def freeSlots (pos : B×Fin 4→α) (J : Finset B) (b : B) (r : Fin 4) : Finset α :=
  univ\(oldSlots pos J ∪ otherSlots pos b r)

omit [Fintype α] [Fintype B] [DecidableEq B] in
theorem oldSlots_card (pos : B×Fin 4→α) (J : Finset B) :
    (oldSlots pos J).card≤4*J.card := by
  calc
    _ ≤ J.card*4 := card_biUnion_le_card_mul _ _ _ (fun _ _=>card_image_le.trans (by simp))
    _ = _ := Nat.mul_comm _ _

omit [Fintype α] [Fintype B] [DecidableEq B] in
theorem otherSlots_card (pos : B×Fin 4→α) (b : B) (r : Fin 4) :
    (otherSlots pos b r).card≤3 := by
  exact card_image_le.trans (by simp [card_erase_of_mem])

omit [Fintype B] [DecidableEq B] in
theorem freeSlots_card (pos : B×Fin 4→α) (J : Finset B) (b : B) (r : Fin 4) :
    Fintype.card α-4*J.card-3≤(freeSlots pos J b r).card := by
  have hu := card_union_le (oldSlots pos J) (otherSlots pos b r)
  have hO:=oldSlots_card pos J
  have hV:=otherSlots_card pos b r
  simp only [freeSlots,card_sdiff_of_subset (subset_univ _),card_univ]
  omega

/-- The two-root theorem and swap encoding yield an exact finite conditional
count for a single window, preserving all earlier block positions and the other
three positions of the current block. -/
theorem one_window_step (k : ℕ) (pos : B×Fin 4→α) (hp : Function.Injective pos)
    (lab : α→Fin k) (hLab : Function.Injective lab) (χ : α→Bool)
    (t : ZMod (4*k+1)) (J : Finset B) (b : B) (hb : b∉J)
    (p : Fin 8×Fin 8) (hl : p.2≠0) :
    ((allHit (events k pos lab χ) t J).filter (fun σ=>explicitWindow k pos lab χ σ b p=t)).card*
      (Fintype.card α-4*J.card-3)≤(allHit (events k pos lab χ) t J).card*2 := by
  classical
  obtain ⟨r,hr⟩:=window_roots k p.1 p.2 hl
  let P := allHit (events k pos lab χ) t J
  let G := P.filter (fun σ=>explicitWindow k pos lab χ σ b p=t)
  let W := freeSlots pos J b r
  let A (ρ : Equiv.Perm α) := (univ : Finset α).filter (fun a=>
    candidateSum k r (choices pos χ ρ b) (bases k pos lab ρ b) (fun i=>if h : i∈Set.range lab then
      χ (Classical.choose h) else false) p.1 p.2 (lab a)=t)
  have hχ (a : α) : (if h : lab a∈Set.range lab then χ (Classical.choose h) else false)=χ a := by
    have ha : lab a∈Set.range lab := ⟨a,rfl⟩
    rw [dif_pos ha]
    congr
    exact hLab (Classical.choose_spec ha)
  have hA : ∀ ρ∈P,(A ρ).card≤2 := by
    intro ρ _
    let F := (univ : Finset (Fin k)).filter (fun i=>
      candidateSum k r (choices pos χ ρ b) (bases k pos lab ρ b)
        (fun i=>if h : i∈Set.range lab then χ (Classical.choose h) else false) p.1 p.2 i=t)
    have hF : F.card≤2 := hr _ _ _ _
    have hsub : (A ρ).image lab⊆F := by
      intro z hz
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    rw [←card_image_of_injective _ hLab]
    exact (card_le_card hsub).trans hF
  have hpres : ∀ σ∈G,∀ j∈W,swapInput (pos (b,r)) j σ∈P ∧ σ (pos (b,r))∈A (swapInput (pos (b,r)) j σ) := by
    intro σ hσ j hj
    have hPrior := (mem_filter.mp hσ).1
    have hTarget := (mem_filter.mp hσ).2
    have hj' := (mem_sdiff.mp hj).2
    let ρ := swapInput (pos (b,r)) j σ
    have hsave (b' : B) (hb' : b'∈J) (s : Fin 4) : ρ (pos (b',s))=σ (pos (b',s)) := by
      have h1 : pos (b',s)≠pos (b,r) := by
        intro he
        have hh : b'=b := congrArg Prod.fst (hp he)
        exact hb (hh ▸ hb')
      have h2 : pos (b',s)≠j := by
        intro he
        exact hj' (mem_union_left _ (mem_biUnion.mpr ⟨b',hb',mem_image.mpr ⟨s,mem_univ _,he⟩⟩))
      exact swapInput_other σ h1 h2
    have hsave' (s : Fin 4) (hs : s≠r) : ρ (pos (b,s))=σ (pos (b,s)) := by
      have h1 : pos (b,s)≠pos (b,r) := fun he=>hs (congrArg Prod.snd (hp he))
      have h2 : pos (b,s)≠j := by
        intro he
        exact hj' (mem_union_right _ (mem_image.mpr ⟨s,mem_erase.mpr ⟨hs,mem_univ _⟩,he⟩))
      exact swapInput_other σ h1 h2
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro b' hb'
      have hOld := (mem_filter.mp hPrior).2 b' hb'
      obtain ⟨q,hq,hEq⟩ := (mem_filter.mp hOld).2
      have hc : choices pos χ ρ b'=choices pos χ σ b' := by funext s; simp [choices,hsave b' hb' s]
      have hx : bases k pos lab ρ b'=bases k pos lab σ b' := by funext s; simp [bases,hsave b' hb' s]
      refine mem_filter.mpr ⟨mem_univ _,⟨q,hq,?_⟩⟩
      change explicitWindow k pos lab χ ρ b' q=t
      unfold explicitWindow at *
      rwa [hc,hx]
    · apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [candidateSum,hχ]
      have hc : Function.update (choices pos χ ρ b) r (χ (σ (pos (b,r))))=choices pos χ σ b := by
        funext s
        by_cases he : s=r
        · subst s; simp [choices]
        · simp [Function.update_of_ne he,choices,hsave' s he]
      have hx : Function.update (bases k pos lab ρ b) r ((2*(lab (σ (pos (b,r)))).val+1:ℕ):ZMod (4*k+1))=bases k pos lab σ b := by
        funext s
        by_cases he : s=r
        · subst s; simp [bases]
        · simp [Function.update_of_ne he,bases,hsave' s he]
      rw [hc,hx]
      exact hTarget
  have hCount := swap_count G P W (pos (b,r)) A 2 hA hpres
  exact (Nat.mul_le_mul_left _ (freeSlots_card pos J b r)).trans hCount

/-- Union over the at most 64 windows. Constant 256 includes factor two
for the remaining pool's size and two roots per signed target. -/
theorem block_conditional (k : ℕ) (pos : B×Fin 4→α) (hp : Function.Injective pos)
    (lab : α→Fin k) (hLab : Function.Injective lab) (χ : α→Bool) (r : ℕ)
    (hr : 8*r≤Fintype.card α) :
    Conditional (events k pos lab χ) 256 (Fintype.card α) r := by
  classical
  intro t J b hJ hb
  let P := allHit (events k pos lab χ) t J
  let W := (univ : Finset (Fin 8×Fin 8)).filter (fun p=>p.2≠0)
  let G (p : Fin 8×Fin 8) := P.filter (fun σ=>explicitWindow k pos lab χ σ b p=t)
  have hUnion : allHit (events k pos lab χ) t (insert b J)=W.biUnion G := by
    ext σ
    constructor
    · intro hσ
      have hh:=(mem_filter.mp hσ).2
      have hPrev : σ∈P := mem_filter.mpr ⟨mem_univ _,fun i hi=>hh i (mem_insert_of_mem hi)⟩
      obtain ⟨p,hp',he⟩ := (mem_filter.mp (hh b (mem_insert_self _ _))).2
      exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp'⟩,mem_filter.mpr ⟨hPrev,he⟩⟩
    · intro hσ
      obtain ⟨p,hp',hG⟩:=mem_biUnion.mp hσ
      obtain ⟨hPrev,hEq⟩:=mem_filter.mp hG
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact mem_filter.mpr ⟨mem_univ _,⟨p,(mem_filter.mp hp').2,hEq⟩⟩
      · exact (mem_filter.mp hPrev).2 i hi
  have hN : Fintype.card α≤2*(Fintype.card α-4*J.card-3) := by omega
  have hStep (p : Fin 8×Fin 8) (hp' : p∈W) :
      (G p).card*Fintype.card α≤P.card*4 := by
    have hh := one_window_step k pos hp lab hLab χ t J b hb p (mem_filter.mp hp').2
    calc
      _ ≤ (G p).card*(2*(Fintype.card α-4*J.card-3)) := Nat.mul_le_mul_left _ hN
      _ = ((G p).card*(Fintype.card α-4*J.card-3))*2 := by ac_rfl
      _ ≤ (P.card*2)*2 := Nat.mul_le_mul_right _ hh
      _ = _ := by ring
  have hW : W.card≤64 := card_filter_le _ _ |>.trans (by simp)
  rw [hUnion]
  calc
    _ ≤ (∑ p∈W,(G p).card)*Fintype.card α := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ p∈W,(G p).card*Fintype.card α := by rw [sum_mul]
    _ ≤ ∑ _p∈W,P.card*4 := sum_le_sum hStep
    _ = W.card*(P.card*4) := by simp
    _ ≤ 64*(P.card*4) := Nat.mul_le_mul_right _ hW
    _ = _ := by ring

/-- A finite factorial budget provides a permutation whose each signed
residue occurs in fewer than r mixed C8 blocks, including the zero target.
This is the finite sparsity mechanism; no asymptotic matching theorem. -/
theorem sparse_blocks (k : ℕ) (pos : B×Fin 4→α) (hp : Function.Injective pos)
    (lab : α→Fin k) (hLab : Function.Injective lab) (χ : α→Bool) (r : ℕ)
    (hN : 0<Fintype.card α) (hr : 8*r≤Fintype.card α)
    (hbudget : (4*k+1)*256^r<r.factorial) :
    ∃ σ : Equiv.Perm α,∀ t : ZMod (4*k+1),
      (hitSet (events k pos lab χ) t σ).card<r := by
  have hB : Fintype.card B≤Fintype.card α := by
    exact Fintype.card_le_of_injective (fun b=>pos (b,0)) (fun a b he=>congrArg Prod.fst (hp he))
  have hΩ : 0<Fintype.card (Equiv.Perm α) := Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
  have hbudget' : Fintype.card (ZMod (4*k+1))*256^r<r.factorial := by simpa using hbudget
  exact exists_sparse _ _ _ _ (block_conditional k pos hp lab hLab χ r hr) hN hB hΩ hbudget'

#print axioms freeSlots_card
#print axioms one_window_step
#print axioms block_conditional
#print axioms sparse_blocks
end MixedBlockExposure
