/- SPDX-License-Identifier: MIT -/
import CompositeHamiltonRotate
import CompositeHamiltonAssembly
set_option warningAsError true
namespace EPGGeneral
open Set EPGHole EPGOrbit EPGGraph OddEPG

/-- Aggregate actual unordered edges of all cyclic Hamilton enumerations
on a layer. -/
def cyclicHamiltonAll (k : ℕ)
    (c : Bool → Fin k → ZMod (4*k+1) → ZMod (4*k+1)) (b : Bool) :
    List (Sym2 (ZMod (4*k+1))) :=
  (List.finRange k).flatMap (fun i => unorderedList (cyclicOrderEdges (c b i)))

/-- Select a rotated/reversed enumeration beginning just after the selected
edge and ending immediately before closing it. -/
noncomputable def rotatedHamilton (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1))
    (c : Bool → Fin k → ZMod (4*k+1) → ZMod (4*k+1))
    (hc : ∀ b i, Function.Bijective (c b i))
    (hk : ∀ b i, s((orientPair (d b i) (pairForSide f b i)).1,
      (orientPair (d b i) (pairForSide f b i)).2) ∈ cyclicOrderCover (c b i))
    (b : Bool) (i : Fin k) : ZMod (4*k+1) → ZMod (4*k+1) :=
  Classical.choose (cyclicOrder_cut (c b i) (hc b i) (hk b i))

theorem rotatedHamilton_spec (k : ℕ) (d : Bool → Fin k → ZMod (4*k+1))
    (f : Fin (2*k) → ZMod (4*k+1))
    (c : Bool → Fin k → ZMod (4*k+1) → ZMod (4*k+1))
    (hc : ∀ b i, Function.Bijective (c b i))
    (hk : ∀ b i, s((orientPair (d b i) (pairForSide f b i)).1,
      (orientPair (d b i) (pairForSide f b i)).2) ∈ cyclicOrderCover (c b i))
    (b : Bool) (i : Fin k) :
    Function.Bijective (rotatedHamilton k d f c hc hk b i) ∧
    rotatedHamilton k d f c hc hk b i 0 = (orientPair (d b i) (pairForSide f b i)).2 ∧
    rotatedHamilton k d f c hc hk b i (-1) = (orientPair (d b i) (pairForSide f b i)).1 ∧
    cyclicOrderCover (rotatedHamilton k d f c hc hk b i) = cyclicOrderCover (c b i) :=
  Classical.choose_spec (cyclicOrder_cut (c b i) (hc b i) (hk b i))

/-- Arbitrarily oriented spanning Hamilton cycles with each selected key
edge present yield the actual Class-1 EPG under exact layer coverage.
No assumption of primality or of a specific cycle algorithm is needed. -/
theorem composite_cyclicHamilton_factors (k : ℕ) (hk0 : 1 ≤ k)
    (R : Finset (ZMod (4*k+1))) (hR : R ⊆ positiveLengths (4*k+1))
    (d : Bool → Fin k → ZMod (4*k+1)) (f : Fin (2*k) → ZMod (4*k+1))
    (hf : Function.Injective f)
    (c : Bool → Fin k → ZMod (4*k+1) → ZMod (4*k+1))
    (hc : ∀ b i, Function.Bijective (c b i))
    (hk : ∀ b i, s((orientPair (d b i) (pairForSide f b i)).1,
      (orientPair (d b i) (pairForSide f b i)).2) ∈ cyclicOrderCover (c b i))
    (hnd : ∀ b, (cyclicHamiltonAll k c b).Nodup)
    (hcov : ∀ b, (cyclicHamiltonAll k c b).toFinset=edgeCover (sideLengths R b)) :
    HasFactors (extendedPetersen R) (2*k+1) := by
  classical
  let c' := rotatedHamilton k d f c hc hk
  let tail := fun b i => (cyclicOrderPath (c' b i)).tail
  have hrs (b : Bool) (i : Fin k) :
      Function.Bijective (c' b i) ∧
      c' b i 0 = (orientPair (d b i) (pairForSide f b i)).2 ∧
      c' b i (-1) = (orientPair (d b i) (pairForSide f b i)).1 ∧
      cyclicOrderCover (c' b i) = cyclicOrderCover (c b i) :=
    rotatedHamilton_spec k d f c hc hk b i
  have hpath_eq (b i) :
      cutHamiltonPath k d f tail b i = cyclicOrderPath (c' b i) := by
    have h := cyclicOrderPath_head (c' b i)
    rw [(hrs b i).2.1] at h
    exact h.symm
  have hp : CutHamiltonPaths k d f tail := by
    intro b i
    refine ⟨?_,?_,?_,?_⟩
    · rw [hpath_eq]
      exact cyclicOrderPath_nodup (c' b i) (hrs b i).1.injective
    · dsimp [tail,cyclicOrderPath]
      simp
      omega
    · rw [hpath_eq]
      exact cyclicOrderPath_count (c' b i) (hrs b i).1
    · change (cutHamiltonPath k d f tail b i).getLast _ = _
      have hn : cyclicOrderPath (c' b i) ≠ [] := by
        intro he
        have hlen := congrArg List.length he
        simp [cyclicOrderPath] at hlen
      exact (List.getLast_congr (List.cons_ne_nil _ _) hn (hpath_eq b i)).trans
        ((cyclicOrderPath_last (c' b i) hn).trans (hrs b i).2.2.1)
  have hblock_perm (b i) :
      (unorderedList (cutHamiltonCycle k d f tail b i)).Perm
        (unorderedList (cyclicOrderEdges (c b i))) := by
    have hcy := cyclicOrderEdges_eq (c' b i)
    rw [(hrs b i).2.1,(hrs b i).2.2.1] at hcy
    have hkey' : (orientPair (d b i) (pairForSide f b i)) =
      ((orientPair (d b i) (pairForSide f b i)).1,
        (orientPair (d b i) (pairForSide f b i)).2) := by cases (orientPair (d b i) (pairForSide f b i)); rfl
    have hcycle : (cutHamiltonCycle k d f tail b i).Perm (cyclicOrderEdges (c' b i)) := by
      unfold cutHamiltonCycle
      rw [hpath_eq,← hcy,← hkey']
      exact List.perm_append_comm
    have hu := hcycle.map (fun e => s(e.1,e.2))
    apply hu.trans
    have hn₁ := cyclicOrderEdges_nodup (c' b i) (hrs b i).1.injective (by omega : 2 ≤ 4*k)
    have hn₂ := cyclicOrderEdges_nodup (c b i) (hc b i).injective (by omega : 2 ≤ 4*k)
    apply List.perm_iff_count.mpr
    intro e
    change List.count e (unorderedList (cyclicOrderEdges (c' b i))) =
      List.count e (unorderedList (cyclicOrderEdges (c b i)))
    rw [hn₁.count,hn₂.count]
    have hm : e ∈ unorderedList (cyclicOrderEdges (c' b i)) ↔
        e ∈ unorderedList (cyclicOrderEdges (c b i)) := by
      rw [← List.mem_toFinset,← List.mem_toFinset,
        cyclicOrderEdges_cover,cyclicOrderEdges_cover,(hrs b i).2.2.2]
    simp only [hm]
  have hagg (b) : (unorderedList (cutHamiltonAll k d f tail b)).Perm (cyclicHamiltonAll k c b) := by
    unfold cutHamiltonAll cyclicHamiltonAll unorderedList
    rw [List.map_flatMap]
    exact (List.Perm.refl (List.finRange k)).flatMap (fun i _ => hblock_perm b i)
  exact composite_cutHamilton_factors k R hR d f hf tail hp
    (fun b => (hagg b).nodup_iff.mpr (hnd b)) (fun b => by
      calc
        _ = (cyclicHamiltonAll k c b).toFinset := by
          ext e
          simp only [List.mem_toFinset]
          exact (hagg b).mem_iff
        _ = _ := hcov b)

theorem composite_cyclicHamilton_chromaticIndex (k : ℕ) (hk0 : 1 ≤ k)
    (R : Finset (ZMod (4*k+1))) (hR : R ⊆ positiveLengths (4*k+1))
    (d : Bool → Fin k → ZMod (4*k+1)) (f : Fin (2*k) → ZMod (4*k+1))
    (hf : Function.Injective f)
    (c : Bool → Fin k → ZMod (4*k+1) → ZMod (4*k+1))
    (hc : ∀ b i, Function.Bijective (c b i))
    (hk : ∀ b i, s((orientPair (d b i) (pairForSide f b i)).1,
      (orientPair (d b i) (pairForSide f b i)).2) ∈ cyclicOrderCover (c b i))
    (hnd : ∀ b, (cyclicHamiltonAll k c b).Nodup)
    (hcov : ∀ b, (cyclicHamiltonAll k c b).toFinset=edgeCover (sideLengths R b)) :
    HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  classical
  exact hasFactors_chromaticIndex _ (composite_cyclicHamilton_factors k hk0 R hR d f hf c hc hk hnd hcov)

#print axioms rotatedHamilton_spec
#print axioms composite_cyclicHamilton_factors
#print axioms composite_cyclicHamilton_chromaticIndex
end EPGGeneral
