/- SPDX-License-Identifier: MIT -/
import PrimeCyclePath
import OrbitListCover
import CyclicLengthCover
set_option warningAsError true
namespace EPGHole
open EPGOrbit
variable {m k : ℕ} [Fact (m+1).Prime]

def slotCycle (u d : R m) : List (Edge (R m)) :=
  List.ofFn (fun i : Fin (m+1) => (primeWalk u d i,primeWalk u d i+d))

def slotLengthSet (d : Fin k → R m) : Finset (R m) := Finset.univ.image d

def slotCycles (u d : Fin k → R m) : List (Edge (R m)) :=
  (List.finRange k).flatMap (fun i => slotCycle (u i) (d i))

theorem slotCycle_exact (u d : R m) (hd : d ≠ 0) (hn : d ≠ -d) :
    (unorderedList (slotCycle u d)).Nodup ∧
      (unorderedList (slotCycle u d)).toFinset = edgeOrbit d := by
  have hb : Function.Bijective (primeWalk u d) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨primeWalk_injective u d hd,by simp [R,ZMod.card]⟩
  exact ofFn_directedOrbit_exact (primeWalk u d) hb hn rfl

omit [Fact (m+1).Prime] in
theorem slotDiff_mem (d : Fin k → R m) (i : Fin k) : d i ∈ slotLengthSet d :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

/-- Across distinct positive differences, all canonical directed slot cycles
give each actual unordered edge in the intended layer exactly once. -/
theorem slotCycles_exact (u d : Fin k → R m) (hi : Function.Injective d)
    (hNo : NoOpposite (slotLengthSet d)) :
    (unorderedList (slotCycles u d)).Nodup ∧
    (unorderedList (slotCycles u d)).toFinset = edgeCover (slotLengthSet d) := by
  classical
  have hh (i : Fin k) : d i ≠ -(d i) := by
    intro he
    exact hNo _ (slotDiff_mem d i) (he ▸ slotDiff_mem d i)
  have hz (i : Fin k) : d i ≠ 0 := by
    intro h
    apply hh i
    simp [h]
  have heach (i : Fin k) := slotCycle_exact (u i) (d i) (hz i) (hh i)
  have hm : unorderedList (slotCycles u d) =
      (List.finRange k).flatMap (fun i => unorderedList (slotCycle (u i) (d i))) := by
    simp [unorderedList,slotCycles,List.map_flatMap]
  rw [hm]
  constructor
  · apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => (heach i).1,?_⟩
    apply (List.nodup_finRange k).imp_of_mem
    intro i j _ _ hij
    change (unorderedList (slotCycle (u i) (d i))).Disjoint (unorderedList (slotCycle (u j) (d j)))
    rw [List.disjoint_left]
    intro e hei hej
    have hai : e ∈ edgeOrbit (d i) := by rw [←(heach i).2]; exact List.mem_toFinset.mpr hei
    have haj : e ∈ edgeOrbit (d j) := by rw [←(heach j).2]; exact List.mem_toFinset.mpr hej
    exact Finset.disjoint_left.mp
      (edgeOrbit_disjoint hNo (slotDiff_mem d i) (slotDiff_mem d j) (fun h => hij (hi h))) hai haj
  · ext e
    simp only [List.mem_toFinset,List.mem_flatMap,edgeCover,Finset.mem_biUnion,
      slotLengthSet,Finset.mem_image,Finset.mem_univ,true_and, List.mem_finRange]
    constructor
    · rintro ⟨i,hei⟩
      exact ⟨d i,⟨i,rfl⟩,by rw [←(heach i).2]; exact List.mem_toFinset.mpr hei⟩
    · rintro ⟨_,⟨i,rfl⟩,hei⟩
      exact ⟨i,List.mem_toFinset.mp (by rw [(heach i).2]; exact hei)⟩

#print axioms slotCycle_exact
#print axioms slotDiff_mem
#print axioms slotCycles_exact
end EPGHole
