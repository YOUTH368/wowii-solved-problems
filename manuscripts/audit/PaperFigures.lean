import PaperTrees
import PaperExamples
namespace PaperFigures
open CaterpillarTwins CaterpillarTwins.Refined PaperExamples HyperCycles
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
def leaves : Fin 8 → ℕ := ![3,0,1,3,3,2,2,2]

theorem pendants : halfLoadAt leaves 7 = 6 ∧ min (leaves 1) (leaves 6) = 0 ∧
    halfLoadAt (fun i => leaves i + 1) 7 = 10 := by decide +kernel

theorem nine_edges : hasTwins (cat leaves) 9 := by
  by_contra h
  have hh := reflection_plus_one (M:=8) leaves h (q:=7) (by decide)
  rw [pendants.2.2] at hh
  omega

theorem axes (x y : Bits pair) :
    (graph x \ graph y).card =
    (if x 0 = y 0 then 0 else 4) + (if x 1 = y 1 then 0 else 5) := by
  rw [exact_cost]
  unfold cost
  change (∑ j : Fin 2, if x j = y j then 0 else j.val+1+3) = _
  rw [Fin.sum_univ_two]
  rfl
end PaperFigures
