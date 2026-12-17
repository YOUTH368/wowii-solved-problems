import ActualTwoPositive31
import H31NumericLemmas

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Low31Shape
variable {G : SimpleGraph V} (F : Low31Shape G)

noncomputable def singles : Finset V := if F.pair then ∅ else {F.x,F.y}
noncomputable def pairs : Finset V := if F.pair then {F.x} else ∅
noncomputable def L : Finset V := F.singles∪F.pairs

noncomputable def lowSingleCount (w : V) : Fin 3 :=
  ⟨(F.singles∩cutNbrs G w).card,by
    have h := card_le_card (inter_subset_left : F.singles∩cutNbrs G w⊆F.singles)
    have hh : F.singles.card≤2 := by
      unfold singles
      split
      · simp
      · simp [F.xy]
    omega⟩

noncomputable def lowPairSupport (w : V) : Bool := decide (F.pair=true ∧ w∈cutNbrs G F.x)
noncomputable def leafSupport (w : V) : Bool := decide (w∈cutNbrs G F.z)

theorem L_iff (w : V) : w∈F.L ↔ w=F.x ∨ F.pair=false ∧ w=F.y := by
  cases hp : F.pair <;> simp [L,singles,pairs,hp]

theorem L_low (w : V) (hw : w∈F.L) : w∉highVertices G := by
  rcases (F.L_iff w).mp hw with rfl | ⟨_,rfl⟩
  · exact F.xLow
  · exact F.yLow

theorem L_ind (a : V) (ha : a∈F.L) (b : V) (hb : b∈F.L) : a∉cutNbrs G b := by
  cases hp : F.pair
  · have hN := F.edges
    rw [hp] at hN
    simp only [Bool.false_eq_true,if_false] at hN
    rcases (F.L_iff b).mp hb with rfl | ⟨_,rfl⟩
    · exact fun h=>F.L_low a ha (hN.1 h)
    · exact fun h=>F.L_low a ha (hN.2 h)
  · have ha' : a=F.x := by simpa only [F.L_iff a,hp,Bool.true_eq_false,false_and,or_false] using ha
    have hb' : b=F.x := by simpa only [F.L_iff b,hp,Bool.true_eq_false,false_and,or_false] using hb
    rw [ha',hb']
    exact fun h=>G.irrefl (mem_cutNbrs.mp h)

theorem low_outside (w : V) : w∉highVertices G ↔ w=F.z ∨ w=F.x ∨ w=F.y := by
  rw [←mem_compl,F.low,mem_insert,mem_insert,mem_singleton]

omit [Fintype V] in
private theorem two_inter_card (a b : V) (T : Finset V) (h : a≠b) :
    (({a,b}:Finset V)∩T).card=(if a∈T then 1 else 0)+(if b∈T then 1 else 0) := by
  by_cases ha : a∈T <;> by_cases hb : b∈T
  · rw [insert_inter_of_mem ha,singleton_inter_of_mem hb,if_pos ha,if_pos hb]
    simp [h]
  · rw [insert_inter_of_mem ha,singleton_inter_of_notMem hb,if_pos ha,if_neg hb]
    simp
  · rw [insert_inter_of_notMem ha,singleton_inter_of_mem hb,if_neg ha,if_pos hb]
    simp
  · rw [insert_inter_of_notMem ha,singleton_inter_of_notMem hb,if_neg ha,if_neg hb]
    simp

theorem low_singleton_weight_count (w : V) :
    (F.lowSingleCount w).val=if F.pair then 0 else
      (if w∈cutNbrs G F.x then 1 else 0)+(if w∈cutNbrs G F.y then 1 else 0) := by
  classical
  cases hp : F.pair
  · have hX : F.x∈cutNbrs G w ↔ w∈cutNbrs G F.x :=
      ⟨fun h=>mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm,fun h=>mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm⟩
    have hY : F.y∈cutNbrs G w ↔ w∈cutNbrs G F.y :=
      ⟨fun h=>mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm,fun h=>mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm⟩
    change (F.singles∩cutNbrs G w).card=_
    simp only [singles,hp,Bool.false_eq_true,if_false]
    rw [two_inter_card F.x F.y _ F.xy]
    simp only [hX,hY]
  · simp [lowSingleCount,singles,hp]

theorem low_tag_valid (w : V) :
    (if F.pair then decide (F.lowSingleCount w=0) else !(F.lowPairSupport w))=true := by
  cases h : F.pair
  · simp [lowPairSupport,h]
  · have hx : F.lowSingleCount w=0 := Fin.ext (by simp [low_singleton_weight_count,h])
    simp [hx]

theorem positive_neighbors_count (w : V) (hw : w∈highVertices G) :
    (({F.x,F.y}:Finset V)∩cutNbrs G w).card=h31X (F.lowSingleCount w) (F.lowPairSupport w) := by
  classical
  cases h : F.pair
  · simp [lowSingleCount,lowPairSupport,singles,h31X,h]
  · have hE := F.edges
    simp only [h,if_true] at hE
    obtain ⟨c,hc,hX,hY⟩ := hE
    have hwX : w≠F.x := fun e=>F.xLow (e ▸ hw)
    have hwY : w≠F.y := fun e=>F.yLow (e ▸ hw)
    have hx : F.x∈cutNbrs G w ↔ w=c := by
      have hh : F.x∈cutNbrs G w ↔ w∈cutNbrs G F.x :=
        ⟨fun h=>mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm, fun h=>mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm⟩
      rw [hh,hX]
      simp [hwY]
    have hy : F.y∈cutNbrs G w ↔ w=c := by
      have hh : F.y∈cutNbrs G w ↔ w∈cutNbrs G F.y :=
        ⟨fun h=>mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm, fun h=>mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm⟩
      rw [hh,hY]
      simp [hwX]
    rw [two_inter_card F.x F.y _ F.xy]
    simp only [hx,hy]
    by_cases he : w=c <;> simp [h31X,lowSingleCount,singles,lowPairSupport,h,hX,hwY,he]

end Low31Shape
end Wowii384b.Kernel

