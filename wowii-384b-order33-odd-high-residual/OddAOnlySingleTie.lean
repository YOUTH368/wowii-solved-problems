import OddAOnlyTiedCases

namespace Wowii384b.Kernel.OddAOnlyFrame
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (f : OddAOnlyFrame G)

theorem one_mark_fragile_exception_bound {v : V} (hv : v∈f.fragile f.large)
    (hm : v=f.hs ∨ v=f.ht) :
    (f.exceptional (!f.large)).card≤2*(f.fragile f.large).card-1 := by
  classical
  let F := f.fragile f.large
  let g (v : V) := (cutNbrs G v∩f.side (!f.large)).card
  have hF : F=insert v (F.erase v) := (insert_erase hv).symm
  have hSum : (∑ w∈F,g w) ≤ 1+2*(F.card-1) := by
    conv_lhs => rw [hF]
    rw [sum_insert (notMem_erase _ _)]
    apply Nat.add_le_add (f.marked_fragile_large_cross_le_one hv hm)
    calc
      _ ≤ ∑ _w∈F.erase v,(2:ℕ) := by
        apply sum_le_sum
        intro w hw
        have h2 := (mem_filter.mp (mem_erase.mp hw).2).2
        have hSub : cutNbrs G w∩f.side (!f.large)⊆cutNbrs G w\f.side f.large :=
          fun a ha => mem_sdiff.mpr ⟨(mem_inter.mp ha).1,fun he =>
            Finset.disjoint_left.mp (f.side_disjoint f.large) he (mem_inter.mp ha).2⟩
        exact (card_le_card hSub).trans_eq h2
      _ = _ := by rw [sum_const_nat (m:=2) (fun _ _=>rfl),card_erase_of_mem hv,Nat.mul_comm]
  have hNe : (!f.large)≠f.large := by cases f.large <;> decide
  have hE : (f.exceptional (!f.large)).card≤∑ w∈F,g w := by
    rw [exceptional,if_neg hNe,empty_union,Bool.not_not]
    exact card_biUnion_le
  have hFcard : 0<F.card := card_pos.mpr ⟨v,hv⟩
  change (f.exceptional (!f.large)).card≤2*F.card-1
  omega

private def oneMarkRadius (n : ℕ) : ℕ := if 16≤n then 5 else if 8≤n then 4 else if 4≤n then 3 else 2

private theorem oneMark_radius_valid :
    ∀ n : Fin 19, ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+n.val →
      r.val≤oneMarkRadius n.val := by
  decide +kernel

private theorem one_mark_raw_caps :
    ∀ x : Fin 3, ∀ y : Fin 2, 1≤x.val →
      let nA := 18+3*y.val-3*x.val
      let nB := 9+3*x.val-3*y.val
      let a := oneMarkRadius nA+(2*x.val-1).choose 2+(14-y.val)+1
      let b := oneMarkRadius nB+(2+2*y.val).choose 2+(15-x.val)+1
      max a b ≤ (if x.val+y.val=3 then 24 else 25) := by
  decide +kernel

private theorem one_mark_refined_caps :
    ∀ x : Fin 3, ∀ y : Fin 2, 1≤x.val → x.val+y.val=3 →
      3+(2*x.val-1).choose 2+(14-y.val)+1≤23 ∧
      3+(2+2*y.val).choose 2+(15-x.val)+1≤23 := by
  decide +kernel

/-- A single degree-four fragile cannot coexist with at most one ordinary fragile
on each side in the A-only support frame. The two one-sided ordinary pairs are separate. -/
theorem single_degree_four_small_counts_impossible {v : V}
    (hv : v∈f.fragile f.large) (hD : (cutNbrs G v).card=4)
    (hUnique : ∀ w∈f.allFragile, (cutNbrs G w).card=4 → w=v)
    (hX₂ : (f.fragile f.large).card≤2) (hY₁ : (f.fragile (!f.large)).card≤1) : False := by
  classical
  let x := (f.fragile f.large).card
  let y := (f.fragile (!f.large)).card
  let A := f.side f.large
  let B := f.side (!f.large)
  let EA := f.exceptional f.large
  let EB := f.exceptional (!f.large)
  let E := EA∪EB
  let F := f.allFragile.erase v
  have hX : 1≤x := card_pos.mpr ⟨v,hv⟩
  have hvF : v∈f.allFragile := mem_union_left _ hv
  have hF : F.card=x+y-1 := by
    rw [show F=f.allFragile.erase v from rfl,card_erase_of_mem hvF,f.fragile_card f.large]
  have hOrd (w : V) (hw : w∈F) : triangleCount G w=2 ∨ triangleCount G w=3 :=
    f.ordinary_triangleCount (mem_erase.mp hw).2
      (fun hh => (mem_erase.mp hw).1 (hUnique w (mem_erase.mp hw).2 hh))
  have hMark := f.degree_four_in_mark_pair hvF hD
  have hEB : EB.card≤2*x-1 := f.one_mark_fragile_exception_bound hv hMark
  have hEA := f.exceptional_card f.large
  rw [if_pos rfl] at hEA
  change EA.card≤2+2*y at hEA
  have hE : E.card≤2*(x+y)+1 := (card_union_le _ _).trans (by omega)
  have hMarkIn : v∈f.lightException f.large := by
    refine mem_filter.mpr ⟨?_,(f.mark_degree_four_triangle_le_four hv hD).trans (by decide)⟩
    rw [exceptional,if_pos rfl]
    exact mem_union_left _ (by rw [mem_insert,mem_singleton]; exact hMark)
  have hLpos : 1≤(f.lightException f.large).card := card_pos.mpr ⟨v,hMarkIn⟩
  let nA := 18+3*y-3*x
  let nB := 9+3*x-3*y
  have hLeft (w : V) (hw : w∈A) : (f.linked (!f.large) w).card≤oneMarkRadius nA := by
    exact f.linked_cap_counting F (erase_subset _ _) hOrd f.large hw nA (oneMarkRadius nA)
      (fun r hr => oneMark_radius_valid ⟨nA,by dsimp [nA,x,y] at *; omega⟩ r hr)
      (by change 9+3*EA.card≤nA+3*F.card; rw [hF]; dsimp [nA]; omega)
  have hRight (w : V) (hw : w∈B) : (f.linked f.large w).card≤oneMarkRadius nB := by
    have h := f.linked_cap_counting F (erase_subset _ _) hOrd (!f.large) hw nB (oneMarkRadius nB)
      (fun r hr => oneMark_radius_valid ⟨nB,by dsimp [nB,x,y] at *; omega⟩ r hr)
      (by change 9+3*EB.card≤nB+3*F.card; rw [hF]; dsimp [nB]; omega)
    simpa only [Bool.not_not] using h
  have hGeometry (a b k : ℕ)
      (hCA : a+(2*x-1).choose 2+(14-y)+1≤k)
      (hCB : b+(2+2*y).choose 2+(15-x)+1≤k)
      (hA : ∀ w∈A, (f.linked (!f.large) w).card≤a)
      (hB : ∀ w∈B, (f.linked f.large w).card≤b) :
      ∀ w∈highVertices G, w∉E → triangleCount G w≤k := by
    intro w hw hNot
    rw [← f.side_union f.large] at hw
    rcases mem_union.mp hw with h|h
    · have hr : w∉EA := fun he => hNot (mem_union_left _ he)
      have ht := f.regular_triangle_linked_cap f.large h hr (14-y) (fun u _ _ => by
        have hh := f.common_bound_misses_fragile f.large h hr u
        rw [f.sideB_card] at hh
        exact hh)
      change triangleCount G w≤(f.linked (!f.large) w).card+EB.card.choose 2+(14-y)+1 at ht
      have hR := hA w h
      have hCh := Nat.choose_le_choose 2 hEB
      omega
    · have hr : w∉EB := fun he => hNot (mem_union_right _ he)
      have ht := f.regular_triangle_linked_cap (!f.large) h hr (15-x) (fun u _ _ => by
        have hh := f.common_bound_misses_fragile (!f.large) h hr u
        rw [Bool.not_not,show A.card=15 from f.sizeA] at hh
        simpa only [Bool.not_not] using hh)
      rw [Bool.not_not] at ht
      change triangleCount G w≤(f.linked f.large w).card+EA.card.choose 2+(15-x)+1 at ht
      have hR := hB w h
      have hCh := Nat.choose_le_choose 2 hEA
      omega
  let k : ℕ := if x+y=3 then 24 else 25
  have hNum := one_mark_raw_caps ⟨x,by dsimp [x]; omega⟩ ⟨y,by dsimp [y]; omega⟩ hX
  change max (oneMarkRadius nA+(2*x-1).choose 2+(14-y)+1)
    (oneMarkRadius nB+(2+2*y).choose 2+(15-x)+1) ≤ k at hNum
  have hRaw := hGeometry (oneMarkRadius nA) (oneMarkRadius nB) k
    ((le_max_left _ _).trans hNum) ((le_max_right _ _).trans hNum) hLeft hRight
  have hk : 15≤k := by dsimp [k]; split <;> decide
  have hLight (j : Bool) := f.lightException_total_bound (k:=k) hk hRaw j
  by_cases hxy : x+y=3
  · have ha := hLight f.large
    have hb := hLight (!f.large)
    change 30+(f.lightException f.large).card≤k+E.card at ha
    change 30+(f.lightException (!f.large)).card≤k+E.card at hb
    have hk24 : k=24 := by simp [k,hxy]
    rw [hk24] at ha hb
    have hNum3 : ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+6 → r.val≤3 := by decide +kernel
    have hRow (j : Bool) (w : V) (hw : w∈f.side j) (hB : 9+3*(f.lightException j).card≤6+3*F.card) :
        (f.linked (!j) w).card≤3 :=
      f.linked_cap_light_counting F (erase_subset _ _) hOrd j hw 6 3 hNum3 hB
    have hA' (w : V) (hw : w∈A) : (f.linked (!f.large) w).card≤3 :=
      hRow f.large w hw (by omega)
    have hB' (w : V) (hw : w∈B) : (f.linked f.large w).card≤3 := by
      simpa only [Bool.not_not] using hRow (!f.large) w hw (by omega)
    have hh := one_mark_refined_caps ⟨x,by dsimp [x]; omega⟩ ⟨y,by dsimp [y]; omega⟩ hX hxy
    have h23 := hGeometry 3 3 23 hh.1 hh.2 hA' hB'
    have h := f.lightException_total_bound (k:=23) (by decide) h23 f.large
    change 30+(f.lightException f.large).card≤23+E.card at h
    omega
  · have ha := hLight f.large
    change 30+(f.lightException f.large).card≤k+E.card at ha
    rw [show k=25 from by simp [k,hxy]] at ha
    change x≤2 at hX₂
    change y≤1 at hY₁
    omega

#print axioms one_mark_fragile_exception_bound
#print axioms single_degree_four_small_counts_impossible

end Wowii384b.Kernel.OddAOnlyFrame
