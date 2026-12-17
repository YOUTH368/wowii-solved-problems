import Order33Final

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem highSide_mem {G : SimpleGraph V} {c : V → Bool} {b : Bool} {v : V} :
    v∈highSide G c b ↔ v∈highVertices G ∧ c v=b := by
  classical
  simp [highSide]

omit [DecidableEq V] in
theorem highSide_card_add (G : SimpleGraph V) (c : V → Bool) (b : Bool) :
    (highSide G c b).card+(highSide G c (!b)).card=(highVertices G).card := by
  cases b
  · simpa only [Bool.not_false,add_comm] using highSide_card_sum G c
  · simpa only [Bool.not_true] using highSide_card_sum G c

theorem maxCut_flip_sub (G : SimpleGraph V) (c : V → Bool) (v : V) :
    let f := Function.update c v (!c v)
    let R := (univ : Finset V).erase v
    (∑ a∈R,∑ b∈R,crossCost G f a b)=(∑ a∈R,∑ b∈R,crossCost G c a b) := by
  dsimp only
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  have hau := (mem_erase.mp ha).1
  have hbu := (mem_erase.mp hb).1
  simp only [crossCost]
  rw [Function.update_of_ne hau,Function.update_of_ne hbu]

theorem maximal_cut_stable (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f≤cutScore G c) (v : V) :
    (cutNbrs G v).card≤2*(crossNbrs G c v).card := by
  let f := Function.update c v (!c v)
  have h := hMax f
  rw [cutScore_split G f v,cutScore_split G c v,maxCut_flip_sub G c v] at h
  have he := flip_row_sum G c v
  rw [←rowCost_eq_card G c]
  change rowCost G c v+rowCost G f v=_ at he
  omega

theorem highSide_omit (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f≤cutScore G c) (b : Bool) :
    CanOmit G (highSide G c b) := by
  intro v hv
  obtain ⟨hH,hC⟩ := highSide_mem.mp hv
  have hDeg := mem_highVertices.mp hH
  have hCut := maximal_cut_stable G c hMax v
  have h2 : 1<(crossNbrs G c v).card := by omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp h2
  have hx' := mem_crossNbrs.mp hx
  have hy' := mem_crossNbrs.mp hy
  exact ⟨x,y,fun h=>hx'.2 (hC.trans (highSide_mem.mp h).2.symm),
    fun h=>hy'.2 (hC.trans (highSide_mem.mp h).2.symm),hxy,hx'.1,hy'.1⟩

theorem highSide_balanced_of_failure (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f≤cutScore G c) (m : ℕ)
    (hH : (highVertices G).card=2*m) (hT : (countSet G).card=2*m+1) (hF : Fails G) (b : Bool) :
    (highSide G c b).card=m := by
  have hSum := highSide_card_add G c b
  have hle (q : Bool) : (highSide G c q).card≤m := by
    by_contra h
    exact hF ⟨_,highSide_omit G c hMax q,by rw [hT]; omega⟩
  have h1 := hle b
  have h2 := hle (!b)
  omega

theorem maximal_cut_strict_high (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f≤cutScore G c) (m : ℕ)
    (hH : (highVertices G).card=2*m) (hT : (countSet G).card=2*m+1) (hF : Fails G)
    (v : V) (hv : v∈highVertices G) :
    (cutNbrs G v).card<2*(crossNbrs G c v).card := by
  by_contra h
  have hS := maximal_cut_stable G c hMax v
  have hEq : 2*(crossNbrs G c v).card=(cutNbrs G v).card := by omega
  let f := Function.update c v (!c v)
  have he := flip_row_sum G c v
  have hRow : rowCost G c v=rowCost G f v := by
    rw [←rowCost_eq_card] at hEq
    change rowCost G c v+rowCost G f v=_ at he
    omega
  have hSame : cutScore G c=cutScore G f := by
    rw [cutScore_split G c v,cutScore_split G f v,maxCut_flip_sub G c v,hRow]
  have hFmax (g : V → Bool) : cutScore G g≤cutScore G f := hSame ▸ hMax g
  have hCa := highSide_balanced_of_failure G c hMax m hH hT hF (c v)
  have hFa := highSide_balanced_of_failure G f hFmax m hH hT hF (c v)
  have hErase : highSide G f (c v)=(highSide G c (c v)).erase v := by
    ext x
    rw [highSide_mem,mem_erase,highSide_mem]
    by_cases hx : x=v
    · subst x
      cases hc : c v <;> simp [f,hc]
    · simp [hx,f,and_comm]
  have hMem : v∈highSide G c (c v) := highSide_mem.mpr ⟨hv,rfl⟩
  rw [hErase,card_erase_of_mem hMem,hCa] at hFa
  have hPos := card_pos.mpr ⟨v,hMem⟩
  omega

theorem highOutsideNbr_card_le_one (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f≤cutScore G c) (m : ℕ)
    (hH : (highVertices G).card=2*m) (hT : (countSet G).card=2*m+1) (hF : Fails G)
    (b : Bool) (hCut : ∀ v∈highSide G c (!b),3≤(crossNbrs G c v).card)
    (v : V) (hv : v∈highSide G c b) :
    ((cutNbrs G v)\highSide G c (!b)).card≤1 := by
  let A := highSide G c (!b)
  let B := (cutNbrs G v)\A
  have hA := highSide_balanced_of_failure G c hMax m hH hT hF (!b)
  have hV : v∉A := by
    intro h
    have he := (highSide_mem.mp hv).2.symm.trans (highSide_mem.mp h).2
    cases b <;> contradiction
  by_contra h
  have hB : 1<B.card := by change ¬ B.card≤1 at h; omega
  have hCard : (insert v A).card=m+1 := by rw [card_insert_of_notMem hV,hA]
  apply hF
  refine ⟨insert v A,?_,by rw [hCard,hT]; omega⟩
  intro w hw
  rcases mem_insert.mp hw with rfl | hW
  · obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hB
    have hp (z : V) (hz : z∈B) : z∉insert w A ∧ G.Adj w z := by
      obtain ⟨hN,hC⟩ := mem_sdiff.mp hz
      have ha := mem_cutNbrs.mp hN
      exact ⟨fun hu=>(mem_insert.mp hu).elim (fun hZ=>ha.ne hZ.symm) hC,ha⟩
    exact ⟨x,y,(hp _ hx).1,(hp _ hy).1,hxy,(hp _ hx).2,(hp _ hy).2⟩
  · have hC := hCut w hW
    have h2 : 1<((crossNbrs G c w).erase v).card := by
      by_cases hv : v∈crossNbrs G c w
      · rw [card_erase_of_mem hv]; omega
      · rw [erase_eq_of_notMem hv]; omega
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp h2
    have hp (z : V) (hz : z∈(crossNbrs G c w).erase v) : z∉insert v A ∧ G.Adj w z := by
      obtain ⟨hne,hN⟩ := mem_erase.mp hz
      obtain ⟨had,hneC⟩ := mem_crossNbrs.mp hN
      exact ⟨fun hu=>(mem_insert.mp hu).elim hne
        (fun hQ=>hneC ((highSide_mem.mp hW).2.trans (highSide_mem.mp hQ).2.symm)),had⟩
    exact ⟨x,y,(hp _ hx).1,(hp _ hy).1,hxy,(hp _ hx).2,(hp _ hy).2⟩

theorem highSameNbr_card_le_one (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f≤cutScore G c) (m : ℕ)
    (hH : (highVertices G).card=2*m) (hT : (countSet G).card=2*m+1) (hF : Fails G)
    (b : Bool) (hCut : ∀ v∈highSide G c (!b),3≤(crossNbrs G c v).card)
    (v : V) (hv : v∈highSide G c b) :
    ((cutNbrs G v).filter (fun x=>c x=b)).card≤1 := by
  refine (card_le_card (s:= (cutNbrs G v).filter (fun x=>c x=b))
    (t:=(cutNbrs G v)\highSide G c (!b)) ?_).trans
    (highOutsideNbr_card_le_one G c hMax m hH hT hF b hCut v hv)
  intro x hx
  obtain ⟨hN,hc⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨hN,fun h=>?_⟩
  have he := hc.symm.trans (highSide_mem.mp h).2
  cases b <;> contradiction

end Wowii384b.Kernel

