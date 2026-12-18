import Order33T31Close

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem odd_omit_add_single_with_marks
    (G : SimpleGraph V) (A L R : Finset V) (b : V)
    (hBase : CanOmit G A)
    (hMark : ∀ w ∈ A \ R, ∀ l ∈ L, ¬G.Adj w l)
    (hReg : ∀ w ∈ A \ R, G.Adj w b → 3 ≤ ((cutNbrs G w) \ A).card)
    (hFresh : ∀ w ∈ insert b L, ∃ u v : V,
      u ∉ ((A \ R) ∪ insert b L) ∧ v ∉ ((A \ R) ∪ insert b L) ∧
      u ≠ v ∧ G.Adj w u ∧ G.Adj w v) :
    CanOmit G ((A \ R) ∪ insert b L) := by
  intro w hw
  rcases mem_union.mp hw with hw | hw
  · by_cases had : G.Adj w b
    · have hcard : 1 < (((cutNbrs G w) \ A).erase b).card := by
        have hle := pred_card_le_card_erase (s := (cutNbrs G w) \ A) (a := b)
        have hthree := hReg w hw had
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hcard
      have hOut (x : V) (hx : x ∈ (((cutNbrs G w) \ A).erase b)) :
          x ∉ ((A \ R) ∪ insert b L) := by
        intro h
        have h₁ := mem_erase.mp hx
        have h₂ := mem_sdiff.mp h₁.2
        rcases mem_union.mp h with h | h
        · exact h₂.2 (mem_sdiff.mp h).1
        · rcases mem_insert.mp h with h | h
          · exact h₁.1 h
          · exact hMark w hw x h (mem_cutNbrs.mp h₂.1)
      exact ⟨u,v,hOut u hu,hOut v hv,huv,
        mem_cutNbrs.mp (mem_sdiff.mp (mem_erase.mp hu).2).1,
        mem_cutNbrs.mp (mem_sdiff.mp (mem_erase.mp hv).2).1⟩
    · obtain ⟨u,v,hu,hv,huv,hwu,hwv⟩ := hBase w (mem_sdiff.mp hw).1
      have hOut (x : V) (hx : x ∉ A) (hwx : G.Adj w x) :
          x ∉ ((A \ R) ∪ insert b L) := by
        intro h
        rcases mem_union.mp h with h | h
        · exact hx (mem_sdiff.mp h).1
        · rcases mem_insert.mp h with h | h
          · exact had (h ▸ hwx)
          · exact hMark w hw x h hwx
      exact ⟨u,v,hOut u hu hwu,hOut v hv hwv,huv,hwu,hwv⟩
  · exact hFresh w hw

theorem odd_split_supports_no_common_regular
    (G : SimpleGraph V) (A : Finset V) (hBase : CanOmit G A) (hF : Fails G)
    (hs : A.card + 1 = ((countSet G).card + 1) / 2)
    {x z y w l m b : V} (hx : x ∈ A) (hz : z ∈ A) (hxz : x ≠ z)
    (hy : y ∉ A) (hw : w ∉ A) (hl : l ∉ A) (hm : m ∉ A)
    (hlm : l ≠ m) (hb : b ∉ A) (hbl : b ≠ l) (hbm : b ≠ m)
    (hyL : y ∉ ({b,l,m} : Finset V)) (hwL : w ∉ ({b,l,m} : Finset V))
    (hL : cutNbrs G l = {x,y}) (hM : cutNbrs G m = {z,w})
    (hbX : G.Adj b x) (hbZ : G.Adj b z)
    (hReg : ∀ v ∈ A, G.Adj v b → 3 ≤ ((cutNbrs G v) \ A).card) : False := by
  let R : Finset V := {x,z}
  let L : Finset V := {l,m}
  let O := (A \ R) ∪ insert b L
  have hRet (v : V) (hv : v ∉ A \ R) (hLv : v ∉ insert b L) : v ∉ O :=
    fun h => (mem_union.mp h).elim hv hLv
  have hX : x ∉ O := hRet x (by simp [R]) (by
    intro h
    rcases (by simpa [L] using h : x = b ∨ x = l ∨ x = m) with h | h | h
    · exact hb (h ▸ hx)
    · exact hl (h ▸ hx)
    · exact hm (h ▸ hx))
  have hZ : z ∉ O := hRet z (by simp [R]) (by
    intro h
    rcases (by simpa [L] using h : z = b ∨ z = l ∨ z = m) with h | h | h
    · exact hb (h ▸ hz)
    · exact hl (h ▸ hz)
    · exact hm (h ▸ hz))
  have hY : y ∉ O := hRet y (fun h => hy (mem_sdiff.mp h).1) (by simpa [L] using hyL)
  have hW : w ∉ O := hRet w (fun h => hw (mem_sdiff.mp h).1) (by simpa [L] using hwL)
  have hO : CanOmit G O := by
    apply odd_omit_add_single_with_marks G A L R b hBase
    · intro v hv p hp hAdj
      have hc := mem_cutNbrs.mpr hAdj.symm
      rcases (by simpa [L] using hp : p = l ∨ p = m) with rfl | rfl
      · rw [hL, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact (mem_sdiff.mp hv).2 (by simp [R])
        · exact hy (mem_sdiff.mp hv).1
      · rw [hM, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact (mem_sdiff.mp hv).2 (by simp [R])
        · exact hw (mem_sdiff.mp hv).1
    · exact fun v hv => hReg v (mem_sdiff.mp hv).1
    · intro v hv
      rcases (by simpa [L] using hv : v = b ∨ v = l ∨ v = m) with rfl | rfl | rfl
      · exact ⟨x,z,hX,hZ,hxz,hbX,hbZ⟩
      · exact ⟨x,y,hX,hY,fun h => hy (h ▸ hx),
          mem_cutNbrs.mp (by simp [hL]),mem_cutNbrs.mp (by simp [hL])⟩
      · exact ⟨z,w,hZ,hW,fun h => hw (h ▸ hz),
          mem_cutNbrs.mp (by simp [hM]),mem_cutNbrs.mp (by simp [hM])⟩
  have hSub : R ⊆ A := insert_subset hx (singleton_subset_iff.mpr hz)
  have hD : Disjoint (A \ R) (insert b L) := disjoint_left.mpr (by
    intro v hv he
    have hA := (mem_sdiff.mp hv).1
    rcases (by simpa [L] using he : v = b ∨ v = l ∨ v = m) with rfl | rfl | rfl
    · exact hb hA
    · exact hl hA
    · exact hm hA)
  have hA : 2 ≤ A.card := card_le_card hSub |>.trans' (by simp [R,hxz])
  have hc : O.card = A.card - 2 + 3 := by
    change ((A \ R) ∪ insert b L).card = A.card - 2 + 3
    rw [card_union_of_disjoint hD, card_sdiff_of_subset hSub]
    have hRC : R.card = 2 := by simp [R,hxz]
    have hLC : (insert b L).card = 3 := by simp [L,hlm,hbl,hbm]
    rw [hRC,hLC]
  exact hF ⟨O,hO,by omega⟩

theorem odd_omit_add_two_unblocked
    (G : SimpleGraph V) (B : Finset V) (hBase : CanOmit G B)
    {x z : V}
    (hReg : ∀ v ∈ B, (G.Adj v x ∨ G.Adj v z) → 3 ≤ ((cutNbrs G v) \ B).card)
    (hNo : ∀ v ∈ B, ¬(G.Adj v x ∧ G.Adj v z))
    (hFresh : ∀ w ∈ ({x,z} : Finset V), ∃ u v : V,
      u ∉ B ∪ {x,z} ∧ v ∉ B ∪ {x,z} ∧ u ≠ v ∧ G.Adj w u ∧ G.Adj w v) :
    CanOmit G (B ∪ {x,z}) := by
  intro v hv
  rcases mem_union.mp hv with hvB | hvF
  · by_cases hAdj : G.Adj v x ∨ G.Adj v z
    · let T := (cutNbrs G v) \ B
      have hT : 3 ≤ T.card := hReg v hvB hAdj
      have hOne (m n : V) (hn : ¬ G.Adj v n) :
          ∃ u w : V, u ∉ B ∪ {m,n} ∧ w ∉ B ∪ {m,n} ∧
            u ≠ w ∧ G.Adj v u ∧ G.Adj v w := by
        have hcard : 1 < (T.erase m).card := by
          have hle := pred_card_le_card_erase (s := T) (a := m)
          omega
        obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.mp hcard
        have hOut (p : V) (hp : p ∈ T.erase m) : p ∉ B ∪ {m,n} := by
          have hpE := mem_erase.mp hp
          have hpT := mem_sdiff.mp hpE.2
          intro h
          rcases mem_union.mp h with h | h
          · exact hpT.2 h
          · rcases (by simpa only [mem_insert,mem_singleton] using h : p = m ∨ p = n) with h | h
            · exact hpE.1 h
            · exact hn (h ▸ mem_cutNbrs.mp hpT.1)
        exact ⟨u,w,hOut u hu,hOut w hw,huw,
          mem_cutNbrs.mp (mem_sdiff.mp (mem_erase.mp hu).2).1,
          mem_cutNbrs.mp (mem_sdiff.mp (mem_erase.mp hw).2).1⟩
      rcases hAdj with h | h
      · exact hOne x z (fun hz => hNo v hvB ⟨h,hz⟩)
      · simpa only [Finset.pair_comm] using hOne z x (fun hx => hNo v hvB ⟨hx,h⟩)
    · obtain ⟨u,w,hu,hw,huw,hvu,hvw⟩ := hBase v hvB
      have hOut (p : V) (hp : p ∉ B) (hvp : G.Adj v p) : p ∉ B ∪ {x,z} := by
        intro h
        rcases mem_union.mp h with h | h
        · exact hp h
        · rcases (by simpa only [mem_insert,mem_singleton] using h : p=x ∨ p=z) with rfl | rfl
          · exact hAdj (Or.inl hvp)
          · exact hAdj (Or.inr hvp)
      exact ⟨u,w,hOut u hu hvu,hOut w hw hvw,huw,hvu,hvw⟩
  · exact hFresh v hvF

theorem odd_three_supports_omit_contradiction
    (G : SimpleGraph V) (A B : Finset V) (hAB : Disjoint A B)
    (hBase : CanOmit G B) (hF : Fails G)
    (hs : B.card + 2 = ((countSet G).card + 1) / 2)
    (x l : Fin 3 → V) (hx : Function.Injective x)
    (hxA : ∀ i, x i ∈ A) (hlA : ∀ i, l i ∉ A) (hlB : ∀ i, l i ∉ B)
    (hxl : ∀ i, G.Adj (x i) (l i))
    (hInt : ∀ i, ∃ u ∈ A, G.Adj (x i) u)
    (hReg : ∀ v ∈ B, ∀ i, G.Adj v (x i) → 3 ≤ ((cutNbrs G v) \ B).card)
    (hNo : ∀ v ∈ B, ∀ i j, i ≠ j → ¬(G.Adj v (x i) ∧ G.Adj v (x j))) : False := by
  have hOut (v : V) (hv : v ∈ A) : v ∉ B := fun h => disjoint_left.mp hAB hv h
  have hPair (i j : Fin 3) (hij : i ≠ j)
      (hi : ∃ u ∈ A, u ≠ x j ∧ G.Adj (x i) u)
      (hj : ∃ v ∈ A, v ≠ x i ∧ G.Adj (x j) v) : False := by
    obtain ⟨u,hu,huj,hai⟩ := hi
    obtain ⟨v,hv,hvi,haj⟩ := hj
    have hO : CanOmit G (B ∪ {x i,x j}) := by
      apply odd_omit_add_two_unblocked G B hBase
      · intro w hw ha
        exact ha.elim (hReg w hw i) (hReg w hw j)
      · exact fun w hw => hNo w hw i j hij
      · intro w hw
        have hL (k : Fin 3) : l k ∉ B ∪ {x i,x j} := by
          simp only [mem_union,mem_insert,mem_singleton,not_or]
          exact ⟨hlB k,fun e => hlA k (e ▸ hxA i),fun e => hlA k (e ▸ hxA j)⟩
        rcases (by simpa only [mem_insert, mem_singleton] using hw : w=x i ∨ w=x j) with rfl | rfl
        · refine ⟨l i,u,hL i,?_,fun e => hlA i (e ▸ hu),hxl i,hai⟩
          simp only [mem_union,mem_insert,mem_singleton,not_or]
          exact ⟨hOut u hu,Ne.symm hai.ne,huj⟩
        · refine ⟨l j,v,hL j,?_,fun e => hlA j (e ▸ hv),hxl j,haj⟩
          simp only [mem_union,mem_insert,mem_singleton,not_or]
          exact ⟨hOut v hv,hvi,Ne.symm haj.ne⟩
    have hD : Disjoint B ({x i,x j} : Finset V) := disjoint_left.mpr (by
      intro w hw h
      rcases (by simpa only [mem_insert,mem_singleton] using h : w = x i ∨ w = x j) with rfl | rfl
      · exact hOut (x i) (hxA i) hw
      · exact hOut (x j) (hxA j) hw)
    refine hF ⟨_,hO,?_⟩
    rw [card_union_of_disjoint hD]
    have hNe : x i ≠ x j := fun e => hij (hx e)
    simpa [hNe] using le_of_eq hs.symm
  have hClique (i j : Fin 3) (hij : i ≠ j) : G.Adj (x i) (x j) := by
    by_contra hn
    obtain ⟨u,hu,hai⟩ := hInt i
    obtain ⟨v,hv,haj⟩ := hInt j
    exact hPair i j hij
      ⟨u,hu,fun e => hn (e ▸ hai),hai⟩
      ⟨v,hv,fun e => hn (e ▸ haj.symm),haj⟩
  exact hPair 0 1 (by decide)
    ⟨x 2,hxA 2,fun h => (by decide : (2 : Fin 3) ≠ 1) (hx h),hClique 0 2 (by decide)⟩
    ⟨x 2,hxA 2,fun h => (by decide : (2 : Fin 3) ≠ 0) (hx h),hClique 1 2 (by decide)⟩

theorem odd_regular_add_one_failure
    (G : SimpleGraph V) (A : Finset V) (hBase : CanOmit G A) (hF : Fails G)
    (hs : A.card + 1 = ((countSet G).card + 1) / 2)
    {b u v : V} (hb : b ∉ A) (hu : u ∉ A) (hv : v ∉ A)
    (hub : u ≠ b) (hvb : v ≠ b) (huv : u ≠ v) (hbu : G.Adj b u) (hbv : G.Adj b v)
    (hReg : ∀ w ∈ A, G.Adj w b → 3 ≤ ((cutNbrs G w) \ A).card) : False := by
  let O := (A \ (∅ : Finset V)) ∪ insert b (∅ : Finset V)
  have hO : CanOmit G O := by
    apply odd_omit_add_single_with_marks G A ∅ ∅ b hBase
    · simp
    · simpa only [sdiff_empty] using hReg
    · intro w hw
      have he : w = b := by simpa using hw
      subst w
      exact ⟨u,v,by simp [hu,hub],by simp [hv,hvb],huv,hbu,hbv⟩
  refine hF ⟨O,hO,?_⟩
  change _ ≤ ((A \ (∅ : Finset V)) ∪ insert b ∅).card
  change _ ≤ ((A \ (∅ : Finset V)) ∪ ({b} : Finset V)).card
  rw [sdiff_empty,card_union_of_disjoint (by simpa using hb),card_singleton,hs]

theorem odd_single_split_retain_failure
    (G : SimpleGraph V) (A : Finset V) (hBase : CanOmit G A) (hF : Fails G)
    (hs : A.card + 1 = ((countSet G).card + 1) / 2)
    {x y l b v : V} (hx : x ∈ A) (hy : y ∉ A) (hl : l ∉ A) (hb : b ∉ A)
    (hv : v ∉ A) (hby : b ≠ y) (hbl : b ≠ l) (hyl : y ≠ l)
    (hvb : v ≠ b) (hvl : v ≠ l) (hL : cutNbrs G l = {x,y})
    (hbX : G.Adj b x) (hbV : G.Adj b v)
    (hReg : ∀ w ∈ A, G.Adj w b → 3 ≤ ((cutNbrs G w) \ A).card) : False := by
  let O := (A \ {x}) ∪ {b,l}
  have hxb : x ≠ b := fun e => hb (e ▸ hx)
  have hxl : x ≠ l := fun e => hl (e ▸ hx)
  have hX : x ∉ O := by simp [O,hxb,hxl]
  have hY : y ∉ O := by simp [O,hy,hby.symm,hyl]
  have hV : v ∉ O := by simp [O,hv,hvb,hvl]
  have hO : CanOmit G O := by
    apply odd_omit_add_single_with_marks G A {l} {x} b hBase
    · intro w hw p hp had
      have he : p = l := mem_singleton.mp hp
      subst p
      have hc := mem_cutNbrs.mpr had.symm
      rw [hL,mem_insert,mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact (mem_sdiff.mp hw).2 (mem_singleton_self _)
      · exact hy (mem_sdiff.mp hw).1
    · exact fun w hw => hReg w (mem_sdiff.mp hw).1
    · intro w hw
      rcases (by simpa only [mem_insert,mem_singleton] using hw : w=b ∨ w=l) with rfl | rfl
      · exact ⟨x,v,hX,hV,fun e=>hv (e ▸ hx),hbX,hbV⟩
      · exact ⟨x,y,hX,hY,fun e=>hy (e ▸ hx),
          mem_cutNbrs.mp (by simp [hL]),mem_cutNbrs.mp (by simp [hL])⟩
  have hD : Disjoint (A \ {x}) ({b,l} : Finset V) := disjoint_left.mpr (by
    intro w hw h
    rcases (by simpa only [mem_insert,mem_singleton] using h : w=b ∨ w=l) with rfl | rfl
    · exact hb (mem_sdiff.mp hw).1
    · exact hl (mem_sdiff.mp hw).1)
  have hC : O.card = A.card - 1 + 2 := by
    change ((A \ {x}) ∪ {b,l}).card = _
    rw [card_union_of_disjoint hD, card_sdiff_of_subset (singleton_subset_iff.mpr hx)]
    simp [hbl]
  have hA := card_pos.mpr ⟨x,hx⟩
  exact hF ⟨O,hO,by omega⟩

theorem odd_split_supports_no_A_fragile
    (G : SimpleGraph V) (A B : Finset V) (hAB : Disjoint A B)
    (hA : CanOmit G A) (hB : CanOmit G B) (hF : Fails G)
    (hAs : A.card + 1 = ((countSet G).card + 1) / 2)
    (hBs : B.card + 2 = ((countSet G).card + 1) / 2)
    (x y l : Fin 3 → V) (hx : Function.Injective x) (hy : Function.Injective y)
    (hl : Function.Injective l)
    (hxA : ∀ i, x i ∈ A) (hyB : ∀ i, y i ∈ B)
    (hlA : ∀ i, l i ∉ A) (hlB : ∀ i, l i ∉ B)
    (hL : ∀ i, cutNbrs G (l i) = {x i,y i})
    (hCount : ∀ i, 2 ≤ triangleCount G (x i))
    (hLow : ∀ (i : Fin 3) (v : V), v ∉ A → v ∉ B → G.Adj (x i) v →
      v = l i ∨ (cutNbrs G v).card ≤ 1)
    (hRegA : ∀ v ∈ A, 3 ≤ ((cutNbrs G v) \ A).card)
    (hDegB : ∀ v ∈ B, 3 ≤ (cutNbrs G v).card) : False := by
  have hBA (b : V) (hb : b ∈ B) : b ∉ A := fun h => disjoint_left.mp hAB h hb
  have hNL (b : V) (hb : b ∈ B) (i : Fin 3) : b ≠ l i :=
    fun e => hlB i (e ▸ hb)
  have hReg (b : V) : ∀ v ∈ A, G.Adj v b → 3 ≤ ((cutNbrs G v) \ A).card :=
    fun v hv _ => hRegA v hv
  have hYl (i : Fin 3) : G.Adj (y i) (l i) :=
    (mem_cutNbrs.mp (by simp [hL i])).symm
  have hXl (i : Fin 3) : G.Adj (x i) (l i) :=
    (mem_cutNbrs.mp (by simp [hL i])).symm
  have hNoOther (i j : Fin 3) (hij : i ≠ j) (h : G.Adj (y j) (x i)) : False :=
    odd_single_split_retain_failure G A hA hF hAs (hxA i) (hBA _ (hyB i)) (hlA i)
      (hBA _ (hyB j)) (hlA j) (fun e => hij (hy e.symm))
      (hNL _ (hyB j) i) (hNL _ (hyB i) i) (hNL _ (hyB j) j).symm
      (fun e => hij (hl e.symm)) (hL i) h (hYl j) (hReg _)
  have hIso (i : Fin 3) (b v : V) (hb : b ∈ B) (hv : v ∈ B)
      (hbx : G.Adj b (x i)) (hbv : G.Adj b v) : False := by
    by_cases hby : b = y i
    · subst b
      exact odd_regular_add_one_failure G A hA hF hAs (hBA _ hb) (hBA _ hv) (hlA i)
        hbv.ne.symm (hNL _ hb i).symm (hNL _ hv i) hbv (hYl i) (hReg _)
    · exact odd_single_split_retain_failure G A hA hF hAs (hxA i) (hBA _ (hyB i))
        (hlA i) (hBA _ hb) (hBA _ hv) hby (hNL _ hb i) (hNL _ (hyB i) i)
        hbv.ne.symm (hNL _ hv i) (hL i) hbx hbv (hReg _)
  have hRegB (b : V) (hb : b ∈ B) (i : Fin 3) (hbx : G.Adj b (x i)) :
      3 ≤ ((cutNbrs G b) \ B).card := by
    apply (hDegB b hb).trans (card_le_card ?_)
    intro v hv
    exact mem_sdiff.mpr ⟨hv,fun hvB => hIso i b v hb hvB hbx (mem_cutNbrs.mp hv)⟩
  have hNo (b : V) (hb : b ∈ B) (i j : Fin 3) (hij : i ≠ j)
      (h : G.Adj b (x i) ∧ G.Adj b (x j)) : False := by
    by_cases hbi : b = y i
    · exact hNoOther j i hij.symm (hbi ▸ h.2)
    by_cases hbj : b = y j
    · exact hNoOther i j hij (hbj ▸ h.1)
    have hyi : y i ∉ ({b,l i,l j} : Finset V) := by
      simp [Ne.symm hbi,hNL _ (hyB i) i,hNL _ (hyB i) j]
    have hyj : y j ∉ ({b,l i,l j} : Finset V) := by
      simp [Ne.symm hbj,hNL _ (hyB j) i,hNL _ (hyB j) j]
    exact odd_split_supports_no_common_regular G A hA hF hAs (hxA i) (hxA j)
      (fun e => hij (hx e)) (hBA _ (hyB i)) (hBA _ (hyB j)) (hlA i) (hlA j)
      (fun e => hij (hl e)) (hBA _ hb) (hNL _ hb i) (hNL _ hb j) hyi hyj
      (hL i) (hL j) h.1 h.2 (hReg _)
  have hInt (i : Fin 3) : ∃ u ∈ A, G.Adj (x i) u := by
    by_contra hn
    have hSub : incidentPairImage G (x i) ⊆ ({({l i,y i} : Finset V)} : Finset (Finset V)) := by
      intro P hp
      obtain ⟨T,hT,hTP⟩ := mem_image.mp hp
      have hcl := mem_triangleFamily.mp hT
      have hPcard := (mem_powersetCard.mp (incidentPairImage_sub G (x i) hp)).2
      obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1 < P.card)
      have hP : P = {a,b} := by
        symm
        apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
        simp [hab,hPcard]
      have haT := mem_erase.mp (hTP.symm ▸ ha)
      have hbT := mem_erase.mp (hTP.symm ▸ hb)
      have hxa := hcl.1.isClique hcl.2 haT.2 haT.1.symm
      have hxb := hcl.1.isClique hcl.2 hbT.2 hbT.1.symm
      have habA := hcl.1.isClique haT.2 hbT.2 hab
      have haA : a ∉ A := fun h => hn ⟨a,h,hxa⟩
      have hbA : b ∉ A := fun h => hn ⟨b,h,hxb⟩
      have haC : 1 < (cutNbrs G a).card :=
        one_lt_card.mpr ⟨x i,mem_cutNbrs.mpr hxa.symm,b,mem_cutNbrs.mpr habA,hbT.1.symm⟩
      have hbC : 1 < (cutNbrs G b).card :=
        one_lt_card.mpr ⟨x i,mem_cutNbrs.mpr hxb.symm,a,mem_cutNbrs.mpr habA.symm,haT.1.symm⟩
      by_cases haB : a ∈ B
      · have hbB : b ∉ B := fun hbB => hIso i a b haB hbB hxa.symm habA
        have hbl : b = l i := (hLow i b hbA hbB hxb).resolve_right (by omega)
        have hacy := mem_cutNbrs.mpr habA.symm
        rw [hbl,hL i,mem_insert,mem_singleton] at hacy
        have hay := hacy.resolve_left haT.1
        simp [hP,hay,hbl,Finset.pair_comm]
      · have hal : a = l i := (hLow i a haA haB hxa).resolve_right (by omega)
        have hbcy := mem_cutNbrs.mpr habA
        rw [hal,hL i,mem_insert,mem_singleton] at hbcy
        have hby := hbcy.resolve_left hbT.1
        simp [hP,hal,hby]
    have hLe := card_le_card hSub
    rw [incidentPairImage_card,card_singleton] at hLe
    exact (Nat.not_succ_le_self 1) ((hCount i).trans hLe)
  exact odd_three_supports_omit_contradiction G A B hAB hB hF hBs x l hx hxA hlA hlB
    hXl hInt hRegB hNo

private theorem odd_fragile_zero_partition (G : SimpleGraph V) (hShape : CanonicalShape G)
    (hZero : 0 ∈ countSet G) :
    ∃ z w : V, cutNbrs G z = {w} ∧ w ∈ highVertices G ∧
      (highVertices G).card + (lowTwo G).card + 1 = Fintype.card V ∧
      (∀ v, v ∈ highVertices G ∨ v ∈ lowTwo G ∨ v = z) := by
  classical
  rcases hShape with ⟨_,hp⟩ | ⟨z,w,hz,hw,hzw,_,hUniq,hNbr⟩
  · obtain ⟨v,_,hv⟩ := mem_image.mp hZero
    have := hp v
    omega
  obtain ⟨hzL,hwH⟩ := canonical_leaf_support G hz hw hzw hNbr
  have hZ : cutNbrs G z={w} := by ext v; rw [mem_cutNbrs,mem_singleton,hNbr]
  have hzNotTwo : z ∉ lowTwo G := by rw [mem_lowTwo,hZ,card_singleton]; decide
  have hCover (x : V) : x ∈ highVertices G ∨ x ∈ lowTwo G ∨ x=z := by
    by_cases hxZ : triangleCount G x=0
    · exact Or.inr (Or.inr (hUniq x hxZ))
    · have hDeg := pos_triangle_degree_ge_two G x (Nat.pos_of_ne_zero hxZ)
      by_cases hxH : x∈highVertices G
      · exact Or.inl hxH
      · have hNo : ¬3≤(cutNbrs G x).card := by simpa only [mem_highVertices] using hxH
        exact Or.inr (Or.inl (mem_lowTwo.mpr (by omega)))
  have hUnion : highVertices G ∪ lowTwo G ∪ {z} = univ := by
    apply eq_univ_of_forall
    intro v
    rcases hCover v with h|h|h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ (mem_singleton.mpr h)
  have hDis1 : Disjoint (highVertices G) (lowTwo G) := Finset.disjoint_left.mpr (by
    intro v hV hL
    have h1 := mem_highVertices.mp hV
    have h2 := mem_lowTwo.mp hL
    omega)
  have hDis2 : Disjoint (highVertices G ∪ lowTwo G) ({z}:Finset V) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxS
    rw [mem_singleton.mp hxS] at hx
    exact (mem_union.mp hx).elim hzL hzNotTwo
  have hC := congrArg Finset.card hUnion
  rw [card_union_of_disjoint hDis2,card_union_of_disjoint hDis1,card_singleton,card_univ] at hC
  exact ⟨z,w,hZ,hwH,hC,hCover⟩

theorem odd_order33_t31_h29_disjoint_split_forces_large_fragile
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 31)
    (hh : (highVertices G).card = 29)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hLarge : (highSide G c q).card = 15)
    (x y l : Fin 3 → V) (hx : Function.Injective x) (hy : Function.Injective y)
    (hl : Function.Injective l)
    (hxSide : ∀ i, x i ∈ highSide G c q) (hySide : ∀ i, y i ∈ highSide G c (!q))
    (hL : ∀ i, cutNbrs G (l i) = {x i,y i}) :
    ∃ v ∈ highSide G c q, ((cutNbrs G v) \ (highSide G c q)).card = 2 := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  have hAB : Disjoint A B := highSides_disjoint G c q
  have hABun : A ∪ B = highVertices G := highSides_union G c q
  have hBoth := congrArg Finset.card hABun
  rw [card_union_of_disjoint hAB] at hBoth
  have hAl : A.card = 15 := hLarge
  have hBl : B.card = 14 := by omega
  have hA : CanOmit G A := highSide_omit G c hMax q
  have hB : CanOmit G B := highSide_omit G c hMax (!q)
  have hAs : A.card+1 = ((countSet G).card+1)/2 := by omega
  have hBs : B.card+2 = ((countSet G).card+1)/2 := by omega
  obtain ⟨hZero,hCounts,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hLowCard,hCover⟩ := odd_fragile_zero_partition G hShape hZero
  have hLowSize : (lowTwo G).card = 3 := by omega
  have hne (i : Fin 3) : x i ≠ y i := fun e =>
    disjoint_left.mp hAB (e ▸ (hxSide i : x i ∈ A)) (hySide i)
  have hL2 (i : Fin 3) : l i ∈ lowTwo G := by
    rw [mem_lowTwo,hL i]
    simp [hne i]
  have hAllL : (univ.image l) = lowTwo G := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact hL2 i
    · rw [card_image_of_injective _ hl,card_univ,hLowSize]
      decide
  have hlNegH (i : Fin 3) : l i ∉ highVertices G := by
    intro h
    have hh2 := mem_highVertices.mp h
    have hh1 := mem_lowTwo.mp (hL2 i)
    omega
  have hlA (i : Fin 3) : l i ∉ A := fun h => hlNegH i (highSide_mem.mp h).1
  have hlB (i : Fin 3) : l i ∉ B := fun h => hlNegH i (highSide_mem.mp h).1
  have hLo (i : Fin 3) (v : V) (hvA : v ∉ A) (hvB : v ∉ B) (had : G.Adj (x i) v) :
      v = l i ∨ (cutNbrs G v).card ≤ 1 := by
    rcases hCover v with hH | hLw | rfl
    · rw [← hABun,mem_union] at hH
      exact (hH.elim hvA hvB).elim
    · rw [← hAllL] at hLw
      obtain ⟨j,_,rfl⟩ := mem_image.mp hLw
      have hm := mem_cutNbrs.mpr had.symm
      rw [hL j,mem_insert,mem_singleton] at hm
      rcases hm with hm | hm
      · exact Or.inl (congrArg l (hx hm).symm)
      · exact (disjoint_left.mp hAB (hm ▸ (hxSide i : x i ∈ A)) (hySide j)).elim
    · exact Or.inr (by rw [hZ,card_singleton])
  have hAtLeast (v : V) (hv : v ∈ A) : 2 ≤ ((cutNbrs G v) \ A).card := by
    obtain ⟨u,w,hu,hw,huw,hvu,hvw⟩ := hA v hv
    exact one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvu,hu⟩,
      w,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvw,hw⟩,huw⟩
  by_contra hnF
  have hR (v : V) (hv : v∈A) : 3 ≤ ((cutNbrs G v) \ A).card := by
    have hne : ((cutNbrs G v) \ A).card ≠ 2 := fun e => hnF ⟨v,hv,e⟩
    have hh := hAtLeast v hv
    omega
  exact odd_split_supports_no_A_fragile G A B hAB hA hB hF hAs hBs x y l
    hx hy hl hxSide hySide hlA hlB hL
    (fun i => hCounts (x i) (highSide_mem.mp (hxSide i)).1) hLo hR
    (fun v hv => mem_highVertices.mp (highSide_mem.mp hv).1)

#print axioms odd_order33_t31_h29_disjoint_split_forces_large_fragile
#print axioms odd_split_supports_no_A_fragile
#print axioms odd_regular_add_one_failure
#print axioms odd_single_split_retain_failure
#print axioms odd_three_supports_omit_contradiction
#print axioms odd_omit_add_two_unblocked
#print axioms odd_omit_add_single_with_marks
#print axioms odd_split_supports_no_common_regular
end Wowii384b.Kernel
