import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise
/-
SPDX-License-Identifier: MIT

CN(7,2) normal play: excluding all zero-making openings from an equal-height
position. This is not a classification, nor a solution of equal-height play.
See Beideman, Bowen and Müyesser, Integers 20 (2020), G4, Lemma 7 for a prior
stronger stabilization bound for the auxiliary three-pile Path Nim component.
The source below proves the needed criterion directly from the mex recurrence.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega

namespace NimSeven

def move3 (x y z x' y' z' : ℕ) : Prop :=
  x' ≤ x ∧ y' ≤ y ∧ z' ≤ z ∧
    (x' = x ∨ z' = z) ∧ x' + y' + z' < x+y+z

structure Game3 (g : ℕ → ℕ → ℕ → ℕ) : Prop where
  lt_of_hit : ∀ {x y z a b c}, move3 x y z a b c → g a b c ≠ g x y z
  hit_of_lt : ∀ {x y z n}, n < g x y z → ∃ a b c, move3 x y z a b c ∧ g a b c = n

theorem game3_upper {g} (hh : Game3 g) (x y z : ℕ) : g x y z ≤ x+y+z := by
  generalize h : x+y+z = n
  induction n using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    by_contra! H
    obtain ⟨a,b,c,hm,hg⟩ := hh.hit_of_lt H
    have this := hm.2.2.2.2
    have := ih (a+b+c) (by omega) a b c rfl
    omega

theorem game3_symmetric {g} (hh : Game3 g) (x y z : ℕ) : g x y z = g z y x := by
  generalize h : x+y+z = n
  induction n using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    by_contra ne
    have aux (x y z : ℕ) (he : x+y+z = n) (hl : g x y z < g z y x) : False := by
      obtain ⟨c,b,a,hm,hg⟩ := hh.hit_of_lt hl
      obtain ⟨hc,hb,ha,heq,hs⟩ := hm
      have hm' : move3 x y z a b c := ⟨ha,hb,hc,heq.symm,by omega⟩
      have hsmall : a+b+c < n := by omega
      exact hh.lt_of_hit hm' ((ih _ hsmall _ _ _ rfl).trans hg)
    rcases lt_or_gt_of_ne ne with hl|hl
    · exact aux _ _ _ h hl
    · exact aux _ _ _ (by omega) hl

theorem game3_edge {g} (hh : Game3 g) (x y : ℕ) : g x y 0 = x+y := by
  apply le_antisymm
  · simpa using game3_upper hh x y 0
  · generalize he : x+y = n
    induction n using Nat.strong_induction_on generalizing x y with
    | h n ih =>
      by_contra! hl
      let a := min x (g x y 0)
      let b := g x y 0 - a
      have hxy : a+b = g x y 0 := by have : a ≤ g x y 0 := min_le_right _ _; omega
      have ha : a ≤ x := min_le_left _ _
      have hb : b ≤ y := by dsimp [b,a]; omega
      have hmove : move3 x y 0 a b 0 := ⟨ha,hb,le_rfl,Or.inr rfl,by omega⟩
      have eq := le_antisymm (by simpa using game3_upper hh a b 0)
        (ih (a+b) (by omega) a b rfl)
      exact hh.lt_of_hit hmove (eq.trans hxy)

/-- The center need only dominate the smaller end for saturation of the SG upper bound. -/
theorem game3_saturation {g} (hh : Game3 g) (x y z : ℕ)
    (hxy : x ≤ y) (hxz : x ≤ z) : g x y z = x+y+z := by
  apply le_antisymm (game3_upper hh x y z)
  generalize he : x+y+z = n
  induction n using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    by_contra! hl
    let h := g x y z
    have hn : h < n := hl
    by_cases hsmall : h < x
    · let f : Fin (h+2) → ℕ := fun r => g x r.val x
      have hfi : Function.Injective f := by
        intro a b hd
        by_contra hn
        have aux (a b : Fin (h+2)) (hab : a.val < b.val) (heq : f a = f b) : False := by
          have hm : move3 x b.val x x a.val x := ⟨le_rfl,hab.le,le_rfl,Or.inl rfl,by omega⟩
          exact hh.lt_of_hit hm heq
        have hv : a.val ≠ b.val := fun hh => hn (Fin.ext hh)
        rcases lt_or_gt_of_ne hv with hab | hab
        · exact aux _ _ hab hd
        · exact aux _ _ hab hd.symm
      have hex : ∃ r : Fin (h+2), h < f r := by
        by_contra! hAll
        let ff : Fin (h+2) → Fin (h+1) := fun r => ⟨f r, by have := hAll r; omega⟩
        have hinj : Function.Injective ff := fun a b heq => hfi (congrArg Fin.val heq)
        have hc := Fintype.card_le_of_injective ff hinj
        simp at hc
      obtain ⟨r,hr⟩ := hex
      obtain ⟨a,b,c,hm,hg⟩ := hh.hit_of_lt hr
      obtain ⟨ha,hb,hc,heq,hs⟩ := hm
      have hry : r.val ≤ y := by have := r.isLt; omega
      rcases heq with hax | hcx
      · subst a
        exact hh.lt_of_hit
          (show move3 x y z x b c from ⟨le_rfl,by omega,by omega,Or.inl rfl,by omega⟩) hg
      · subst c
        exact hh.lt_of_hit
          (show move3 x y z x b a from ⟨le_rfl,by omega,by omega,Or.inl rfl,by omega⟩)
          ((game3_symmetric hh _ _ _).trans hg)
    · by_cases hhigh : x+y < h
      · let c := h - (x+y)
        have hc : c < z := by omega
        have hm : move3 x y z x y c := ⟨le_rfl,le_rfl,hc.le,Or.inl rfl,by omega⟩
        have ht : x+y+c < n := by omega
        have heq : g x y c = x+y+c := by
          rcases le_total x c with hxc | hcx
          · exact le_antisymm (game3_upper hh x y c) (ih _ ht x y c hxy hxc rfl)
          · rw [game3_symmetric hh x y c]
            have hcy : c ≤ y := le_trans hcx hxy
            have hl' := ih (c+y+x) (by omega) c y x hcy hcx rfl
            have hu := game3_upper hh c y x
            omega
        exact hh.lt_of_hit hm (heq.trans (by omega))
      · let b := h-x
        have hb : b ≤ y := by omega
        have hm : move3 x y z x b 0 := ⟨le_rfl,hb,Nat.zero_le _,Or.inl rfl,by omega⟩
        exact hh.lt_of_hit hm ((game3_edge hh x b).trans (by omega))

#print axioms game3_saturation
universe u
variable {A : Type u} (W : A → ℕ) (M : A → A → Prop)

open Classical in
noncomputable def sg : A → ℕ :=
  (measure W).wf.fix (C := fun _ => ℕ) fun a rec =>
    sInf { n | ¬ ∃ (b : A) (hb : W b < W a), M a b ∧ rec b hb = n }

theorem sg_eq (a : A) : sg W M a =
    sInf { n | ¬ ∃ b, W b < W a ∧ M a b ∧ sg W M b = n } := by
  conv_lhs => unfold sg; rw [WellFounded.fix_eq]
  congr 1
  ext n
  change (¬ ∃ (b : A) (_ : W b < W a), M a b ∧ sg W M b = n) ↔ _
  constructor
  · intro h ⟨b,hb,hm,he⟩
    exact h ⟨b,hb,hm,he⟩
  · intro h ⟨b,hb,hm,he⟩
    exact h ⟨b,hb,hm,he⟩

theorem sg_bound (a : A) : sg W M a ≤ W a := by
  induction a using (measure W).wf.induction with
  | h a ih =>
    rw [sg_eq]
    apply Nat.sInf_le
    rintro ⟨b,hb,_,he⟩
    have : sg W M b ≤ W b := ih b hb
    omega

theorem sg_miss (a : A) : ¬ ∃ b, W b < W a ∧ M a b ∧ sg W M b = sg W M a := by
  let S := { n | ¬ ∃ b, W b < W a ∧ M a b ∧ sg W M b = n }
  have hw : W a ∈ S := by
    rintro ⟨b,hb,_,he⟩
    have := sg_bound W M b
    omega
  have hs : sg W M a = sInf S := sg_eq W M a
  rw [hs]
  exact Nat.sInf_mem ⟨W a, hw⟩

theorem sg_hit (a : A) {n : ℕ} (hn : n < sg W M a) :
    ∃ b, W b < W a ∧ M a b ∧ sg W M b = n := by
  by_contra! nh
  have hh : n ∈ { k | ¬ ∃ b, W b < W a ∧ M a b ∧ sg W M b = k } :=
    fun ⟨b,hw,hm,he⟩ => nh b hw hm he
  have := Nat.sInf_le hh
  rw [sg_eq] at hn
  omega

abbrev Triple := ℕ × ℕ × ℕ

def wt3 (a : Triple) := a.1 + a.2.1 + a.2.2

def mv3 (a b : Triple) := move3 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2

noncomputable def sg3 (x y z : ℕ) := sg wt3 mv3 (x,y,z)

theorem sg3_game : Game3 sg3 := by
  constructor
  · intro x y z a b c hm hc
    exact sg_miss wt3 mv3 (x,y,z) ⟨(a,b,c),hm.2.2.2.2,hm,hc⟩
  · intro x y z n hn
    obtain ⟨⟨a,b,c⟩,_,hm,he⟩ := sg_hit wt3 mv3 (x,y,z) hn
    exact ⟨a,b,c,hm,he⟩

theorem sg3_sum (x y z : ℕ) (hh : min x z ≤ y) : sg3 x y z = x+y+z := by
  rcases le_total x z with hx|hz
  · exact game3_saturation sg3_game x y z (by rwa [min_eq_left hx] at hh) hx
  · rw [game3_symmetric sg3_game]
    have h := game3_saturation sg3_game z y x (by rwa [min_eq_right hz] at hh) hz
    omega

#print axioms sg3_sum

def moveSum {A B : Type*} (MA : A → A → Prop) (MB : B → B → Prop)
    (x y : A × B) : Prop :=
  (MA x.1 y.1 ∧ x.2 = y.2) ∨ (MB x.2 y.2 ∧ x.1 = y.1)

def sumWeight {A B : Type*} (WA : A → ℕ) (WB : B → ℕ) (x : A × B) :=
  WA x.1 + WB x.2

theorem equal_sg_sum {A B : Type*} (WA : A → ℕ) (WB : B → ℕ)
    (MA : A → A → Prop) (MB : B → B → Prop) (a : A) (b : B)
    (he : sg WA MA a = sg WB MB b) :
    sg (sumWeight WA WB) (moveSum MA MB) (a,b) = 0 := by
  generalize hwgt : WA a + WB b = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_contra h
    have hp : 0 < sg (sumWeight WA WB) (moveSum MA MB) (a,b) := by omega
    obtain ⟨⟨a',b'⟩,hw,hm,he'⟩ := sg_hit _ _ _ hp
    change WA a' + WB b' < WA a + WB b at hw
    have hne : sg WA MA a' ≠ sg WB MB b' := by
      rcases hm with ⟨ha,hb⟩ | ⟨hb,ha⟩
      · change b = b' at hb
        subst b'
        intro ee
        exact sg_miss WA MA a ⟨a',by omega,ha,ee.trans he.symm⟩
      · change a = a' at ha
        subst a'
        intro ee
        exact sg_miss WB MB b ⟨b',by omega,hb,ee.symm.trans he⟩
    rcases lt_or_gt_of_ne hne with gh | gh
    · obtain ⟨c,hcW,hcM,hc⟩ := sg_hit WB MB b' gh
      have hcN : WA a' + WB c < n := by omega
      have hcZ := ih _ hcN a' c hc.symm rfl
      exact sg_miss _ _ (a',b') ⟨(a',c), by dsimp [sumWeight]; omega,
        Or.inr ⟨hcM,rfl⟩, hcZ.trans he'.symm⟩
    · obtain ⟨c,hcW,hcM,hc⟩ := sg_hit WA MA a' gh
      have hcN : WA c + WB b' < n := by omega
      have hcZ := ih _ hcN c b' hc rfl
      exact sg_miss _ _ (a',b') ⟨(c,b'), by dsimp [sumWeight]; omega,
        Or.inl ⟨hcM,rfl⟩, hcZ.trans he'.symm⟩

#print axioms equal_sg_sum

theorem sg_relate {A B : Type*} (WA : A → ℕ) (WB : B → ℕ)
    (MA : A → A → Prop) (MB : B → B → Prop) (R : A → B → Prop)
    (hrank : ∀ {a b}, R a b → WA a = WB b)
    (hright : ∀ {a b b'}, R a b → WB b' < WB b → MB b b' → ∃ a', R a' b' ∧ MA a a')
    (hleft : ∀ {a b a'}, R a b → WA a' < WA a → MA a a' → ∃ b', R a' b' ∧ MB b b')
    {a : A} {b : B} (hR : R a b) : sg WA MA a = sg WB MB b := by
  generalize hw : WA a = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · obtain ⟨b',hbW,hbM,hbG⟩ := sg_hit WB MB b h
      obtain ⟨a',heR,heM⟩ := hright hR hbW hbM
      have heW : WA a' < WA a := by rw [hrank heR, hrank hR]; exact hbW
      exact sg_miss WA MA a ⟨a',heW,heM,(ih _ (by omega) heR rfl).trans hbG⟩
    · obtain ⟨a',haW,haM,haG⟩ := sg_hit WA MA a h
      obtain ⟨b',heR,heM⟩ := hleft hR haW haM
      have heW : WB b' < WB b := by rw [← hrank heR, ← hrank hR]; exact haW
      exact sg_miss WB MB b ⟨b',heW,heM,(ih _ (by omega) heR rfl).symm.trans haG⟩

#print axioms sg_relate

abbrev Seven := Fin 7 → ℕ

def state7 (a b c d e f g : ℕ) : Seven := ![a,b,c,d,e,f,g]

def weight7 (a : Seven) : ℕ := a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6

def move7 (a b : Seven) : Prop :=
  (∀ j, b j ≤ a j) ∧ weight7 b < weight7 a ∧
    ∃ i : Fin 7, ∀ j, j ≠ i → j ≠ i+1 → a j = b j

def split7 (a : Seven) : Triple × Triple :=
  ((a 1,a 2,a 3),(a 5,a 6,0))

def join7 (x : Triple × Triple) : Seven :=
  state7 0 x.1.1 x.1.2.1 x.1.2.2 0 x.2.1 x.2.2.1

def canon7 (a : Seven) (q : Triple × Triple) : Prop := a = join7 q ∧ q.2.2.2 = 0

theorem join7_weight (x : Triple × Triple) (hx : x.2.2.2 = 0) :
    weight7 (join7 x) = sumWeight wt3 wt3 x := by
  rcases x with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  change f = 0 at hx
  subst f
  change 0+a+b+c+0+d+e = (a+b+c)+(d+e+0)
  omega

theorem move7_zero (a b : Seven) (h : move7 a b) {i} (ha : a i = 0) : b i = 0 := by
  have := h.1 i
  omega

theorem zero_repack (a : Seven) (ha : a 0 = 0) (hb : a 4 = 0) :
    a = join7 (split7 a) := by
  funext i
  fin_cases i
  · exact ha
  · rfl
  · rfl
  · rfl
  · exact hb
  · rfl
  · rfl

theorem join7_moves (x y : Triple × Triple) (hx : x.2.2.2 = 0) (hy : y.2.2.2 = 0) :
    move7 (join7 x) (join7 y) ↔ moveSum mv3 mv3 x y := by
  rcases x with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  rcases y with ⟨⟨a',b',c'⟩,⟨d',e',f'⟩⟩
  change f = 0 at hx
  change f' = 0 at hy
  subst f
  subst f'
  simp only [moveSum, mv3, move3, Prod.mk.injEq]
  change move7 (state7 0 a b c 0 d e) (state7 0 a' b' c' 0 d' e') ↔ _
  constructor
  · rintro ⟨hle,hw,i,hm⟩
    change 0+a'+b'+c'+0+d'+e' < 0+a+b+c+0+d+e at hw
    have hA : a' ≤ a := hle 1
    have hB : b' ≤ b := hle 2
    have hC : c' ≤ c := hle 3
    have hD : d' ≤ d := hle 5
    have hE : e' ≤ e := hle 6
    have leftCase (hx : a' = a ∨ c' = c) (hd : d = d') (he : e = e') :
        (a' ≤ a ∧ b' ≤ b ∧ c' ≤ c ∧ (a' = a ∨ c' = c) ∧
          a'+b'+c'<a+b+c) ∧ d=d' ∧ e=e' ∧ True :=
      ⟨⟨hA,hB,hC,hx,by omega⟩,hd,he,trivial⟩
    have rightCase (ha : a = a') (hb : b = b') (hc : c = c') :
        (d' ≤ d ∧ e' ≤ e ∧ 0 ≤ 0 ∧ (d' = d ∨ True) ∧
           d'+e'+0<d+e+0) ∧ a=a' ∧ b=b' ∧ c=c' :=
      ⟨⟨hD,hE,le_rfl,Or.inr trivial,by omega⟩,ha,hb,hc⟩
    fin_cases i
    · exact Or.inl (leftCase (Or.inr (hm 3 (by decide) (by decide)).symm) (hm 5 (by decide) (by decide)) (hm 6 (by decide) (by decide)))
    · exact Or.inl (leftCase (Or.inr (hm 3 (by decide) (by decide)).symm) (hm 5 (by decide) (by decide)) (hm 6 (by decide) (by decide)))
    · exact Or.inl (leftCase (Or.inl (hm 1 (by decide) (by decide)).symm) (hm 5 (by decide) (by decide)) (hm 6 (by decide) (by decide)))
    · exact Or.inl (leftCase (Or.inl (hm 1 (by decide) (by decide)).symm) (hm 5 (by decide) (by decide)) (hm 6 (by decide) (by decide)))
    · exact Or.inr (rightCase (hm 1 (by decide) (by decide)) (hm 2 (by decide) (by decide)) (hm 3 (by decide) (by decide)))
    · exact Or.inr (rightCase (hm 1 (by decide) (by decide)) (hm 2 (by decide) (by decide)) (hm 3 (by decide) (by decide)))
    · exact Or.inr (rightCase (hm 1 (by decide) (by decide)) (hm 2 (by decide) (by decide)) (hm 3 (by decide) (by decide)))
  · intro h
    have aux (i : Fin 7) (hm : ∀ j, j ≠ i → j ≠ i+1 →
        state7 0 a b c 0 d e j = state7 0 a' b' c' 0 d' e' j)
        (hA : a' ≤ a) (hB : b' ≤ b) (hC : c' ≤ c) (hD : d' ≤ d) (hE : e' ≤ e)
        (hs : a'+b'+c'+d'+e' < a+b+c+d+e) :
        move7 (state7 0 a b c 0 d e) (state7 0 a' b' c' 0 d' e') := by
      refine ⟨?_,?_,i,hm⟩
      · intro j
        fin_cases j
        all_goals first | exact le_rfl | assumption
      · change 0+a'+b'+c'+0+d'+e' < 0+a+b+c+0+d+e
        omega
    rcases h with ⟨⟨hA,hB,hC,hm,hs⟩,hD,hE,_⟩ | ⟨⟨hD,hE,_,_,hs⟩,hA,hB,hC⟩
    · rcases hm with hm | hm
      · refine aux 2 ?_ hA hB hC (by omega) (by omega) (by omega)
        intro j hj hk
        fin_cases j
        all_goals first | rfl | exact hm.symm | exact hD | exact hE | exact (hj (by decide)).elim | exact (hk (by decide)).elim
      · refine aux 1 ?_ hA hB hC (by omega) (by omega) (by omega)
        intro j hj hk
        fin_cases j
        all_goals first | rfl | exact hm.symm | exact hD | exact hE | exact (hj (by decide)).elim | exact (hk (by decide)).elim
    · refine aux 5 ?_ (by omega) (by omega) (by omega) hD hE (by omega)
      intro j hj hk
      fin_cases j
      all_goals first | rfl | exact hA | exact hB | exact hC | exact (hj (by decide)).elim | exact (hk (by decide)).elim

theorem split_sg7 (a : Seven) (ha : a 0 = 0) (hb : a 4 = 0) :
    sg weight7 move7 a = sg (sumWeight wt3 wt3) (moveSum mv3 mv3) (split7 a) := by
  apply sg_relate _ _ _ _ canon7
  · rintro x q ⟨rfl,hq⟩
    exact join7_weight q hq
  · rintro x q q' ⟨rfl,hq⟩ _ hm
    have hy : q'.2.2.2 = 0 := by
      rcases hm with ⟨_,h2⟩ | ⟨hh,_⟩
      · rw [← h2, hq]
      · have this := hh.2.2.1
        omega
    exact ⟨join7 q',⟨rfl,hy⟩,(join7_moves q q' hq hy).mpr hm⟩
  · rintro x q x' ⟨rfl,hq⟩ _ hm
    have hz : x' 0 = 0 := move7_zero _ _ hm rfl
    have hz4 : x' 4 = 0 := move7_zero _ _ hm rfl
    have hp := zero_repack x' hz hz4
    use split7 x'
    refine ⟨⟨hp,rfl⟩, (join7_moves q (split7 x') hq rfl).mp ?_⟩
    rw [← hp]
    exact hm
  · exact ⟨zero_repack a ha hb,rfl⟩

/-- Response to any opening that emptied column 0, up to cycle symmetry. -/
theorem empty_first_move_reply (t b : ℕ) (ht : 0 < t) (hb : b ≤ t) :
    let opening := state7 0 b t t t t t
    let reply := state7 0 b t (t-b) 0 t t
    move7 opening reply ∧ sg weight7 move7 reply = 0 := by
  dsimp
  constructor
  · refine ⟨?_,?_,3,?_⟩
    · intro j
      fin_cases j
      all_goals first | exact le_rfl | exact Nat.sub_le _ _ | exact Nat.zero_le _
    · change 0+b+t+(t-b)+0+t+t < 0+b+t+t+t+t+t
      omega
    · intro j hj hk
      fin_cases j
      all_goals first | rfl | exact (hj (by decide)).elim | exact (hk (by decide)).elim
  · rw [split_sg7 _ rfl rfl]
    apply equal_sg_sum
    change sg3 b t (t-b) = sg3 t t 0
    rw [sg3_sum b t (t-b) (le_trans (min_le_left _ _) hb),sg3_sum t t 0 (by simp)]
    omega

#print axioms empty_first_move_reply

theorem losing7_iff (a : Seven) :
    sg weight7 move7 a = 0 ↔ ¬ ∃ b, move7 a b ∧ sg weight7 move7 b = 0 := by
  constructor
  · rintro he ⟨b,hm,hb⟩
    exact sg_miss weight7 move7 a ⟨b,hm.2.1,hm,hb.trans he.symm⟩
  · intro hh
    by_contra hn
    have h0 : 0 < sg weight7 move7 a := by omega
    obtain ⟨b,_,hm,hb⟩ := sg_hit weight7 move7 a h0
    exact hh ⟨b,hm,hb⟩

theorem empty_first_move_is_winning (t b : ℕ) (ht : 0 < t) (hb : b ≤ t) :
    0 < sg weight7 move7 (state7 0 b t t t t t) := by
  obtain ⟨hm,hp⟩ := empty_first_move_reply t b ht hb
  by_contra! hn
  have he : sg weight7 move7 (state7 0 b t t t t t) = 0 := by omega
  exact (losing7_iff _).mp he ⟨_,hm,hp⟩

#print axioms empty_first_move_is_winning

/-- A region of one-zero seven-cycle positions admitting a winning split reply. -/
theorem one_zero_balanced_reply (b c d e f g : ℕ) (he : 0 < e)
    (hlo : b+c ≤ f+g) (hhi : f+g ≤ b+c+d)
    (hcenter : min b (f+g-(b+c)) ≤ c) :
    let a := state7 0 b c d e f g
    let a' := state7 0 b c (f+g-(b+c)) 0 f g
    move7 a a' ∧ sg weight7 move7 a' = 0 := by
  dsimp
  let k := f+g-(b+c)
  change move7 (state7 0 b c d e f g) (state7 0 b c k 0 f g) ∧ _
  have hk : k ≤ d := by omega
  constructor
  · refine ⟨?_,?_,3,?_⟩
    · intro j
      fin_cases j
      all_goals first | exact le_rfl | exact hk | exact Nat.zero_le _
    · change 0+b+c+k+0+f+g < 0+b+c+d+e+f+g
      omega
    · intro j hj hj'
      fin_cases j
      all_goals first | rfl | exact (hj (by decide)).elim | exact (hj' (by decide)).elim
  · rw [split_sg7 _ rfl rfl]
    apply equal_sg_sum
    change sg3 b c k = sg3 f g 0
    rw [sg3_sum b c k hcenter,sg3_sum f g 0 (by simp)]
    omega

#print axioms one_zero_balanced_reply

def rotate7 (r : Fin 7) (a : Seven) : Seven := fun i => a (i+r)

def reflect7 (a : Seven) : Seven := fun i => a (-i)

theorem rotate7_weight (r : Fin 7) (a : Seven) : weight7 (rotate7 r a) = weight7 a := by
  fin_cases r <;> dsimp [rotate7,weight7] <;> omega

theorem reflect7_weight (a : Seven) : weight7 (reflect7 a) = weight7 a := by
  change a 0 + a 6 + a 5 + a 4 + a 3 + a 2 + a 1 = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6
  omega

theorem rotate7_move {a b : Seven} (r : Fin 7) (h : move7 a b) :
    move7 (rotate7 r a) (rotate7 r b) := by
  obtain ⟨hL,hW,i,hM⟩ := h
  refine ⟨fun j => hL (j+r),by simpa only [rotate7_weight] using hW,i-r,?_⟩
  intro j hj hk
  apply hM
  · intro he
    apply hj
    rw [← he]
    abel
  · intro he
    apply hk
    rw [eq_sub_of_add_eq he]
    abel

theorem reflect7_move {a b : Seven} (h : move7 a b) :
    move7 (reflect7 a) (reflect7 b) := by
  obtain ⟨hL,hW,i,hM⟩ := h
  refine ⟨fun j => hL (-j),by simpa only [reflect7_weight] using hW,-i-1,?_⟩
  intro j hj hk
  apply hM
  · intro he
    apply hk
    rw [← he]
    abel
  · intro he
    apply hj
    have he' : i = -j-1 := by
      calc
        i = (i+1)-1 := by abel
        _ = -j-1 := by rw [he]
    rw [he']
    abel

theorem sg_symm7 (F G : Seven → Seven) (hi : Function.LeftInverse G F)
    (hi' : Function.RightInverse G F) (hW : ∀ a, weight7 (F a) = weight7 a)
    (hF : ∀ {a b}, move7 a b → move7 (F a) (F b))
    (hG : ∀ {a b}, move7 a b → move7 (G a) (G b)) (a : Seven) :
    sg weight7 move7 (F a) = sg weight7 move7 a := by
  apply sg_relate _ _ _ _ (fun b a => b = F a)
  · rintro _ x rfl
    exact hW x
  · rintro _ x z rfl _ hm
    exact ⟨F z,rfl,hF hm⟩
  · rintro _ x z rfl _ hm
    exact ⟨G z,(hi' z).symm,by simpa only [hi x] using hG hm⟩
  · rfl

theorem sg_rotate7 (r : Fin 7) (a : Seven) :
    sg weight7 move7 (rotate7 r a) = sg weight7 move7 a := by
  apply sg_symm7 (rotate7 r) (rotate7 (-r)) ?_ ?_ (rotate7_weight r)
    (fun h => rotate7_move r h) (fun h => rotate7_move (-r) h)
  all_goals
    intro b
    funext i
    simp only [rotate7]
    congr 1
    abel

theorem sg_reflect7 (a : Seven) : sg weight7 move7 (reflect7 a) = sg weight7 move7 a := by
  have hi : ∀ a, reflect7 (reflect7 a) = a := by
    intro b
    funext i
    simp only [reflect7, neg_neg]
  exact sg_symm7 reflect7 reflect7 hi hi reflect7_weight
    (fun h => reflect7_move h) (fun h => reflect7_move h) a

theorem empty_at_zero_opening (t : ℕ) (ht : 0 < t) (a : Seven)
    (hm : move7 (fun _ => t) a) (hz : a 0 = 0) : 0 < sg weight7 move7 a := by
  have normal (a : Seven) (hz : a 0 = 0) (h1 : a 1 ≤ t)
      (hh : ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → t = a j) :
      0 < sg weight7 move7 a := by
    have he : a = state7 0 (a 1) t t t t t := by
      funext i
      fin_cases i
      · exact hz
      · rfl
      all_goals exact (hh _ (by decide) (by decide)).symm
    rw [he]
    exact empty_first_move_is_winning t _ ht h1
  obtain ⟨hL,_,i,hM⟩ := hm
  have h : 0 = i ∨ 0 = i+1 := by
    by_contra! hh
    exact ht.ne' ((hM 0 hh.1 hh.2).trans hz)
  rcases h with h|h
  · subst i
    exact normal a hz (hL 1) (fun j hj hk => hM j hj (by simpa using hk))
  · have hI : i = -1 := by
      have ep : i+1 = (-1 : Fin 7)+1 := by simpa using h.symm
      exact add_right_cancel ep
    have hf : reflect7 a 0 = 0 := by simpa [reflect7] using hz
    suffices hR : 0 < sg weight7 move7 (reflect7 a) by rwa [sg_reflect7] at hR
    refine normal (reflect7 a) hf (hL (-1)) ?_
    intro j hj hk
    apply hM (-j)
    · rw [hI]
      exact fun h => hk (by simpa using congrArg Neg.neg h)
    · exact fun hh => hj (by simpa [← h] using congrArg Neg.neg hh)

theorem all_zero_making_equal_openings (t : ℕ) (ht : 0 < t) (a : Seven)
    (hm : move7 (fun _ => t) a) (h : ∃ j, a j = 0) :
    0 < sg weight7 move7 a := by
  obtain ⟨j,hj⟩ := h
  have hr : move7 (fun _ => t) (rotate7 j a) := rotate7_move j hm
  have he : rotate7 j a 0 = 0 := by simpa [rotate7] using hj
  have hh := empty_at_zero_opening t ht (rotate7 j a) hr he
  rwa [sg_rotate7] at hh

#print axioms all_zero_making_equal_openings

end NimSeven
/- SPDX-License-Identifier: MIT -/

namespace CNDyadicPeriod

def block0 : List Nat :=
  [1,2,3,4,5,6,7, 2,3,4,5,6,7,8, 3,4,1,6,7,8,5, 4,5,6,7,8,9,10,
   5,6,7,8,1,2,3, 6,7,8,9,2,3,11, 7,8,5,10,3,11,1, 8,9,10,11,12,13,14]

def block1 : List Nat :=
  [1,2,3,4,5,6,7, 2,3,4,5,6,7,8, 3,4,1,6,7,8,5, 4,5,6,7,8,9,10,
   5,6,7,8,1,2,9, 6,7,8,9,2,10,11, 7,8,5,10,3,11,1, 8,9,10,11,12,13,14]

def fixedBlock : List Nat :=
  [1,2,3,4,5,6,7, 2,3,4,5,6,7,8, 3,4,1,6,7,8,5, 4,5,6,7,8,9,10,
   5,6,7,8,1,10,9, 6,7,8,9,2,11,12, 7,8,5,10,3,12,11, 8,9,10,11,12,13,14]

def shiftedColumn (prev : List Nat) (b : Nat) : List Nat :=
  (List.range 8).filterMap (fun j =>
    let v := prev.getD (7*j+b) 0
    if v ≥ 8 then some (v-8) else none)

def options (prev cur : List Nat) (r b : Nat) : List Nat :=
  ((List.range (b+1)).map (fun j => j ^^^ r)) ++
  ((List.range (r+1)).map (fun j => b ^^^ j)) ++
  ((List.range b).map (fun j => cur.getD (7*r+j) 0)) ++
  ((List.range r).map (fun j => cur.getD (7*j+b) 0)) ++
  shiftedColumn prev b

def buildBlock (prev : List Nat) : List Nat :=
  (List.range 56).foldl (fun cur i =>
    let o := options prev cur (i/7) (i%7)
    cur ++ [(List.range 32).find? (fun k => !o.contains k) |>.getD 32]) []

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem checked : buildBlock [] = block0 ∧ buildBlock block0 = block1 ∧
    buildBlock block1 = fixedBlock ∧ buildBlock fixedBlock = fixedBlock ∧
    fixedBlock.getD 20 0 = 5 := by
  decide +kernel

def blockAt : Nat → List Nat
  | 0 => buildBlock []
  | n+1 => buildBlock (blockAt n)

theorem blockAt_eventual (n : Nat) : blockAt (n+2) = fixedBlock := by
  induction n with
  | zero =>
    rw [show 0+2 = 1+1 by decide, blockAt, blockAt, blockAt, checked.1,
      checked.2.1, checked.2.2.1]
  | succ n ih =>
    rw [show n+1+2 = (n+2)+1 by omega, blockAt, ih, checked.2.2.2.1]

#print axioms checked
#print axioms blockAt_eventual

def val (v : List Nat) (r b : Nat) := v.getD (7*r+b) 0
def localOK (prev cur : List Nat) (r b : Nat) : Bool :=
  let o := options prev cur r b
  let x := val cur r b
  !o.contains x && (List.range x).all o.contains

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem localCertificates : ∀ (r : Fin 8) (b : Fin 7),
    localOK [] block0 r b = true ∧ localOK block0 block1 r b = true ∧
    localOK block1 fixedBlock r b = true ∧ localOK fixedBlock fixedBlock r b = true := by
  decide +kernel

def IsMex (p : Nat → Prop) (v : Nat) : Prop :=
  (¬ p v) ∧ ∀ j < v, p j

theorem mex_unique {p : Nat → Prop} {u v : Nat}
    (hu : IsMex p u) (hv : IsMex p v) : u = v := by
  rcases lt_trichotomy u v with h|h|h
  · exact False.elim (hu.1 (hv.2 u h))
  · exact h
  · exact False.elim (hv.1 (hu.2 v h))

lemma localOK_mex {p c : List Nat} {r b : Nat} (h : localOK p c r b = true) :
    IsMex (fun j => j ∈ options p c r b) (val c r b) := by
  simp only [localOK, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h

def rowOptions (F : Nat → Nat → Nat → Nat) (m r b : Nat) (k : Nat) : Prop :=
  (∃ j ≤ b, k = (j ^^^ r)) ∨
  (∃ j ≤ r, k = (b ^^^ j)) ∨
  (∃ j < b, k = F m r j) ∨
  (∃ j < r, k = F m j b) ∨
  (m ≠ 0 ∧ ∃ j < 8, 8 ≤ F (m-1) j b ∧ k = F (m-1) j b - 8)

def canonical (m : Nat) : List Nat :=
  if m = 0 then block0 else if m = 1 then block1 else fixedBlock

def prev (m : Nat) : List Nat := if m = 0 then [] else canonical (m-1)

lemma options_rowOptions (m r b k : Nat) :
    k ∈ options (prev m) (canonical m) r b ↔
      rowOptions (fun m r b => val (canonical m) r b) m r b k := by
  simp only [rowOptions, options, List.mem_append, List.mem_map, List.mem_range,
    Nat.lt_succ_iff, List.mem_filterMap, shiftedColumn, val]
  have hC : (∃ x, x < 8 ∧
      (if 8 ≤ (prev m).getD (7*x+b) 0 then some ((prev m).getD (7*x+b) 0-8) else none) =
        some k) ↔ (m ≠ 0 ∧ ∃ j < 8, 8 ≤ (canonical (m - 1)).getD (7*j+b) 0 ∧
        k = (canonical (m - 1)).getD (7*j+b) 0 - 8) := by
    by_cases hm : m = 0
    · simp [prev,hm]
    · simp [prev,hm,ite_eq_iff, eq_comm (a := k)]
  simp only [Nat.lt_succ_iff, eq_comm (a := k)] at hC
  simp only [← or_assoc, eq_comm (a := k)]
  rw [hC]

theorem canonical_mex (m r b : Nat) (hr : r < 8) (hb : b < 7) :
    IsMex (rowOptions (fun m r b => val (canonical m) r b) m r b) (val (canonical m) r b) := by
  have hcert := localCertificates ⟨r,hr⟩ ⟨b,hb⟩
  have hlocal : localOK (prev m) (canonical m) r b = true := by
    rcases m with _|(_|(_|m))
    · exact hcert.1
    · exact hcert.2.1
    · exact hcert.2.2.1
    · simpa [prev,canonical] using hcert.2.2.2
  simpa only [options_rowOptions] using localOK_mex hlocal

/-- Conditional on the mex block recurrence. -/
theorem periodic_of_mex (F : Nat → Nat → Nat → Nat)
    (hF : ∀ m r b, r < 8 → b < 7 → IsMex (rowOptions F m r b) (F m r b)) :
    ∀ m r b, r < 8 → b < 7 → F m r b = val (canonical m) r b := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m IHM =>
    have aux : ∀ z r b, 7*r+b=z → r < 8 → b < 7 → F m r b = val (canonical m) r b := by
      intro z
      induction z using Nat.strong_induction_on with
      | h z IH =>
        intro r b hz hr hb
        have h₁ (j : Nat) (hj : j < b) : F m r j = val (canonical m) r j :=
          IH (7*r+j) (by omega) r j rfl hr (by omega)
        have h₂ (j : Nat) (hj : j < r) : F m j b = val (canonical m) j b :=
          IH (7*j+b) (by omega) j b rfl (by omega) hb
        have h₃ (hm : m ≠ 0) (j : Nat) (hj : j < 8) :
            F (m-1) j b = val (canonical (m-1)) j b :=
          IHM (m-1) (by omega) j b hj hb
        have hEq : rowOptions F m r b =
            rowOptions (fun m r b => val (canonical m) r b) m r b := by
          funext k
          apply propext
          simp only [rowOptions]
          apply or_congr Iff.rfl
          apply or_congr Iff.rfl
          apply or_congr
          · exact exists_congr (fun j => and_congr_right (fun hj => by rw [h₁ j hj]))
          apply or_congr
          · exact exists_congr (fun j => and_congr_right (fun hj => by rw [h₂ j hj]))
          exact and_congr_right (fun hm => exists_congr
            (fun j => and_congr_right (fun hj => by rw [h₃ hm j hj])))
        apply mex_unique _ (canonical_mex m r b hr hb)
        rw [← hEq]
        exact hF m r b hr hb
    exact fun r b hr hb => aux (7*r+b) r b rfl hr hb

theorem periodic_target_of_mex (F : Nat → Nat → Nat → Nat)
    (hF : ∀ m r b, r < 8 → b < 7 → IsMex (rowOptions F m r b) (F m r b)) {m : Nat}
    (hm : 2 ≤ m) : F m 2 6 = 5 := by
  rw [periodic_of_mex F hF m 2 6 (by decide) (by decide)]
  have h0 : m ≠ 0 := by omega
  have h1 : m ≠ 1 := by omega
  simpa [canonical,h0,h1,val] using checked.2.2.2.2

#print axioms periodic_target_of_mex

end CNDyadicPeriod
namespace NimSeven
theorem game3_zero_middle {g} (hg : Game3 g) (x z : ℕ) : g x 0 z = x ^^^ z := by
  generalize he : x + z = n
  induction n using Nat.strong_induction_on generalizing x z with
  | h n ih =>
    apply le_antisymm
    · by_contra! h
      obtain ⟨a,b,c,hm,hac⟩ := hg.hit_of_lt h
      rcases hm with ⟨ha,hb,hc,(heq|heq),hweight⟩
      · subst a
        obtain rfl : b = 0 := by omega
        rw [ih _ (by omega) _ _ rfl] at hac
        have ee := congrArg (fun u : ℕ => u ^^^ x) hac
        have e : c = z := by simpa only [Nat.xor_comm x, Nat.xor_xor_cancel_right] using ee
        omega
      · subst c
        obtain rfl : b = 0 := by omega
        rw [ih _ (by omega) _ _ rfl] at hac
        have ee := congrArg (fun u : ℕ => u ^^^ z) hac
        have e : a = x := by simpa only [Nat.xor_xor_cancel_right] using ee
        omega
    · by_contra! h
      rcases Nat.lt_xor_cases h with ha|hc
      · have hm : move3 x 0 z (g x 0 z ^^^ z) 0 z :=
           ⟨ha.le,le_rfl,le_rfl,Or.inr rfl,by omega⟩
        apply hg.lt_of_hit hm
        rw [ih _ (by omega) _ _ rfl, Nat.xor_xor_cancel_right]
      · have hm : move3 x 0 z x 0 (g x 0 z ^^^ x) :=
           ⟨le_rfl,le_rfl,hc.le,Or.inl rfl,by omega⟩
        apply hg.lt_of_hit hm
        rw [ih _ (by omega) _ _ rfl, Nat.xor_comm (g x 0 z), Nat.xor_xor_cancel_left]

theorem sg3_zero_middle (x z : ℕ) : sg3 x 0 z = x ^^^ z :=
  game3_zero_middle sg3_game x z
#print axioms sg3_zero_middle
end NimSeven
namespace NimSeven
theorem xor_eight_offset (b m r : ℕ) (hb : b < 8) (hr : r < 8) :
    b ^^^ (8*m+r) = 8*m+(b ^^^ r) := by
  have hQ : (b ^^^ (8*m+r)) / 8 = m := by
    change (b ^^^ (8*m+r)) / 2^3 = m
    rw [Nat.xor_div_two_pow]
    change b / 8 ^^^ ((8*m+r) / 8) = m
    rw [show b/8 = 0 by omega, show (8*m+r)/8 = m by omega, Nat.zero_xor]
  have hR : (b ^^^ (8*m+r)) % 8 = (b ^^^ r) := by
    change (b ^^^ (8*m+r)) % 2^3 = (b ^^^ r)
    rw [Nat.xor_mod_two_pow]
    change b % 8 ^^^ ((8*m+r)%8) = (b ^^^ r)
    rw [show b%8 = b by omega, show (8*m+r)%8 = r by omega]
  omega

theorem xor_below_eight (b k m : ℕ) (hb : b < 8) (hk : k < 8*m) :
    k ^^^ b < 8*m := by
  have hq : (k ^^^ b) / 8 = k / 8 := by
    change (k ^^^ b) / 2^3 = k / 8
    rw [Nat.xor_div_two_pow]
    change k / 8 ^^^ (b/8) = k/8
    rw [show b/8 = 0 by omega, Nat.xor_zero]
  omega

theorem sg3_offset_lower (m r b : ℕ) (hb : b < 8) :
    8*m ≤ sg3 b 1 (8*m+r) := by
  by_contra! h
  have hj := xor_below_eight b (sg3 b 1 (8*m+r)) m hb h
  have hm : move3 b 1 (8*m+r) b 0 (sg3 b 1 (8*m+r) ^^^ b) :=
    ⟨le_rfl,by omega,by omega,Or.inl rfl,by omega⟩
  apply sg3_game.lt_of_hit hm
  rw [sg3_zero_middle, Nat.xor_comm _ b, Nat.xor_xor_cancel_left]
#print axioms sg3_offset_lower
end NimSeven
namespace NimSeven
noncomputable def off3 (m r b : ℕ) := sg3 b 1 (8*m+r) - 8*m

theorem shifted_move_iff (m r b k : ℕ) (hr : r < 8) (hb : b < 7) :
    (∃ a y c, move3 b 1 (8*m+r) a y c ∧ sg3 a y c = 8*m+k) ↔
    CNDyadicPeriod.rowOptions off3 m r b k := by
  have off_eq (M R B : ℕ) (hB : B < 8) :
      sg3 B 1 (8*M+R) = 8*M + off3 M R B := by
    unfold off3
    have h := sg3_offset_lower M R B hB
    omega
  constructor
  · rintro ⟨a,y,c,⟨ha,hy,hc,hs,hw⟩,g⟩
    change (∃ j ≤ b, k = (j ^^^ r)) ∨ (∃ j ≤ r, k = (b ^^^ j)) ∨
      (∃ j < b, k = off3 m r j) ∨ (∃ j < r, k = off3 m j b) ∨
      (m ≠ 0 ∧ ∃ j < 8, 8 ≤ off3 (m-1) j b ∧ k = off3 (m-1) j b - 8)
    have hy' : y = 0 ∨ y = 1 := by omega
    rcases hy' with rfl|rfl
    · rw [sg3_zero_middle] at g
      rcases hs with he|he
      · subst a
        have hlo : 8*m ≤ c := by
          by_contra! hh
          have ht := xor_below_eight b c m (by omega) hh
          rw [Nat.xor_comm c b,g] at ht
          omega
        let j := c-8*m
        have hj : c = 8*m+j := by dsimp [j]; omega
        rw [hj, xor_eight_offset b m j (by omega) (by dsimp [j]; omega)] at g
        exact Or.inr (Or.inl ⟨j, by dsimp [j]; omega, by omega⟩)
      · subst c
        rw [xor_eight_offset a m r (by omega) hr] at g
        exact Or.inl ⟨a,ha,by omega⟩
    · rcases hs with he|he
      · subst a
        by_cases hcur : 8*m ≤ c
        · let j := c-8*m
          have hj : c = 8*m+j := by dsimp [j]; omega
          rw [hj, off_eq m j b (by omega)] at g
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j,by dsimp [j]; omega,by omega⟩)))
        · have hm : m ≠ 0 := by omega
          have hlo : 8*(m-1) ≤ c := by
            have hup := game3_upper sg3_game b 1 c
            omega
          let j := c-8*(m-1)
          have hj : c = 8*(m-1)+j := by dsimp [j]; omega
          rw [hj, off_eq (m-1) j b (by omega)] at g
          exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hm,j,by dsimp [j]; omega,by omega,by omega⟩)))
      · subst c
        rw [off_eq m r a (by omega)] at g
        exact Or.inr (Or.inr (Or.inl ⟨a,by omega,by omega⟩))
  · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨hm,j,hj,hlo,rfl⟩)
    · refine ⟨j,0,8*m+r,⟨hj,by omega,le_rfl,Or.inr rfl,by omega⟩,?_⟩
      rw [sg3_zero_middle, xor_eight_offset j m r (by omega) hr]
    · refine ⟨b,0,8*m+j,⟨le_rfl,by omega,by omega,Or.inl rfl,by omega⟩,?_⟩
      rw [sg3_zero_middle, xor_eight_offset b m j (by omega) (by omega)]
    · exact ⟨j,1,8*m+r,⟨hj.le,le_rfl,le_rfl,Or.inr rfl,by omega⟩,off_eq m r j (by omega)⟩
    · exact ⟨b,1,8*m+j,⟨le_rfl,le_rfl,by omega,Or.inl rfl,by omega⟩,off_eq m j b (by omega)⟩
    · refine ⟨b,1,8*(m-1)+j,⟨le_rfl,le_rfl,by omega,Or.inl rfl,by omega⟩,?_⟩
      rw [off_eq (m-1) j b (by omega)]
      omega

theorem off3_mex (m r b : ℕ) (hr : r < 8) (hb : b < 7) :
    CNDyadicPeriod.IsMex (CNDyadicPeriod.rowOptions off3 m r b) (off3 m r b) := by
  have hlo := sg3_offset_lower m r b (by omega)
  constructor
  · intro hv
    obtain ⟨a,y,c,hm,hv⟩ := (shifted_move_iff m r b (off3 m r b) hr hb).mpr hv
    exact sg3_game.lt_of_hit hm (by unfold off3 at hv; omega)
  · intro k hk
    have hlt : 8*m+k < sg3 b 1 (8*m+r) := by unfold off3 at hk; omega
    exact (shifted_move_iff m r b k hr hb).mp (sg3_game.hit_of_lt hlt)

theorem sg3_six_one_periodic (m : ℕ) (hm : 2 ≤ m) :
    sg3 6 1 (8*m+2) = 8*m+5 := by
  have H := CNDyadicPeriod.periodic_of_mex off3 off3_mex m 2 6 (by decide) (by decide)
  have hn : m ≠ 0 := by omega
  have hn' : m ≠ 1 := by omega
  have he : CNDyadicPeriod.val (CNDyadicPeriod.canonical m) 2 6 = 5 := by
    simp only [CNDyadicPeriod.canonical, hn, hn', if_false]
    decide
  have ht := sg3_offset_lower m 2 6 (by decide)
  unfold off3 at H
  omega

#print axioms sg3_six_one_periodic
end NimSeven

namespace NimSeven

theorem singleton_split_loses7 (x y z k : ℕ) (h : sg3 x y z = k) :
    sg weight7 move7 (state7 0 x y z 0 k 0) = 0 := by
  rw [split_sg7 _ rfl rfl]
  apply equal_sg_sum
  change sg3 x y z = sg3 k 0 0
  rw [h, sg3_sum k 0 0 (by simp)]
  simp

theorem circular7_scale_transfer (t m : ℕ) (ht : 2 ≤ t) (hm : 2 ≤ m)
    (hrow : sg3 (3*t-1) 1 (t*(8*m+2)) = 3*t+t*(8*m+2)) :
    ∃ a : Seven, sg weight7 move7 a = 0 ∧
      0 < sg weight7 move7 (fun j => t * a j) := by
  refine ⟨state7 0 6 1 (8*m+2) 0 (8*m+5) 0, ?_, ?_⟩
  · exact singleton_split_loses7 6 1 (8*m+2) (8*m+5) (sg3_six_one_periodic m hm)
  · let a := state7 0 6 1 (8*m+2) 0 (8*m+5) 0
    let b := state7 0 (3*t-1) 1 (t*(8*m+2)) 0 (t*(8*m+5)) 0
    change 0 < sg weight7 move7 (fun j => t * a j)
    have hmul : (fun j => t * a j) =
        state7 0 (t*6) t (t*(8*m+2)) 0 (t*(8*m+5)) 0 := by
      funext j
      fin_cases j <;> simp [a,state7]
    have hmove : move7 (fun j => t * a j) b := by
      rw [hmul]
      refine ⟨?_, ?_, 1, ?_⟩
      · intro j
        fin_cases j <;> simp [b,state7] <;> omega
      · change 0+(3*t-1)+1+t*(8*m+2)+0+t*(8*m+5)+0 <
          0+t*6+t+t*(8*m+2)+0+t*(8*m+5)+0
        omega
      · intro j hj hj'
        fin_cases j
        all_goals first | rfl | exact (hj (by decide)).elim | exact (hj' (by decide)).elim
    have he : 3*t+t*(8*m+2) = t*(8*m+5) := by ring
    have hb : sg weight7 move7 b = 0 :=
      singleton_split_loses7 _ _ _ _ (hrow.trans he)
    by_contra! hn
    have hz : sg weight7 move7 (fun j => t * a j) = 0 := by omega
    exact (losing7_iff _).mp hz ⟨b,hmove,hb⟩

theorem circular7_scale_of_eventually_saturated (t : ℕ) (ht : 2 ≤ t)
    (hrow : ∃ C : ℕ, ∀ c ≥ C, sg3 (3*t-1) 1 c = 3*t+c) :
    ∃ a : Seven, sg weight7 move7 a = 0 ∧
      0 < sg weight7 move7 (fun j => t * a j) := by
  obtain ⟨C,hC⟩ := hrow
  refine circular7_scale_transfer t (C+2) ht (by omega) ?_
  apply hC
  calc
    C ≤ 8*(C+2)+2 := by omega
    _ = 1*(8*(C+2)+2) := by simp
    _ ≤ t*(8*(C+2)+2) := Nat.mul_le_mul_right _ (by omega)

#print axioms circular7_scale_transfer
#print axioms circular7_scale_of_eventually_saturated

end NimSeven

open scoped BigOperators

namespace CNPadding

abbrev Position (n : ℕ) := Fin n → ℕ

def SameOrAdjacent (n i j : ℕ) : Prop :=
  i = j ∨ i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j+1=n) ∨ (j = 0 ∧ i+1=n)

def Legal {n : ℕ} (p q : Position n) : Prop :=
  (∀ k, q k ≤ p k) ∧ ∃ i j : Fin n, q i < p i ∧
    SameOrAdjacent n i.val j.val ∧ ∀ k, k ≠ i → k ≠ j → q k = p k

def total {n : ℕ} (p : Position n) : ℕ := ∑ i, p i

theorem decrease {n : ℕ} {p q : Position n} (h : Legal p q) : total q < total p := by
  obtain ⟨hle,i,_,hlt,_,_⟩ := h
  exact Finset.sum_lt_sum (fun k _ => hle k) ⟨i,Finset.mem_univ _,hlt⟩

def Losing {n : ℕ} (p : Position n) : Prop :=
  ∀ (q : Position n) (_ : Legal p q), ¬ Losing q
termination_by total p
decreasing_by exact decrease ‹Legal p q›

theorem losing_iff {n : ℕ} (p : Position n) : Losing p ↔ ∀ q, Legal p q → ¬ Losing q := by
  rw [Losing]

theorem same_symm {n i j : ℕ} (h : SameOrAdjacent n i j) : SameOrAdjacent n j i := by
  unfold SameOrAdjacent at *
  omega



def pad (n : ℕ) (p : Position 7) : Position n :=
  fun i => if h : i.val < 5 then p ⟨i.val,by omega⟩ else 0

def unpad (n : ℕ) (hn : 6 ≤ n) (p : Position n) : Position 7 :=
  fun i => if h : i.val < 5 then p ⟨i.val,by omega⟩ else 0

private lemma pad_unpad {n : ℕ} (hn : 6 ≤ n) (p : Position n)
    (hp : ∀ i : Fin n, 5 ≤ i.val → p i = 0) :
    pad n (unpad n hn p) = p := by
  funext i
  by_cases h : i.val < 5
  · simp [unpad,pad,h]
  · simp [pad,h,hp i (by omega)]


private lemma near_congr {m n i j : ℕ} (hm : 6 ≤ m) (hn : 6 ≤ n)
    (hi : i < 5) (hj : j < 5) :
    SameOrAdjacent m i j ↔ SameOrAdjacent n i j := by
  unfold SameOrAdjacent
  omega

private lemma legal_transport {m n : ℕ} (hm : 6 ≤ m) (hn : 6 ≤ n)
    {p q : Position m} {a b : Position n}
    (hp0 : ∀ i : Fin m, 5 ≤ i.val → p i=0)
    (ha0 : ∀ i : Fin n, 5 ≤ i.val → a i=0)
    (hb0 : ∀ i : Fin n, 5 ≤ i.val → b i=0)
    (hp : ∀ (k : ℕ) (_ : k < 5), p ⟨k,by omega⟩ = a ⟨k,by omega⟩)
    (hq : ∀ (k : ℕ) (_ : k < 5), q ⟨k,by omega⟩ = b ⟨k,by omega⟩)
    (h : Legal p q) : Legal a b := by
  obtain ⟨hle,i,j,hlt,hnear,hfix⟩ := h
  have hi : i.val < 5 := by
    by_contra! hng
    rw [hp0 i hng] at hlt
    omega
  let i' : Fin n := ⟨i.val,by omega⟩
  have hlti : b i' < a i' := by
    rw [← hp i.val hi,← hq i.val hi]
    exact hlt
  refine ⟨?_,?_⟩
  · intro k
    by_cases hk : k.val < 5
    · rw [← hp k.val hk,← hq k.val hk]
      exact hle _
    · rw [ha0 k (by omega),hb0 k (by omega)]
  by_cases hj : j.val < 5
  · let j' : Fin n := ⟨j.val,by omega⟩
    have hn' : SameOrAdjacent n i'.val j'.val := (near_congr hm hn hi hj).mp hnear
    refine ⟨i',j',hlti,hn',?_⟩
    intro k hki hkj
    by_cases hk : k.val < 5
    · rw [← hp k.val hk,← hq k.val hk]
      apply hfix
      · exact fun he => hki (Fin.ext (congrArg (@Fin.val m) he))
      · exact fun he => hkj (Fin.ext (congrArg (@Fin.val m) he))
    · rw [ha0 k (by omega),hb0 k (by omega)]
  · refine ⟨i',i',hlti,Or.inl rfl,?_⟩
    intro k hki _
    by_cases hk : k.val < 5
    · rw [← hp k.val hk,← hq k.val hk]
      apply hfix
      · exact fun he => hki (Fin.ext (congrArg (@Fin.val m) he))
      · exact fun he => hj (congrArg (@Fin.val m) he ▸ hk)
    · rw [ha0 k (by omega),hb0 k (by omega)]

private lemma stuck_zero {n : ℕ} {p q : Position n}
    (hp : ∀ i : Fin n, 5 ≤ i.val → p i = 0) (h : Legal p q) :
    ∀ i : Fin n, 5 ≤ i.val → q i = 0 := by
  intro i hi
  have hh := h.1 i
  rw [hp i hi] at hh
  omega

private lemma pad_zero {n : ℕ} (p : Position 7) :
    ∀ i : Fin n, 5 ≤ i.val → pad n p i = 0 := by
  intro i hi
  simp [pad,show ¬ i.val < 5 by omega]

theorem pad_legal_iff {n : ℕ} (hn : 6 ≤ n) (p q : Position 7)
    (hp : ∀ i : Fin 7, 5 ≤ i.val → p i = 0) (hq : ∀ i : Fin 7, 5 ≤ i.val → q i = 0) :
    Legal (pad n p) (pad n q) ↔ Legal p q := by
  constructor
  · apply legal_transport hn (by decide) (pad_zero p) hp hq
    · intro k hk
      simp [pad,hk]
    · intro k hk
      simp [pad,hk]
  · apply legal_transport (by decide) hn hp (pad_zero p) (pad_zero q)
    · intro k hk
      simp [pad,hk]
    · intro k hk
      simp [pad,hk]

theorem pad_losing_iff {n : ℕ} (hn : 6 ≤ n) (p : Position 7)
    (hp : ∀ i : Fin 7, 5 ≤ i.val → p i = 0) : Losing (pad n p) ↔ Losing p := by
  induction htot : total p using Nat.strong_induction_on generalizing p with
  | h m ih =>
    rw [losing_iff,losing_iff]
    constructor
    · intro h q hq hqLose
      have hq0 := stuck_zero hp hq
      have hnq := (pad_legal_iff hn p q hp hq0).mpr hq
      have hlt := (decrease hq).trans_eq htot
      exact h _ hnq ((ih _ hlt q hq0 rfl).mpr hqLose)
    · intro h q hq hqLose
      let q' := unpad n hn q
      have hzero : ∀ i : Fin 7, 5 ≤ i.val → q' i = 0 := by
        intro i hi
        simp [q',unpad,show ¬ i.val < 5 by omega]
      have hqpad : pad n q' = q := pad_unpad hn q (stuck_zero (pad_zero p) hq)
      have hl : Legal p q' := (pad_legal_iff hn p q' hp hzero).mp (by rwa [hqpad])
      have hlt := (decrease hl).trans_eq htot
      exact h _ hl ((ih _ hlt q' hzero rfl).mp (by rwa [hqpad]))



open NimSeven

private theorem weight7_eq_total (p : Seven) : weight7 p = total p := by
  simp [weight7,total,Fin.sum_univ_succ, Nat.add_assoc]

private theorem adj_fin7 (i j : Fin 7) :
    SameOrAdjacent 7 i.val j.val ↔ i = j ∨ i+1 = j ∨ j+1 = i := by
  unfold SameOrAdjacent
  fin_cases i <;> fin_cases j <;> decide

theorem legal7_iff_move7 (p q : Seven) : Legal p q ↔ move7 p q := by
  constructor
  · intro h
    have hW : weight7 q < weight7 p := by
      rw [weight7_eq_total,weight7_eq_total]
      exact decrease h
    obtain ⟨hL,i,j,_,hn,hf⟩ := h
    refine ⟨hL,hW,?_⟩
    rcases (adj_fin7 i j).mp hn with rfl | he | he
    · exact ⟨i,fun k hki _ => (hf k hki hki).symm⟩
    · subst j
      exact ⟨i,fun k hi hj => (hf k hi hj).symm⟩
    · subst i
      exact ⟨j,fun k hj hi => (hf k hi hj).symm⟩
  · rintro ⟨hL,hW,i,hf⟩
    have hx : q i < p i ∨ q (i+1) < p (i+1) := by
      by_contra! hh
      have hEq : q = p := by
        funext j
        by_cases hi : j = i
        · subst j
          exact Nat.le_antisymm (hL _) hh.1
        by_cases hj : j = i+1
        · subst j
          exact Nat.le_antisymm (hL _) hh.2
        exact (hf j hi hj).symm
      rw [hEq] at hW
      omega
    refine ⟨hL,?_⟩
    rcases hx with h|h
    · exact ⟨i,i+1,h,(adj_fin7 _ _).mpr (Or.inr (Or.inl rfl)),fun j hi hj => (hf j hi hj).symm⟩
    · exact ⟨i+1,i,h,(adj_fin7 _ _).mpr (Or.inr (Or.inr rfl)),fun j hj hi => (hf j hi hj).symm⟩

theorem losing7_iff_sg (p : Seven) : Losing p ↔ sg weight7 move7 p = 0 := by
  induction hp : weight7 p using Nat.strong_induction_on generalizing p with
  | h m ih =>
    rw [losing_iff,NimSeven.losing7_iff]
    constructor
    · intro hh ⟨q,hq,hz⟩
      have hlt := hq.2.1.trans_eq hp
      exact hh q ((legal7_iff_move7 p q).mpr hq) ((ih _ hlt q rfl).mpr hz)
    · intro hh q hq hl
      have hq' := (legal7_iff_move7 p q).mp hq
      exact hh ⟨q,hq',(ih _ (hq'.2.1.trans_eq hp) q rfl).mp hl⟩

end CNPadding

namespace CNPadding
open NimSeven

theorem explicit7_scale_transfer (t m : ℕ) (ht : 2 ≤ t) (hm : 2 ≤ m)
    (hrow : sg3 (3*t-1) 1 (t*(8*m+2)) = 3*t+t*(8*m+2)) :
    let a := state7 0 6 1 (8*m+2) 0 (8*m+5) 0
    sg weight7 move7 a = 0 ∧ 0 < sg weight7 move7 (fun j => t * a j) := by
  refine ⟨?_, ?_⟩
  · exact singleton_split_loses7 6 1 (8*m+2) (8*m+5) (sg3_six_one_periodic m hm)
  · let a := state7 0 6 1 (8*m+2) 0 (8*m+5) 0
    let b := state7 0 (3*t-1) 1 (t*(8*m+2)) 0 (t*(8*m+5)) 0
    change 0 < sg weight7 move7 (fun j => t * a j)
    have hmul : (fun j => t * a j) =
        state7 0 (t*6) t (t*(8*m+2)) 0 (t*(8*m+5)) 0 := by
      funext j
      fin_cases j <;> simp [a,state7]
    have hmove : move7 (fun j => t * a j) b := by
      rw [hmul]
      refine ⟨?_, ?_, 1, ?_⟩
      · intro j
        fin_cases j <;> simp [b,state7] <;> omega
      · change 0+(3*t-1)+1+t*(8*m+2)+0+t*(8*m+5)+0 <
          0+t*6+t+t*(8*m+2)+0+t*(8*m+5)+0
        omega
      · intro j hj hj'
        fin_cases j
        all_goals first | rfl | exact (hj (by decide)).elim | exact (hj' (by decide)).elim
    have he : 3*t+t*(8*m+2) = t*(8*m+5) := by ring
    have hb : sg weight7 move7 b = 0 :=
      singleton_split_loses7 _ _ _ _ (hrow.trans he)
    by_contra! hn
    have hz : sg weight7 move7 (fun j => t * a j) = 0 := by omega
    exact (losing7_iff _).mp hz ⟨b,hmove,hb⟩


theorem scale_failure_all_cycles_of_pathRow
    (n t m : ℕ) (hn : 6 ≤ n) (ht : 2 ≤ t) (hm : 2 ≤ m)
    (hrow : sg3 (3*t-1) 1 (t*(8*m+2)) = 3*t+t*(8*m+2)) :
    ∃ p : Position n, Losing p ∧ ¬ Losing (fun j => t * p j) := by
  let a := state7 0 6 1 (8*m+2) 0 (8*m+5) 0
  let b := rotate7 1 a
  have hb0 : ∀ j : Fin 7, 5 ≤ j.val → b j = 0 := by
    intro j hj
    fin_cases j <;> first | rfl | simp at hj
  have hbscale0 : ∀ j : Fin 7, 5 ≤ j.val → t * b j = 0 := by
    intro j hj
    rw [hb0 j hj, Nat.mul_zero]
  have ha : sg weight7 move7 a = 0 ∧ 0 < sg weight7 move7 (fun j => t * a j) :=
    explicit7_scale_transfer t m ht hm hrow
  have hb : sg weight7 move7 b = 0 := (sg_rotate7 1 a).trans ha.1
  have hbscale : 0 < sg weight7 move7 (fun j => t * b j) := by
    have hh : (fun j => t*b j) = rotate7 1 (fun j => t*a j) := rfl
    rw [hh, sg_rotate7]
    exact ha.2
  refine ⟨pad n b, (pad_losing_iff hn b hb0).mpr ((losing7_iff_sg b).mpr hb),?_⟩
  have hh : (fun j => t*pad n b j) = pad n (fun j => t*b j) := by
    funext j
    by_cases hj : j.val < 5 <;> simp [pad,hj]
  rw [hh,pad_losing_iff hn _ hbscale0,losing7_iff_sg]
  omega

theorem scale_failure_all_cycles_of_eventually_saturated
    (n t : ℕ) (hn : 6 ≤ n) (ht : 2 ≤ t)
    (hrow : ∃ C : ℕ, ∀ c ≥ C, sg3 (3*t-1) 1 c = 3*t+c) :
    ∃ p : Position n, Losing p ∧ ¬ Losing (fun j => t * p j) := by
  obtain ⟨C,hC⟩ := hrow
  refine scale_failure_all_cycles_of_pathRow n t (C+2) hn ht (by omega) ?_
  apply hC
  calc
    C ≤ 8*(C+2)+2 := by omega
    _ = 1*(8*(C+2)+2) := by simp
    _ ≤ t*(8*(C+2)+2) := Nat.mul_le_mul_right _ (by omega)

#print axioms scale_failure_all_cycles_of_pathRow
#print axioms scale_failure_all_cycles_of_eventually_saturated
end CNPadding


namespace NimSeven

def tabFour : Array Nat := #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,3,4,1,6,7,8,5,10,11,12,9,14,15,16,13,18,19,20,17,22,23,24,21,26,27,28,25,30,31,32,29,34,35,36,33,38,39,40,37,42,43,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,5,6,7,8,1,2,3,12,13,14,15,16,9,10,11,20,21,22,23,24,17,18,19,28,29,30,31,32,25,26,27,36,37,38,39,40,33,34,35,44,45,6,7,8,9,2,3,11,13,14,15,16,17,10,18,19,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,7,8,5,10,3,11,1,14,15,16,13,18,17,19,9,22,23,24,21,26,25,28,27,30,31,32,29,34,33,36,35,38,39,40,37,42,41,44,43,46,47,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,9,10,11,12,13,14,15,16,1,2,3,4,5,6,7,24,25,26,27,28,29,30,31,32,17,18,19,20,21,22,23,40,41,42,43,44,45,46,47,48,33,10,11,12,13,14,15,16,17,2,3,4,5,6,7,20,25,26,27,28,29,30,31,32,33,18,19,21,22,23,34,37,41,42,43,44,45,46,47,48,49,35,11,12,9,14,15,16,13,18,3,4,1,6,7,20,5,26,27,28,25,30,31,32,29,34,19,21,17,23,35,38,33,42,43,44,41,46,47,48,45,50,36,12,13,14,15,16,17,18,19,4,5,6,7,21,22,23,27,28,29,30,31,32,33,34,35,20,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52]

def fourVal (a c : Nat) : Nat := tabFour[a*41+c]?.getD 0

def fourOpts (a c : Nat) : List Nat :=
  ((List.range (a+1)).map (fun x => x ^^^ c)) ++
  ((List.range (c+1)).map (fun z => a ^^^ z)) ++
  ((List.range a).map (fun x => fourVal x c)) ++
  ((List.range c).map (fun z => fourVal a z))

def fourCheck (a c : Nat) : Bool :=
  !((fourOpts a c).contains (fourVal a c)) &&
  (List.range (fourVal a c)).all ((fourOpts a c).contains)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem fourCertificate (a : Fin 12) :
    (List.range 41).all (fourCheck a.val) = true := by
  fin_cases a <;> decide +kernel

theorem fourExact (a c : Nat) (ha : a < 12) (hc : c < 41) :
    sg3 a 1 c = fourVal a c := by
  have he : ∀ s (a c : Nat), a+c = s → a < 12 → c < 41 →
      sg3 a 1 c = fourVal a c := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a c hs ha hc
      have hck := List.all_eq_true.mp (fourCertificate ⟨a,ha⟩) c (List.mem_range.mpr hc)
      simp only [fourCheck, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        List.all_eq_true] at hck
      have optionIff (v : Nat) :
          v ∈ fourOpts a c ↔ ∃ x y z, move3 a 1 c x y z ∧ sg3 x y z = v := by
        simp only [fourOpts,List.mem_append,List.mem_map,List.mem_range]
        constructor
        · rintro (((⟨x,hx,rfl⟩|⟨z,hz,rfl⟩)|⟨x,hx,rfl⟩)|⟨z,hz,rfl⟩)
          · exact ⟨x,0,c,⟨by omega,by omega,le_rfl,Or.inr rfl,by omega⟩,sg3_zero_middle x c⟩
          · exact ⟨a,0,z,⟨le_rfl,by omega,by omega,Or.inl rfl,by omega⟩,sg3_zero_middle a z⟩
          · exact ⟨x,1,c,⟨hx.le,le_rfl,le_rfl,Or.inr rfl,by omega⟩,
              ih _ (by omega) x c rfl (by omega) hc⟩
          · exact ⟨a,1,z,⟨le_rfl,le_rfl,hz.le,Or.inl rfl,by omega⟩,
              ih _ (by omega) a z rfl ha (by omega)⟩
        · rintro ⟨x,y,z,⟨hx,hy,hz,hfix,hsum⟩,hv⟩
          rcases (show y = 0 ∨ y = 1 by omega) with rfl|rfl
          · rw [sg3_zero_middle] at hv
            rcases hfix with rfl|rfl
            · exact Or.inl (Or.inl (Or.inr ⟨z,by omega,hv⟩))
            · exact Or.inl (Or.inl (Or.inl ⟨x,by omega,hv⟩))
          · have hh := ih (x+z) (by omega) x z rfl (by omega) (by omega)
            rw [hh] at hv
            rcases hfix with rfl|rfl
            · exact Or.inr ⟨z,by omega,hv⟩
            · exact Or.inl (Or.inr ⟨x,by omega,hv⟩)
      apply CNDyadicPeriod.mex_unique (p := fun v => v ∈ fourOpts a c)
      · constructor
        · intro h
          obtain ⟨x,y,z,hm,hg⟩ := (optionIff _).mp h
          exact sg3_game.lt_of_hit hm hg
        · intro k hk
          exact (optionIff k).mpr (sg3_game.hit_of_lt hk)
      · constructor
        · simpa using hck.1
        · intro k hk
          simpa using hck.2 k (List.mem_range.mpr hk)
  exact he (a+c) a c rfl ha hc

set_option maxRecDepth 10000 in
theorem sg3_quartuple_target : sg3 11 1 40 = 52 := by
  rw [fourExact 11 40 (by decide) (by decide)]
  decide

set_option maxRecDepth 10000 in
theorem sg3_seed_six_ten : sg3 6 1 10 = 13 := by
  rw [fourExact 6 10 (by decide) (by decide)]
  decide

#print axioms sg3_seed_six_ten
#print axioms sg3_quartuple_target
end NimSeven

namespace NimSeven
theorem sg3_six_one_periodic_ge1 (m : Nat) (hm : 1 ≤ m) :
    sg3 6 1 (8*m+2) = 8*m+5 := by
  by_cases h : m = 1
  · subst m
    exact sg3_seed_six_ten
  · exact sg3_six_one_periodic m (by omega)
end NimSeven

namespace CNPadding
open NimSeven
theorem explicit7_scale_transfer_ge1 (t m : ℕ) (ht : 2 ≤ t) (hm : 1 ≤ m)
    (hrow : sg3 (3*t-1) 1 (t*(8*m+2)) = 3*t+t*(8*m+2)) :
    let a := state7 0 6 1 (8*m+2) 0 (8*m+5) 0
    sg weight7 move7 a = 0 ∧ 0 < sg weight7 move7 (fun j => t * a j) := by
  refine ⟨?_, ?_⟩
  · exact singleton_split_loses7 6 1 (8*m+2) (8*m+5) (sg3_six_one_periodic_ge1 m hm)
  · let a := state7 0 6 1 (8*m+2) 0 (8*m+5) 0
    let b := state7 0 (3*t-1) 1 (t*(8*m+2)) 0 (t*(8*m+5)) 0
    change 0 < sg weight7 move7 (fun j => t * a j)
    have hmul : (fun j => t * a j) =
        state7 0 (t*6) t (t*(8*m+2)) 0 (t*(8*m+5)) 0 := by
      funext j
      fin_cases j <;> simp [a,state7]
    have hmove : move7 (fun j => t * a j) b := by
      rw [hmul]
      refine ⟨?_, ?_, 1, ?_⟩
      · intro j
        fin_cases j <;> simp [b,state7] <;> omega
      · change 0+(3*t-1)+1+t*(8*m+2)+0+t*(8*m+5)+0 <
          0+t*6+t+t*(8*m+2)+0+t*(8*m+5)+0
        omega
      · intro j hj hj'
        fin_cases j
        all_goals first | rfl | exact (hj (by decide)).elim | exact (hj' (by decide)).elim
    have he : 3*t+t*(8*m+2) = t*(8*m+5) := by ring
    have hb : sg weight7 move7 b = 0 :=
      singleton_split_loses7 _ _ _ _ (hrow.trans he)
    by_contra! hn
    have hz : sg weight7 move7 (fun j => t * a j) = 0 := by omega
    exact (losing7_iff _).mp hz ⟨b,hmove,hb⟩


theorem scale_failure_all_cycles_of_pathRow_ge1
    (n t m : ℕ) (hn : 6 ≤ n) (ht : 2 ≤ t) (hm : 1 ≤ m)
    (hrow : sg3 (3*t-1) 1 (t*(8*m+2)) = 3*t+t*(8*m+2)) :
    ∃ p : Position n, Losing p ∧ ¬ Losing (fun j => t * p j) := by
  let a := state7 0 6 1 (8*m+2) 0 (8*m+5) 0
  let b := rotate7 1 a
  have hb0 : ∀ j : Fin 7, 5 ≤ j.val → b j = 0 := by
    intro j hj
    fin_cases j <;> first | rfl | simp at hj
  have hbscale0 : ∀ j : Fin 7, 5 ≤ j.val → t * b j = 0 := by
    intro j hj
    rw [hb0 j hj, Nat.mul_zero]
  have ha : sg weight7 move7 a = 0 ∧ 0 < sg weight7 move7 (fun j => t * a j) :=
    explicit7_scale_transfer_ge1 t m ht hm hrow
  have hb : sg weight7 move7 b = 0 := (sg_rotate7 1 a).trans ha.1
  have hbscale : 0 < sg weight7 move7 (fun j => t * b j) := by
    have hh : (fun j => t*b j) = rotate7 1 (fun j => t*a j) := rfl
    rw [hh, sg_rotate7]
    exact ha.2
  refine ⟨pad n b, (pad_losing_iff hn b hb0).mpr ((losing7_iff_sg b).mpr hb),?_⟩
  have hh : (fun j => t*pad n b j) = pad n (fun j => t*b j) := by
    funext j
    by_cases hj : j.val < 5 <;> simp [pad,hj]
  rw [hh,pad_losing_iff hn _ hbscale0,losing7_iff_sg]
  omega


theorem quartupling_fails_all_cycles (n : Nat) (hn : 6 ≤ n) :
    ∃ p : Position n, Losing p ∧ ¬ Losing (fun j => 4 * p j) :=
  scale_failure_all_cycles_of_pathRow_ge1 n 4 1 hn (by decide) (by decide)
    sg3_quartuple_target

#print axioms quartupling_fails_all_cycles
end CNPadding
