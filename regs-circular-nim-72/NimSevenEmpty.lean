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
