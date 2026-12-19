/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic

open scoped BigOperators

namespace SimplicialDoubling
abbrev Pos := Fin 6 → ℕ
def edges : List (Fin 6 × Fin 6) := [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(2,3)]
def alter (p : Pos) (i j : Fin 6) (a b : ℕ) : Pos :=
  Function.update (Function.update p i a) j b
def legal (p q : Pos) : Prop :=
  ∃ i j a b, (i,j) ∈ edges ∧ a≤p i ∧ b≤p j ∧ (a<p i ∨ b<p j) ∧ q=alter p i j a b
def moves (p : Pos) : List Pos :=
  edges.flatMap (fun (i,j) =>
    (List.range (p i+1)).flatMap (fun a =>
      (List.range (p j+1)).filterMap (fun b =>
        if a<p i ∨ b<p j then some (alter p i j a b) else none)))

theorem mem_moves (p q : Pos) : q ∈ moves p ↔ legal p q := by
  simp only [moves,List.mem_flatMap,List.mem_range,
    List.mem_filterMap,Nat.lt_succ_iff,legal]
  constructor
  · rintro ⟨⟨i,j⟩,he,a,ha,b,hb,hm⟩
    split_ifs at hm with hh
    · exact ⟨i,j,a,b,he,ha,hb,hh,by simp_all⟩
  · rintro ⟨i,j,a,b,he,ha,hb,hh,rfl⟩
    exact ⟨(i,j),he,a,ha,b,hb,by simp [hh]⟩

def total (p : Pos) := ∑ i, p i
private lemma edge_ne {i j : Fin 6} (h : (i,j) ∈ edges) : j ≠ i := by
  fin_cases i <;> fin_cases j <;> simp_all [edges]

theorem move_total_lt {p q : Pos} (h : q∈moves p) : total q<total p := by
  obtain ⟨i,j,a,b,he,ha,hb,hh,rfl⟩ := (mem_moves p q).mp h
  unfold total
  have hin (t : Fin 6) : alter p i j a b t≤p t := by
    by_cases hji : t=i
    · subst t
      simpa [alter,(edge_ne he).symm] using ha
    by_cases hjn : t=j
    · subst t
      simpa [alter] using hb
    simp [alter,hji,hjn]
  apply Finset.sum_lt_sum (fun i _ => hin i)
  rcases hh with hl|hl
  · exact ⟨i,Finset.mem_univ _,by simpa [alter,(edge_ne he).symm] using hl⟩
  · exact ⟨j,Finset.mem_univ _,by simpa [alter] using hl⟩

def loseFuel : Nat → Pos → Bool
  | 0,_ => true
  | n+1,p => (moves p).all (fun q => !(loseFuel n q))

private theorem fuel_step (n : ℕ) (p : Pos) (ht : total p≤n) :
    loseFuel (n+1) p = loseFuel n p := by
  induction n generalizing p with
  | zero =>
    have hEmpty : moves p = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q h
      have := move_total_lt h
      omega
    simp [loseFuel,hEmpty]
  | succ n ih =>
    change (moves p).all (fun q => !loseFuel (n+1) q) = (moves p).all (fun q => !loseFuel n q)
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    apply forall_congr'
    intro q
    by_cases hh : q ∈ moves p
    · simp only [hh,true_implies]
      rw [ih q (by have := move_total_lt hh; omega)]
    · simp [hh]

def Losing (p : Pos) : Prop := loseFuel (total p) p = true

theorem losing_iff_all_moves_not_losing (p : Pos) : Losing p ↔ ∀ q, legal p q → ¬ Losing q := by
  have ht (q : Pos) (n : ℕ) (hh : total q ≤ n) :
      loseFuel n q = loseFuel (total q) q := by
    induction n with
    | zero => rw [show total q=0 by omega]
    | succ n ih =>
      by_cases h : total q≤n
      · rw [fuel_step n q h,ih h]
      · have : total q=n+1 := by omega
        rw [this]
  unfold Losing
  rw [← fuel_step (total p) p le_rfl,loseFuel,List.all_eq_true]
  constructor
  · intro h q hq
    have hm := (mem_moves p q).mpr hq
    have hh := h q hm
    rw [ht q (total p) (move_total_lt hm).le] at hh
    simpa using hh
  · intro h q hq
    have hh := h q ((mem_moves p q).mp hq)
    rw [ht q (total p) (move_total_lt hq).le]
    simpa using hh


lemma legal_point_le {p q : Pos} (h : legal p q) (t : Fin 6) : q t≤p t := by
  obtain ⟨i,j,a,b,he,ha,hb,_,rfl⟩ := h
  by_cases hji : t=i
  · subst t
    simpa [alter,(edge_ne he).symm] using ha
  by_cases hjn : t=j
  · subst t
    simpa [alter] using hb
  simp [alter,hji,hjn]


def p : Pos := fun _ => 1
def doubled : Pos := fun _ => 2
def r : Pos := ![0,1,1,1,1,1]
def belowR (p : Pos) : Prop := ∀ i, p i≤2

def box : List Pos :=
  (List.range 3).flatMap (fun a => (List.range 3).flatMap (fun b =>
  (List.range 3).flatMap (fun c => (List.range 3).flatMap (fun d =>
  (List.range 3).flatMap (fun e => (List.range 3).map (fun f => ![a,b,c,d,e,f]))))))
def indexR (p : Pos) : ℕ := p 0+3*p 1+9*p 2+27*p 3+81*p 4+243*p 5
def cert (p : Pos) : Bool :=
  (1467163501986432900231017333817712961290902839641175467618570615156420581715598829223031669876800353251587158361565828979709955253118315196419047761601320020900109642866113719487487403168422948708472225388829941381988625 : ℕ).testBit (indexR p)

lemma below_mem_box {p : Pos} (h : belowR p) : p ∈ box := by
  have hh (i : Fin 6) : p i < 3 := Nat.lt_succ_of_le (h i)
  simp only [box,List.mem_flatMap,List.mem_map,List.mem_range]
  refine ⟨p 0,hh 0,p 1,hh 1,p 2,hh 2,p 3,hh 3,p 4,hh 4,p 5,hh 5,?_⟩
  funext j
  fin_cases j <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cert_check :
    box.all (fun p => cert p == (moves p).all (fun q => !cert q)) = true := by
  decide +kernel

lemma cert_correct {p : Pos} (hp : belowR p) : cert p = true ↔ Losing p := by
  have main (n : ℕ) : ∀ p, total p=n → belowR p → (cert p=true ↔ Losing p) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hn hp
      have hc := List.all_eq_true.mp cert_check p (below_mem_box hp)
      have ht : cert p = (moves p).all (fun q => !cert q) := by simpa using hc
      rw [ht,List.all_eq_true,losing_iff_all_moves_not_losing]
      constructor
      · intro h q hq
        have hm := (mem_moves p q).mpr hq
        have hcl : belowR q := fun i => (legal_point_le hq i).trans (hp i)
        have hr := (move_total_lt hm).trans_eq hn
        have hh : ¬ cert q=true := by simpa using h q hm
        exact fun hqn => hh ((ih _ hr q rfl hcl).mpr hqn)
      · intro h q hm
        have hq := (mem_moves p q).mp hm
        have hcl : belowR q := fun i => (legal_point_le hq i).trans (hp i)
        have hr := (move_total_lt hm).trans_eq hn
        have hh : ¬ cert q=true := fun he => h q hq ((ih _ hr q rfl hcl).mp he)
        simpa using hh
  exact main _ p rfl hp



theorem doubled_losing : Losing doubled :=
  (cert_correct (fun _ => le_rfl)).mp (by decide +kernel)

theorem r_losing : Losing r := by
  have h : belowR r := by
    intro i
    fin_cases i <;> decide
  exact (cert_correct h).mp (by decide +kernel)

theorem legal_p_r : legal p r := by
  refine ⟨0,2,0,1,by decide,by decide,by decide,by decide,?_⟩
  funext i
  fin_cases i <;> decide

theorem reverse_doubling_counterexample : Losing (fun i => 2*p i) ∧ ¬Losing p :=
  ⟨doubled_losing,fun h => (losing_iff_all_moves_not_losing p).mp h r legal_p_r r_losing⟩

theorem legal_doubled_twice_r : legal doubled (fun i => 2*r i) := by
  refine ⟨0,2,0,2,by decide,by decide,by decide,by decide,?_⟩
  funext i
  fin_cases i <;> decide

theorem forward_doubling_counterexample : Losing r ∧ ¬Losing (fun i => 2*r i) :=
  ⟨r_losing,(losing_iff_all_moves_not_losing doubled).mp doubled_losing _ legal_doubled_twice_r⟩

#print axioms reverse_doubling_counterexample
#print axioms forward_doubling_counterexample
end SimplicialDoubling
