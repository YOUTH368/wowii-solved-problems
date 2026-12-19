/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic

open scoped BigOperators

namespace CN72Scale
abbrev Pos := Fin 7 → ℕ
def next (i : Fin 7) := i+1
def alter (p : Pos) (i : Fin 7) (a b : ℕ) : Pos :=
  Function.update (Function.update p i a) (next i) b
def legal (p q : Pos) : Prop :=
  ∃ i a b, a≤p i ∧ b≤p (next i) ∧ (a<p i ∨ b<p (next i)) ∧ q=alter p i a b
def moves (p : Pos) : List Pos :=
  (List.finRange 7).flatMap (fun i =>
    (List.range (p i+1)).flatMap (fun a =>
      (List.range (p (next i)+1)).filterMap (fun b =>
        if a<p i ∨ b<p (next i) then some (alter p i a b) else none)))

theorem mem_moves (p q : Pos) : q ∈ moves p ↔ legal p q := by
  simp only [moves,List.mem_flatMap,List.mem_finRange,true_and,List.mem_range,
    List.mem_filterMap,Nat.lt_succ_iff,legal]
  constructor
  · rintro ⟨i,a,ha,b,hb,hm⟩
    split_ifs at hm with hh
    · exact ⟨i,a,b,ha,hb,hh,by simp_all⟩
  · rintro ⟨i,a,b,ha,hb,hh,rfl⟩
    exact ⟨i,a,ha,b,hb,by simp [hh]⟩

def total (p : Pos) := ∑ i, p i
private lemma next_ne (i : Fin 7) : next i ≠ i := by fin_cases i <;> decide

theorem move_total_lt {p q : Pos} (h : q∈moves p) : total q<total p := by
  obtain ⟨i,a,b,ha,hb,hh,rfl⟩ := (mem_moves p q).mp h
  unfold total
  have hin (j : Fin 7) : alter p i a b j≤p j := by
    by_cases hji : j=i
    · subst j
      simpa [alter,(next_ne i).symm] using ha
    by_cases hjn : j=next i
    · subst j
      simpa [alter] using hb
    simp [alter,hji,hjn]
  apply Finset.sum_lt_sum (fun i _ => hin i)
  rcases hh with hl|hl
  · exact ⟨i,Finset.mem_univ _,by simpa [alter,(next_ne i).symm] using hl⟩
  · exact ⟨next i,Finset.mem_univ _,by simpa [alter] using hl⟩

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


def u : Pos := ![3,2,2,3,0,2,0]
def r : Pos := ![6,3,3,6,0,4,0]
def scale (p : Pos) (c : ℕ) : Pos := fun i => c*p i

def belowR (p : Pos) : Prop := ∀ i, p i≤r i
def box : List Pos :=
  (List.range 7).flatMap (fun a => (List.range 4).flatMap (fun b =>
  (List.range 4).flatMap (fun c => (List.range 7).flatMap (fun d =>
  (List.range 5).map (fun f => ![a,b,c,d,0,f,0])))))
def indexR (p : Pos) : ℕ := p 0+7*p 1+28*p 2+112*p 3+784*p 5
def cert (p : Pos) : Bool :=
  (5451964357525655135795938460841249847444254208518238745019441900715114951574835315116297166530432970000298023466642346183781581669731625312132539119423078245518230079446278233936396603772053555204344230282344685375448306712528123905850820926230506770396784178426090797857303488278012047416374744794210654941562818189290933734229774721745101769477406524913273530832322906352378528199574442451572347003029871120011272017041942741156625071917880345238064878121296230305852485652621497027082142319413228207280888132625742936369612410386294348323654084567308751201008740130494529552370215683514419244024081397551940797460669356965477833765408979255752981575331007522463881959576024893175500863622306333639258557968050789251998077491331476424155910940411889508267682800539375726949286854169419592885980511844715884102451411738025992357732999978444257411762673958648352488451766601764983295713890512131111579511643247448971540386766334055569195672776596640845417684177616451387519301693842969483795539262507415438461376918052291185415299887219551865143220263516359893553145114661275899712689712067063839768277028775261701429691021464591233725958995101530520285225078299035111679774949377 : ℕ).testBit (indexR p)

lemma below_mem_box {p : Pos} (h : belowR p) : p ∈ box := by
  have h4 : p 4=0 := by simpa [r] using h 4
  have h6 : p 6=0 := by simpa [r] using h 6
  have h0 : p 0<7 := Nat.lt_succ_of_le (h 0)
  have h1 : p 1<4 := Nat.lt_succ_of_le (h 1)
  have h2 : p 2<4 := Nat.lt_succ_of_le (h 2)
  have h3 : p 3<7 := Nat.lt_succ_of_le (h 3)
  have h5 : p 5<5 := Nat.lt_succ_of_le (h 5)
  simp only [box,List.mem_flatMap,List.mem_map,List.mem_range]
  refine ⟨p 0,h0,p 1,h1,p 2,h2,p 3,h3,p 5,h5,?_⟩
  funext j
  fin_cases j <;> simp [h4,h6]

lemma legal_point_le {p q : Pos} (h : legal p q) (j : Fin 7) : q j≤p j := by
  obtain ⟨i,a,b,ha,hb,_,rfl⟩ := h
  by_cases hji : j=i
  · subst j
    simpa [alter,(next_ne i).symm] using ha
  by_cases hjn : j=next i
  · subst j
    simpa [alter] using hb
  simp [alter,hji,hjn]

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


theorem r_losing : Losing r := (cert_correct (fun _ => le_rfl)).mp (by decide +kernel)

theorem u_losing : Losing u := by
  have h : belowR u := by
    intro i
    fin_cases i <;> decide
  exact (cert_correct h).mp (by decide +kernel)

theorem legal_two_u_r : legal (scale u 2) r := by
  refine ⟨1,3,3,by decide,by decide,by decide,?_⟩
  funext i
  fin_cases i <;> decide

theorem doubling_counterexample : Losing u ∧ ¬Losing (scale u 2) := by
  refine ⟨u_losing,?_⟩
  intro h
  exact (losing_iff_all_moves_not_losing (scale u 2)).mp h r legal_two_u_r r_losing

#print axioms doubling_counterexample
end CN72Scale
