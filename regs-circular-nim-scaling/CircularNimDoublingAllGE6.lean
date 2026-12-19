/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic

open scoped BigOperators

open scoped BigOperators

namespace CN62Scale
abbrev Pos := Fin 6 → ℕ
def next (i : Fin 6) := i+1
def alter (p : Pos) (i : Fin 6) (a b : ℕ) : Pos :=
  Function.update (Function.update p i a) (next i) b
def legal (p q : Pos) : Prop :=
  ∃ i a b, a≤p i ∧ b≤p (next i) ∧ (a<p i ∨ b<p (next i)) ∧ q=alter p i a b
def moves (p : Pos) : List Pos :=
  (List.finRange 6).flatMap (fun i =>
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
private lemma next_ne (i : Fin 6) : next i ≠ i := by fin_cases i <;> decide

theorem move_total_lt {p q : Pos} (h : q∈moves p) : total q<total p := by
  obtain ⟨i,a,b,ha,hb,hh,rfl⟩ := (mem_moves p q).mp h
  unfold total
  have hin (j : Fin 6) : alter p i a b j≤p j := by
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



def u : Pos := ![3,2,3,1,2,1]
def r : Pos := ![3,1,6,2,4,2]
def top : Pos := ![3,2,6,2,4,2]
def scale (p : Pos) (c : ℕ) : Pos := fun i => c*p i

def belowR (p : Pos) : Prop := ∀ i, p i≤top i
def boxSlice (a b : ℕ) : List Pos :=
  (List.range 7).flatMap (fun c => (List.range 3).flatMap (fun d =>
  (List.range 5).flatMap (fun e => (List.range 3).map (fun f => ![a,b,c,d,e,f]))))
def box : List Pos :=
  (List.range 4).flatMap (fun a => (List.range 3).flatMap (fun b => boxSlice a b))
def indexR (p : Pos) : ℕ := p 0+4*p 1+12*p 2+84*p 3+252*p 4+1260*p 5
def cert (p : Pos) : Bool :=
  (245429631793753294196479913319550956664492703838357325714376216940604627333464955825325030232226193688506475303430419506354061938582971609004544816341889057443733062625013901763042183412201661542118428466400925818063791127807943620131747110772626404970183322359511510823042082201216279009690223298231371826215872148870613796938973046114007889199961667517006339242536939955576455969431478247828727555624045841838305373660920461214276875256296526677891459251023840628519085658375724089005704646062816493297946377123729949615030045516538466035495842123611456283802056823697578222111216905142059793832634618915270714761149265057728433386404825010068288207733334572386481918430214010397961553684779223979952285457746535177521751130852246985469059481640706275716213231443040686642781472859783442748903535861773328041809790889441326259891201021403535733436199576037711816598816137789313128045667552792495194009790356876656128476704803589222230418737336950482093497391350485190205295177298231804190656910620153686487725006738274408795737812211647386236096343776518252287460503181596548649524744939370517321508995817778133276468368036761335504897 : ℕ).testBit (indexR p)

lemma below_mem_box {p : Pos} (h : belowR p) : p ∈ box := by
  have h0 : p 0<4 := Nat.lt_succ_of_le (h 0)
  have h1 : p 1<3 := Nat.lt_succ_of_le (h 1)
  have h2 : p 2<7 := Nat.lt_succ_of_le (h 2)
  have h3 : p 3<3 := Nat.lt_succ_of_le (h 3)
  have h4 : p 4<5 := Nat.lt_succ_of_le (h 4)
  have h5 : p 5<3 := Nat.lt_succ_of_le (h 5)
  simp only [box,boxSlice,List.mem_flatMap,List.mem_map,List.mem_range]
  refine ⟨p 0,h0,p 1,h1,p 2,h2,p 3,h3,p 4,h4,p 5,h5,?_⟩
  funext j
  fin_cases j <;> rfl

lemma legal_point_le {p q : Pos} (h : legal p q) (j : Fin 6) : q j≤p j := by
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
private theorem cert_check_slice (a : Fin 4) (b : Fin 3) :
    (boxSlice a.val b.val).all (fun p => cert p == (moves p).all (fun q => !cert q)) = true := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem cert_check :
    box.all (fun p => cert p == (moves p).all (fun q => !cert q)) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [box,List.mem_flatMap,List.mem_range] at hp
  obtain ⟨a,ha,b,hb,hp⟩ := hp
  exact List.all_eq_true.mp (cert_check_slice ⟨a,ha⟩ ⟨b,hb⟩) p hp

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



theorem r_losing : Losing r := by
  have h : belowR r := by
    intro i
    fin_cases i <;> decide
  exact (cert_correct h).mp (by decide +kernel)

theorem u_losing : Losing u := by
  have h : belowR u := by
    intro i
    fin_cases i <;> decide
  exact (cert_correct h).mp (by decide +kernel)

theorem legal_two_u_r : legal (scale u 2) r := by
  refine ⟨0,3,1,by decide,by decide,by decide,?_⟩
  funext i
  fin_cases i <;> decide

theorem doubling_counterexample : Losing u ∧ ¬Losing (scale u 2) := by
  refine ⟨u_losing,?_⟩
  intro h
  exact (losing_iff_all_moves_not_losing (scale u 2)).mp h r legal_two_u_r r_losing

#print axioms doubling_counterexample
end CN62Scale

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
def boxSlice (a : ℕ) : List Pos :=
  (List.range 4).flatMap (fun b =>
  (List.range 4).flatMap (fun c => (List.range 7).flatMap (fun d =>
  (List.range 5).map (fun f => ![a,b,c,d,0,f,0]))))
def box : List Pos := (List.range 7).flatMap boxSlice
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
  simp only [box,boxSlice,List.mem_flatMap,List.mem_map,List.mem_range]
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
private theorem cert_check_slice (a : Fin 7) :
    (boxSlice a.val).all (fun p => cert p == (moves p).all (fun q => !cert q)) = true := by
  fin_cases a <;> decide +kernel

private theorem cert_check :
    box.all (fun p => cert p == (moves p).all (fun q => !cert q)) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [box,List.mem_flatMap,List.mem_range] at hp
  obtain ⟨a,ha,hp⟩ := hp
  exact List.all_eq_true.mp (cert_check_slice ⟨a,ha⟩) p hp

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

private theorem same_or_adjacent_7 (i j : Fin 7) :
    SameOrAdjacent 7 i.val j.val ↔ i = j ∨ CN72Scale.next i = j ∨ CN72Scale.next j = i := by
  unfold SameOrAdjacent
  fin_cases i <;> fin_cases j <;> decide

private theorem scale_next_ne (i : Fin 7) : CN72Scale.next i ≠ i := by
  fin_cases i <;> decide

private theorem legal_seven (p q : Position 7) : Legal p q ↔ CN72Scale.legal p q := by
  constructor
  · rintro ⟨hle,i,j,hlt,hnear,hfix⟩
    have make (v : Fin 7) (hv : q v < p v ∨ q (CN72Scale.next v) < p (CN72Scale.next v))
        (hf : ∀ k, k ≠ v → k ≠ CN72Scale.next v → q k = p k) :
        CN72Scale.legal p q := by
      refine ⟨v,q v,q (CN72Scale.next v),hle _,hle _,hv,?_⟩
      funext k
      by_cases he : k = v
      · subst k
        simp [CN72Scale.alter, (scale_next_ne v).symm]
      by_cases hn : k = CN72Scale.next v
      · subst k
        simp [CN72Scale.alter]
      simpa [CN72Scale.alter,he,hn] using hf k he hn
    rcases (same_or_adjacent_7 i j).mp hnear with rfl|h|h
    · exact make i (Or.inl hlt) (fun k hki _ => hfix k hki hki)
    · subst j
      exact make i (Or.inl hlt) hfix
    · rw [← h] at hlt
      refine make j (Or.inr hlt) ?_
      intro k hkj hki
      exact hfix k (by rwa [← h]) hkj
  · rintro ⟨i,a,b,ha,hb,hlt,rfl⟩
    have hfix (k : Fin 7) (hi : k ≠ i) (hj : k ≠ CN72Scale.next i) :
        CN72Scale.alter p i a b k = p k := by simp [CN72Scale.alter,hi,hj]
    have hvi : CN72Scale.alter p i a b i = a := by
      simp [CN72Scale.alter,(scale_next_ne i).symm]
    have hvj : CN72Scale.alter p i a b (CN72Scale.next i) = b := by
      simp [CN72Scale.alter]
    refine ⟨?_,?_⟩
    · intro k
      by_cases hki : k = i
      · rwa [hki,hvi]
      by_cases hkj : k = CN72Scale.next i
      · rwa [hkj,hvj]
      rw [hfix k hki hkj]
    · have hn := (same_or_adjacent_7 i (CN72Scale.next i)).mpr (Or.inr (Or.inl rfl))
      rcases hlt with h|h
      · exact ⟨i,CN72Scale.next i,by rwa [hvi],hn,hfix⟩
      · exact ⟨CN72Scale.next i,i,by rwa [hvj],same_symm hn,fun k hkj hki => hfix k hki hkj⟩

theorem losing_seven (p : Position 7) : Losing p ↔ CN72Scale.Losing p := by
  induction h : CN72Scale.total p using Nat.strong_induction_on generalizing p with
  | h m ih =>
    rw [losing_iff,CN72Scale.losing_iff_all_moves_not_losing]
    constructor
    · intro hp q hq hlose
      have hmq := (CN72Scale.move_total_lt ((CN72Scale.mem_moves p q).mpr hq)).trans_eq h
      exact hp q ((legal_seven p q).mpr hq) ((ih _ hmq q rfl).mpr hlose)
    · intro hp q hq hlose
      have hq' := (legal_seven p q).mp hq
      have hmq := (CN72Scale.move_total_lt ((CN72Scale.mem_moves p q).mpr hq')).trans_eq h
      exact hp q hq' ((ih _ hmq q rfl).mp hlose)

private theorem same_or_adjacent_6 (i j : Fin 6) :
    SameOrAdjacent 6 i.val j.val ↔ i = j ∨ CN62Scale.next i = j ∨ CN62Scale.next j = i := by
  unfold SameOrAdjacent
  fin_cases i <;> fin_cases j <;> decide

private theorem scale_next_six_ne (i : Fin 6) : CN62Scale.next i ≠ i := by
  fin_cases i <;> decide

private theorem legal_six (p q : Position 6) : Legal p q ↔ CN62Scale.legal p q := by
  constructor
  · rintro ⟨hle,i,j,hlt,hnear,hfix⟩
    have make (v : Fin 6) (hv : q v < p v ∨ q (CN62Scale.next v) < p (CN62Scale.next v))
        (hf : ∀ k, k ≠ v → k ≠ CN62Scale.next v → q k = p k) :
        CN62Scale.legal p q := by
      refine ⟨v,q v,q (CN62Scale.next v),hle _,hle _,hv,?_⟩
      funext k
      by_cases he : k = v
      · subst k
        simp [CN62Scale.alter, (scale_next_six_ne v).symm]
      by_cases hn : k = CN62Scale.next v
      · subst k
        simp [CN62Scale.alter]
      simpa [CN62Scale.alter,he,hn] using hf k he hn
    rcases (same_or_adjacent_6 i j).mp hnear with rfl|h|h
    · exact make i (Or.inl hlt) (fun k hki _ => hfix k hki hki)
    · subst j
      exact make i (Or.inl hlt) hfix
    · rw [← h] at hlt
      refine make j (Or.inr hlt) ?_
      intro k hkj hki
      exact hfix k (by rwa [← h]) hkj
  · rintro ⟨i,a,b,ha,hb,hlt,rfl⟩
    have hfix (k : Fin 6) (hi : k ≠ i) (hj : k ≠ CN62Scale.next i) :
        CN62Scale.alter p i a b k = p k := by simp [CN62Scale.alter,hi,hj]
    have hvi : CN62Scale.alter p i a b i = a := by
      simp [CN62Scale.alter,(scale_next_six_ne i).symm]
    have hvj : CN62Scale.alter p i a b (CN62Scale.next i) = b := by
      simp [CN62Scale.alter]
    refine ⟨?_,?_⟩
    · intro k
      by_cases hki : k = i
      · rwa [hki,hvi]
      by_cases hkj : k = CN62Scale.next i
      · rwa [hkj,hvj]
      rw [hfix k hki hkj]
    · have hn := (same_or_adjacent_6 i (CN62Scale.next i)).mpr (Or.inr (Or.inl rfl))
      rcases hlt with h|h
      · exact ⟨i,CN62Scale.next i,by rwa [hvi],hn,hfix⟩
      · exact ⟨CN62Scale.next i,i,by rwa [hvj],same_symm hn,fun k hkj hki => hfix k hki hkj⟩

theorem losing_six (p : Position 6) : Losing p ↔ CN62Scale.Losing p := by
  induction h : CN62Scale.total p using Nat.strong_induction_on generalizing p with
  | h m ih =>
    rw [losing_iff,CN62Scale.losing_iff_all_moves_not_losing]
    constructor
    · intro hp q hq hlose
      have hmq := (CN62Scale.move_total_lt ((CN62Scale.mem_moves p q).mpr hq)).trans_eq h
      exact hp q ((legal_six p q).mpr hq) ((ih _ hmq q rfl).mpr hlose)
    · intro hp q hq hlose
      have hq' := (legal_six p q).mp hq
      have hmq := (CN62Scale.move_total_lt ((CN62Scale.mem_moves p q).mpr hq')).trans_eq h
      exact hp q hq' ((ih _ hmq q rfl).mp hlose)

def pad (n : ℕ) (p : Position 7) : Position n :=
  fun i => if h : i.val < 6 then p ⟨i.val,by omega⟩ else 0

def unpad (n : ℕ) (hn : 7 ≤ n) (p : Position n) : Position 7 :=
  fun i => if h : i.val < 6 then p ⟨i.val,by omega⟩ else 0

private lemma pad_unpad {n : ℕ} (hn : 7 ≤ n) (p : Position n)
    (hp : ∀ i : Fin n, 6 ≤ i.val → p i = 0) :
    pad n (unpad n hn p) = p := by
  funext i
  by_cases h : i.val < 6
  · simp [unpad,pad,h]
  · simp [pad,h,hp i (by omega)]


private lemma near_congr {m n i j : ℕ} (hm : 7 ≤ m) (hn : 7 ≤ n)
    (hi : i < 6) (hj : j < 6) :
    SameOrAdjacent m i j ↔ SameOrAdjacent n i j := by
  unfold SameOrAdjacent
  omega

private lemma legal_transport {m n : ℕ} (hm : 7 ≤ m) (hn : 7 ≤ n)
    {p q : Position m} {a b : Position n}
    (hp0 : ∀ i : Fin m, 6 ≤ i.val → p i=0)
    (ha0 : ∀ i : Fin n, 6 ≤ i.val → a i=0)
    (hb0 : ∀ i : Fin n, 6 ≤ i.val → b i=0)
    (hp : ∀ (k : ℕ) (_ : k < 6), p ⟨k,by omega⟩ = a ⟨k,by omega⟩)
    (hq : ∀ (k : ℕ) (_ : k < 6), q ⟨k,by omega⟩ = b ⟨k,by omega⟩)
    (h : Legal p q) : Legal a b := by
  obtain ⟨hle,i,j,hlt,hnear,hfix⟩ := h
  have hi : i.val < 6 := by
    by_contra! hng
    rw [hp0 i hng] at hlt
    omega
  let i' : Fin n := ⟨i.val,by omega⟩
  have hlti : b i' < a i' := by
    rw [← hp i.val hi,← hq i.val hi]
    exact hlt
  refine ⟨?_,?_⟩
  · intro k
    by_cases hk : k.val < 6
    · rw [← hp k.val hk,← hq k.val hk]
      exact hle _
    · rw [ha0 k (by omega),hb0 k (by omega)]
  by_cases hj : j.val < 6
  · let j' : Fin n := ⟨j.val,by omega⟩
    have hn' : SameOrAdjacent n i'.val j'.val := (near_congr hm hn hi hj).mp hnear
    refine ⟨i',j',hlti,hn',?_⟩
    intro k hki hkj
    by_cases hk : k.val < 6
    · rw [← hp k.val hk,← hq k.val hk]
      apply hfix
      · exact fun he => hki (Fin.ext (congrArg (@Fin.val m) he))
      · exact fun he => hkj (Fin.ext (congrArg (@Fin.val m) he))
    · rw [ha0 k (by omega),hb0 k (by omega)]
  · refine ⟨i',i',hlti,Or.inl rfl,?_⟩
    intro k hki _
    by_cases hk : k.val < 6
    · rw [← hp k.val hk,← hq k.val hk]
      apply hfix
      · exact fun he => hki (Fin.ext (congrArg (@Fin.val m) he))
      · exact fun he => hj (congrArg (@Fin.val m) he ▸ hk)
    · rw [ha0 k (by omega),hb0 k (by omega)]

private lemma stuck_zero {n : ℕ} {p q : Position n}
    (hp : ∀ i : Fin n, 6 ≤ i.val → p i = 0) (h : Legal p q) :
    ∀ i : Fin n, 6 ≤ i.val → q i = 0 := by
  intro i hi
  have hh := h.1 i
  rw [hp i hi] at hh
  omega

private lemma beyond_six (p : Position 7) (hp : p 6 = 0) :
    ∀ i : Fin 7, 6 ≤ i.val → p i = 0 := by
  intro i hi
  rw [show i = 6 from Fin.ext (by simpa using show i.val=6 by omega)]
  exact hp

private lemma pad_zero {n : ℕ} (p : Position 7) :
    ∀ i : Fin n, 6 ≤ i.val → pad n p i = 0 := by
  intro i hi
  simp [pad,show ¬ i.val < 6 by omega]

theorem pad_legal_iff {n : ℕ} (hn : 7 ≤ n) (p q : Position 7)
    (hp : p 6 = 0) (hq : q 6 = 0) :
    Legal (pad n p) (pad n q) ↔ Legal p q := by
  constructor
  · apply legal_transport hn (by decide) (pad_zero p) (beyond_six p hp) (beyond_six q hq)
    · intro k hk
      simp [pad,hk]
    · intro k hk
      simp [pad,hk]
  · apply legal_transport (by decide) hn (beyond_six p hp) (pad_zero p) (pad_zero q)
    · intro k hk
      simp [pad,hk]
    · intro k hk
      simp [pad,hk]

theorem pad_losing_iff {n : ℕ} (hn : 7 ≤ n) (p : Position 7)
    (hp : p 6 = 0) : Losing (pad n p) ↔ Losing p := by
  induction htot : total p using Nat.strong_induction_on generalizing p with
  | h m ih =>
    rw [losing_iff,losing_iff]
    constructor
    · intro h q hq hqLose
      have hq0 := stuck_zero (beyond_six p hp) hq 6 (by decide)
      have hnq := (pad_legal_iff hn p q hp hq0).mpr hq
      have hlt := (decrease hq).trans_eq htot
      exact h _ hnq ((ih _ hlt q hq0 rfl).mpr hqLose)
    · intro h q hq hqLose
      let q' := unpad n hn q
      have hzero : q' 6 = 0 := by rfl
      have hqpad : pad n q' = q := pad_unpad hn q (stuck_zero (pad_zero p) hq)
      have hl : Legal p q' := (pad_legal_iff hn p q' hp hzero).mp (by rwa [hqpad])
      have hlt := (decrease hl).trans_eq htot
      exact h _ hl ((ih _ hlt q' hzero rfl).mp (by rwa [hqpad]))

/-- For every cycle of at least seven heaps there is a losing position whose
doubling is winning. The displayed witness has no tokens beyond index five. -/
theorem doubling_counterexample_all_cycles (n : ℕ) (hn : 7 ≤ n) :
    ∃ p : Position n, Losing p ∧ ¬ Losing (fun i => 2*p i) := by
  have hu0 : CN72Scale.u 6 = 0 := by decide
  have hs0 : CN72Scale.scale CN72Scale.u 2 6 = 0 := by decide
  obtain ⟨hu,hnu⟩ := CN72Scale.doubling_counterexample
  refine ⟨pad n CN72Scale.u, (pad_losing_iff hn _ hu0).mpr ((losing_seven _).mpr hu), ?_⟩
  have hpad : (fun i => 2 * pad n CN72Scale.u i) = pad n (CN72Scale.scale CN72Scale.u 2) := by
    funext i
    by_cases hi : i.val < 6 <;> simp [pad,CN72Scale.scale,hi]
  rw [hpad,pad_losing_iff hn _ hs0,losing_seven]
  exact hnu

#print axioms doubling_counterexample_all_cycles
/-- Forward doubling invariance fails on every fixed circular adjacent-pair game
with at least six heaps. The six-heap case is a separate witness. -/
theorem doubling_counterexample_every_n_ge_six (n : ℕ) (hn : 6 ≤ n) :
    ∃ p : Position n, Losing p ∧ ¬ Losing (fun i => 2*p i) := by
  by_cases h : n = 6
  · subst n
    obtain ⟨hp, hnLose⟩ := CN62Scale.doubling_counterexample
    refine ⟨CN62Scale.u, (losing_six _).mpr hp, ?_⟩
    exact fun h => hnLose ((losing_six _).mp h)
  · exact doubling_counterexample_all_cycles n (by omega)

#print axioms doubling_counterexample_every_n_ge_six

end CNPadding
