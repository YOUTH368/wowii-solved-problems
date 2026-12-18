import EvenMiddleRaw
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
namespace MiddleZ
noncomputable section
def ev : List ℤ → ℝ → ℝ
 | [], _ => 0
 | c::cs, x => (c:ℝ)+x*ev cs x
@[simp] theorem ev_add (p q : List ℤ) (x : ℝ) : ev (add p q) x=ev p x+ev q x := by
 induction p generalizing q with
 | nil => simp [add,ev]
 | cons a p ih => cases q with
   | nil => simp [add,ev]
   | cons b q => simp [add,ev,ih]; ring
@[simp] theorem ev_sc (p : List ℤ) (a : ℤ) (x : ℝ) : ev (sc a p) x=(a:ℝ)*ev p x := by
 induction p with
 | nil => simp [sc,ev]
 | cons c cs ih =>
   simp only [sc,List.map_cons,ev,Int.cast_mul] at ih ⊢
   rw [ih]; ring
@[simp] theorem ev_lin (p : List ℤ) (a b : ℤ) (x : ℝ) :
    ev (lin a b p) x = ((a:ℝ)+b*x)*ev p x := by
 simp only [lin,ev_add,ev_sc,ev,Int.cast_zero]; ring
theorem hom_sound (p : List ℤ) (a b d : ℤ) (hd : 0 < d) (z : ℝ) (hz : 0 ≤ z) :
    (d:ℝ)*(1+z)*ev (hom a b d p).1 z =
      ev (hom a b d p).2 z * ev p (((a:ℝ)+b*z)/((d:ℝ)*(1+z))) ∧
      0 < ev (hom a b d p).2 z := by
 have hdR : (0:ℝ)<d := by exact_mod_cast hd
 have hD : 0 < (d:ℝ)*(1+z) := by positivity
 induction p with
 | nil => simp [hom,ev]
 | cons c cs ih =>
   change (d:ℝ)*(1+z)*ev (add (sc c (hom a b d cs).2) (lin a b (hom a b d cs).1)) z = _ ∧ _
   change _ = ev (lin d d (hom a b d cs).2) z *
      ev (c::cs) (((a:ℝ)+b*z)/((d:ℝ)*(1+z))) ∧ 0 < ev (lin d d (hom a b d cs).2) z
   simp only [ev_add,ev_sc,ev_lin,ev]
   have hline : (d:ℝ)+d*z=(d:ℝ)*(1+z) := by ring
   rw [hline]
   refine ⟨?_,mul_pos hD ih.2⟩
   calc
    _ = (d:ℝ)*(1+z)*(c:ℝ)*ev (hom a b d cs).2 z +
      ((a:ℝ)+b*z)*((d:ℝ)*(1+z)*ev (hom a b d cs).1 z) := by ring
    _ = _ := by rw [ih.1]; field_simp
theorem ev_nonneg (p : List ℤ) (z : ℝ) (hz : 0≤z)
    (hc : p.all (fun x => decide (0≤x)) = true) : 0≤ev p z := by
 induction p with
 | nil => simp [ev]
 | cons c cs ih =>
   simp only [List.all_cons,Bool.and_eq_true] at hc
   exact add_nonneg (by exact_mod_cast of_decide_eq_true hc.1) (mul_nonneg hz (ih hc.2))
theorem check_sound_open_right (p : List ℤ) (a b d : ℤ) (hd : 0<d)
    (h : checks p a b d = true) (x : ℝ)
    (hx : (a:ℝ)/d ≤ x) (hy : x < (b:ℝ)/d) : 0 ≤ ev p x := by
 have hdR : (0:ℝ)<d := by exact_mod_cast hd
 let z := ((d:ℝ)*x-a)/(b-(d:ℝ)*x)
 have hx' := (div_le_iff₀ hdR).mp hx
 have hy' := (lt_div_iff₀ hdR).mp hy
 have hden : 0 < (b:ℝ)-(d:ℝ)*x := by linarith
 have hz : 0≤z := div_nonneg (by linarith) hden.le
 have hH := hom_sound p a b d hd z hz
 have hI : ((a:ℝ)+b*z)/((d:ℝ)*(1+z))=x := by
   apply (div_eq_iff (show (d:ℝ)*(1+z)≠0 by positivity)).2
   dsimp [z]
   field_simp [ne_of_gt hden]
   ring
 rw [hI] at hH
 have hp := ev_nonneg (hom a b d p).1 z hz h
 apply nonneg_of_mul_nonneg_right _ hH.2
 rw [← hH.1]
 exact mul_nonneg (by positivity) hp
theorem ev_cont (p : List ℤ) : Continuous (ev p) := by
  induction p with
  | nil => simpa [ev] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  | cons c cs ih =>
    simp only [ev]
    fun_prop
theorem checks_sound (p : List ℤ) (a b d : ℤ) (hd : 0<d) (hab : a<b)
    (h : checks p a b d = true) (x : ℝ)
    (hx : x ∈ Set.Icc ((a:ℝ)/d) ((b:ℝ)/d)) : 0 ≤ ev p x := by
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hLT : (a:ℝ)/d < (b:ℝ)/d := div_lt_div_of_pos_right (by exact_mod_cast hab) hdR
  have hs : Set.Ico ((a:ℝ)/d) ((b:ℝ)/d) ⊆ {x | 0 ≤ ev p x} :=
    fun _ hmem => check_sound_open_right p a b d hd h _ hmem.1 hmem.2
  have H := closure_minimal hs (isClosed_le continuous_const (ev_cont p))
  rw [closure_Ico hLT.ne] at H
  exact H hx
#print axioms checks_sound
end
end MiddleZ

namespace MiddleZ

def evR {R : Type*} [CommRing R] (p : List Int) (z : R) : R :=
  match p with
  | [] => 0
  | c::cs => (c:R)+z*evR cs z

@[simp] theorem evR_real (p : List Int) (z : ℝ) : evR p z = ev p z := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp [evR,ev,ih]

theorem ev_transformStep {R : Type*} [CommRing R]
    (a b d c : Int) (p : List (Int×Int)) (prev : Int×Int) (z : R) :
    evR ((transformStep a b d c prev p).map Prod.fst) z =
      (c:R)*evR (p.map Prod.snd) z+((a:R)+b*z)*evR (p.map Prod.fst) z+(b:R)*prev.1 ∧
    evR ((transformStep a b d c prev p).map Prod.snd) z =
      (d:R)*(1+z)*evR (p.map Prod.snd) z+(d:R)*prev.2 := by
  induction p generalizing prev with
  | nil => simp [transformStep,evR,Int.cast_mul]
  | cons x xs ih =>
    have h := ih x
    constructor
    · simp only [transformStep,List.map_cons,evR,h.1,Int.cast_add,Int.cast_mul]
      ring
    · simp only [transformStep,List.map_cons,evR,h.2,Int.cast_add,Int.cast_mul]
      ring

theorem homFast_sound (p : List Int) (a b d : Int) (hd : 0<d) (z : ℝ) (hz : 0≤z) :
    (d:ℝ)*(1+z)*ev ((homFast a b d p).map Prod.fst) z =
      ev ((homFast a b d p).map Prod.snd) z * ev p (((a:ℝ)+b*z)/((d:ℝ)*(1+z))) ∧
    0 < ev ((homFast a b d p).map Prod.snd) z := by
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hD : 0 < (d:ℝ)*(1+z) := by positivity
  induction p with
  | nil => simp [homFast,ev]
  | cons c cs ih =>
    have h := ev_transformStep a b d c (homFast a b d cs) (0,0) z
    simp only [evR_real,Int.cast_zero,mul_zero,add_zero] at h
    change (d:ℝ)*(1+z)*ev ((transformStep a b d c (0,0) (homFast a b d cs)).map Prod.fst) z =
      ev ((transformStep a b d c (0,0) (homFast a b d cs)).map Prod.snd) z *
      ev (c::cs) (((a:ℝ)+b*z)/((d:ℝ)*(1+z))) ∧
      0 < ev ((transformStep a b d c (0,0) (homFast a b d cs)).map Prod.snd) z
    rw [h.1,h.2,ev]
    refine ⟨?_,mul_pos hD ih.2⟩
    calc
      _ = (d:ℝ)*(1+z)*(c:ℝ)*ev ((homFast a b d cs).map Prod.snd) z +
          ((a:ℝ)+b*z)*((d:ℝ)*(1+z) * ev ((homFast a b d cs).map Prod.fst) z) := by ring
      _ = _ := by rw [ih.1]; field_simp

theorem checkFast_sound_open_right (p : List Int) (a b d : Int) (hd : 0<d)
    (h : checkFast p a b d = true) (x : ℝ)
    (hx : (a:ℝ)/d ≤ x) (hy : x < (b:ℝ)/d) : 0 ≤ ev p x := by
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  let z := ((d:ℝ)*x-a)/(b-(d:ℝ)*x)
  have hx' := (div_le_iff₀ hdR).mp hx
  have hy' := (lt_div_iff₀ hdR).mp hy
  have hden : 0 < (b:ℝ)-(d:ℝ)*x := by linarith
  have hz : 0≤z := div_nonneg (by linarith) hden.le
  have hH := homFast_sound p a b d hd z hz
  have hI : ((a:ℝ)+b*z)/((d:ℝ)*(1+z))=x := by
    apply (div_eq_iff (show (d:ℝ)*(1+z)≠0 by positivity)).2
    dsimp [z]
    field_simp [ne_of_gt hden]
    ring
  rw [hI] at hH
  have hcheck : ((homFast a b d p).map Prod.fst).all (fun q => decide (0≤q)) = true := by
    rw [List.all_map]
    exact h
  have hp := ev_nonneg ((homFast a b d p).map Prod.fst) z hz hcheck
  apply nonneg_of_mul_nonneg_right _ hH.2
  rw [← hH.1]
  exact mul_nonneg (by positivity) hp

theorem checkFast_sound (p : List Int) (a b d : Int) (hd : 0<d) (hab : a<b)
    (h : checkFast p a b d = true) (x : ℝ)
    (hx : x ∈ Set.Icc ((a:ℝ)/d) ((b:ℝ)/d)) : 0 ≤ ev p x := by
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hLT : (a:ℝ)/d < (b:ℝ)/d := div_lt_div_of_pos_right (by exact_mod_cast hab) hdR
  have hs : Set.Ico ((a:ℝ)/d) ((b:ℝ)/d) ⊆ {x | 0 ≤ ev p x} :=
    fun _ hmem => checkFast_sound_open_right p a b d hd h _ hmem.1 hmem.2
  have H := closure_minimal hs (isClosed_le continuous_const (ev_cont p))
  rw [closure_Ico hLT.ne] at H
  exact H hx
#print axioms checkFast_sound

def within (S : Nat) (q : Int×Int) : Prop := q.1.natAbs≤S ∧ q.2.natAbs≤S

theorem transformStep_length (a b d c : Int) (prev : Int×Int) (p : List (Int×Int)) :
    (transformStep a b d c prev p).length = p.length+1 := by
  induction p generalizing prev with
  | nil => rfl
  | cons q qs ih => simp only [transformStep,List.length_cons,ih]

theorem homFast_length (a b d : Int) (p : List Int) :
    (homFast a b d p).length=p.length+1 := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp only [homFast,transformStep_length,ih,List.length_cons]

theorem transformStep_bound (a b d c : Int) (S M : Nat)
    (h₁ : c.natAbs+a.natAbs+b.natAbs≤M) (h₂ : d.natAbs+d.natAbs≤M)
    (p : List (Int×Int)) (prev : Int×Int) (hp : ∀ q∈p, within S q) (hprev : within S prev) :
    ∀ q∈transformStep a b d c prev p, within (M*S) q := by
  have hd : d.natAbs≤M := by omega
  have hb : b.natAbs≤M := by omega
  induction p generalizing prev with
  | nil =>
    intro q hq
    simp only [transformStep,List.mem_singleton] at hq
    subst q
    unfold within
    simp only [Int.natAbs_mul]
    exact ⟨Nat.mul_le_mul hb hprev.1,Nat.mul_le_mul hd hprev.2⟩
  | cons r rs ih =>
    intro q hq
    have hrd := hp r (by simp)
    simp only [transformStep,List.mem_cons] at hq
    rcases hq with hq|hq
    · subst q
      unfold within
      constructor
      · calc
          _ ≤ (c*r.2).natAbs+(a*r.1).natAbs+(b*prev.1).natAbs :=
            (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
          _ ≤ c.natAbs*S+a.natAbs*S+b.natAbs*S := by
            simp only [Int.natAbs_mul]
            exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hrd.2)
              (Nat.mul_le_mul_left _ hrd.1)) (Nat.mul_le_mul_left _ hprev.1)
          _ = (c.natAbs+a.natAbs+b.natAbs)*S := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ h₁
      · rw [Int.natAbs_mul]
        calc
          _ ≤ d.natAbs*(S+S) := Nat.mul_le_mul_left _
              ((Int.natAbs_add_le _ _).trans (Nat.add_le_add hrd.2 hprev.2))
          _ = (d.natAbs+d.natAbs)*S := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ h₂
    · exact ih r (fun y hy => hp y (by simp [hy])) hrd q hq

theorem abs_mem_le_sum (p : List Int) (c : Int) (hc : c∈p) :
    c.natAbs≤(p.map Int.natAbs).sum := by
  induction p with
  | nil => simp at hc
  | cons a p ih =>
    simp only [List.mem_cons] at hc
    simp only [List.map_cons,List.sum_cons]
    rcases hc with rfl|hc
    · omega
    · have H := ih hc
      omega

theorem homFast_bound_aux (a b d : Int) (M : Nat) (p : List Int)
    (h₁ : ∀ c∈p, c.natAbs+a.natAbs+b.natAbs≤M) (h₂ : d.natAbs+d.natAbs≤M) :
    ∀ q∈homFast a b d p, within (M^p.length) q := by
  induction p with
  | nil =>
    intro q hq
    simp only [homFast,List.mem_singleton] at hq
    subst q
    simp [within]
  | cons c cs ih =>
    intro q hq
    have hc := h₁ c (by simp)
    have hp := ih (fun v hv => h₁ v (by simp [hv]))
    have he : within (M^cs.length) (0,0) := by
      simp [within]
    have H := transformStep_bound a b d c (M^cs.length) M hc h₂ (homFast a b d cs) (0,0) hp he q hq
    simpa only [List.length_cons,pow_succ,Nat.mul_comm M (M^cs.length)] using H

theorem homFast_bound (p : List Int) (a b d : Int) :
    ∀ q∈homFast a b d p, within (radius p a b d) q := by
  unfold radius
  apply homFast_bound_aux
  · intro c hc
    have H := abs_mem_le_sum p c hc
    unfold coeffCap
    omega
  · unfold coeffCap
    omega

theorem evalZHorner_eq_evR (p : List Int) (B : Int) : evalZHorner p B=evR p B := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalZHorner,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,evR,
      Int.cast_id]
    rw [← ih]
    rfl

theorem numHom_eq (p : List Int) (a b d B : Int) :
    (numHom a b d B p).1=evR ((homFast a b d p).map Prod.fst) B ∧
    (numHom a b d B p).2=evR ((homFast a b d p).map Prod.snd) B := by
  induction p with
  | nil => simp [numHom,homFast,evR]
  | cons c cs ih =>
    have hh := ev_transformStep a b d c (homFast a b d cs) (0,0) B
    simp only [Int.cast_id,mul_zero,add_zero] at hh
    change c*(numHom a b d B cs).2+(a+b*B)*(numHom a b d B cs).1 =
      evR ((transformStep a b d c (0,0) (homFast a b d cs)).map Prod.fst) B ∧
      d*(1+B)*(numHom a b d B cs).2 =
      evR ((transformStep a b d c (0,0) (homFast a b d cs)).map Prod.snd) B
    rw [ih.1,ih.2,hh.1,hh.2]
    exact ⟨rfl,rfl⟩

theorem bounded_hash_injective (S : Nat) (p q : List Int)
    (hl : p.length=q.length) (hp : ∀ x∈p, x.natAbs≤S) (hq : ∀ x∈q, x.natAbs≤S)
    (he : evR p ((2*S+1 : Nat):Int)=evR q ((2*S+1 : Nat):Int)) : p=q := by
  let B : Int := (2*S+1 : Nat)
  have hB : 0 < B := by
    dsimp [B]
    positivity
  induction p generalizing q with
  | nil => simpa using hl.symm
  | cons a p ih =>
    cases q with
    | nil => simp at hl
    | cons b q =>
      change a+B*evR p B=b+B*evR q B at he
      have hd : B ∣ a-b := by
        refine ⟨evR q B-evR p B,?_⟩
        linear_combination he
      have ha := hp a (by simp)
      have hb := hq b (by simp)
      have hsN : (a-b).natAbs < 2*S+1 :=
        (Int.natAbs_sub_le _ _).trans_lt (by omega)
      have hs : |a-b| < B := by
        rw [Int.abs_eq_natAbs]
        exact Int.ofNat_lt.mpr hsN
      have hab : a=b := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hs)
      rw [hab] at he
      have ht := mul_left_cancel₀ hB.ne' (add_left_cancel he)
      have H := ih q (by simpa using hl) (fun c hc => hp c (by simp [hc]))
        (fun c hc => hq c (by simp [hc])) ht
      simp [hab,H]

theorem radix_implies_checkFast (p cert : List Int) (a b d : Int)
    (h : radixCheck p cert a b d = true) : checkFast p a b d = true := by
  simp only [radixCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have hlen : cert.length=p.length+1 := by tauto
  have hcert : cert.all (fun x => decide (0≤x) && decide (x.natAbs≤radius p a b d)) = true := by tauto
  have he : evalZHorner cert (radix p a b d)=(numHom a b d (radix p a b d) p).1 := by tauto
  rw [evalZHorner_eq_evR,(numHom_eq _ _ _ _ _).1] at he
  have heq : cert=(homFast a b d p).map Prod.fst := by
    apply bounded_hash_injective (radius p a b d)
    · simpa only [List.length_map,homFast_length] using hlen
    · intro q hq
      have H := List.all_eq_true.mp hcert q hq
      simp only [Bool.and_eq_true,decide_eq_true_eq] at H
      exact H.2
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      exact (homFast_bound p a b d q hq).1
    · exact he
  apply List.all_eq_true.mpr
  intro q hq
  have H : q.1∈cert := by rw [heq]; exact List.mem_map.mpr ⟨q,hq,rfl⟩
  have hq' := List.all_eq_true.mp hcert q.1 H
  simp only [Bool.and_eq_true] at hq'
  exact hq'.1

theorem radixCheck_sound (p cert : List Int) (a b d : Int) (hd : 0<d) (hab : a<b)
    (h : radixCheck p cert a b d = true) (x : ℝ)
    (hx : x ∈ Set.Icc ((a:ℝ)/d) ((b:ℝ)/d)) : 0 ≤ ev p x :=
  checkFast_sound p a b d hd hab (radix_implies_checkFast p cert a b d h) x hx
#print axioms radixCheck_sound
end MiddleZ
namespace MiddleZ
open Set
theorem sign_neg (p : List ℤ) (x : ℝ) : ev (sc (-1) p) x = -ev p x := by simp
theorem ev_shift (p : List ℤ) (c : ℤ) (x : ℝ) : ev (add p [c]) x = ev p x + c := by simp [ev]
theorem scaledSign (p : List ℤ) (K a b : ℤ) (hK : 0<K) (hab : a<b)
    (hcheck : checkFast (add p [-K]) a b 1000 = true) (x : ℝ)
    (hx : x ∈ Icc ((a:ℝ)/1000) ((b:ℝ)/1000)) :
    1/(500:ℝ) ≤ ev p x / (500*(K:ℝ)) := by
  have hK' : (0:ℝ)<K := by exact_mod_cast hK
  have hn := checkFast_sound _ _ _ 1000 (by decide) hab hcheck x hx
  rw [ev_shift] at hn
  push_cast at hn
  apply (le_div_iff₀ (by positivity : 0<(500:ℝ)*K)).2
  linarith only [hn]
theorem rootFromIntegerRow (F : ℝ → ℝ) (p : List ℤ) (K a b c : ℤ) (hK : 0<K)
    (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hl : checkFast (add (sc (-1) p) [-K]) 0 a 1000 = true)
    (hm : checkFast (add (derv p) [-K]) a b 1000 = true)
    (hr : checkFast (add p [-K]) b c 1000 = true)
    (hcont : ContinuousOn F (Icc ((a:ℝ)/1000) ((b:ℝ)/1000)))
    (hF : ∀ t ∈ Icc 0 ((c:ℝ)/1000), |F t-ev p t/(500*(K:ℝ))| ≤ 1/1000)
    (hD : ∀ t ∈ Ioo ((a:ℝ)/1000) ((b:ℝ)/1000),
        |deriv F t-ev (derv p) t/(500*(K:ℝ))| ≤ 1/1000) :
    (∃! t : ℝ, t ∈ Icc 0 ((c:ℝ)/1000) ∧ F t = 0) ∧
        (∀ t ∈ Icc 0 ((c:ℝ)/1000), F t=0 → t ∈ Ioo ((a:ℝ)/1000) ((b:ℝ)/1000)) := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hab' : (a:ℝ)<b := by exact_mod_cast hab
  have hbc' : (b:ℝ)<c := by exact_mod_cast hbc
  have hL (t : ℝ) (ht : t ∈ Icc 0 ((a:ℝ)/1000)) : F t < 0 := by
    have hs := scaledSign _ _ _ _ hK ha hl t (by simpa using ht)
    rw [sign_neg, neg_div] at hs
    have ht' : t ∈ Icc 0 ((c:ℝ)/1000) := ⟨ht.1, by linarith only [ht.2,hab',hbc']⟩
    linarith only [hs,(abs_le.mp (hF t ht')).2]
  have hR (t : ℝ) (ht : t ∈ Icc ((b:ℝ)/1000) ((c:ℝ)/1000)) : 0 < F t := by
    have hs := scaledSign _ _ _ _ hK hbc hr t ht
    have ht' : t ∈ Icc 0 ((c:ℝ)/1000) := ⟨by linarith only [ha',hab',ht.1],ht.2⟩
    linarith only [hs,(abs_le.mp (hF t ht')).1]
  have locate (t : ℝ) (ht : t ∈ Icc 0 ((c:ℝ)/1000)) (htF : F t=0) :
      t ∈ Ioo ((a:ℝ)/1000) ((b:ℝ)/1000) := by
    constructor
    · by_contra h
      linarith only [htF, hL t ⟨ht.1,le_of_not_gt h⟩]
    · by_contra h
      linarith only [htF, hR t ⟨le_of_not_gt h,ht.2⟩]
  have hmono : StrictMonoOn F (Icc ((a:ℝ)/1000) ((b:ℝ)/1000)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    rw [interior_Icc]
    intro t ht
    have hs := scaledSign _ _ _ _ hK hab hm t (Ioo_subset_Icc_self ht)
    linarith only [hs, (abs_le.mp (hD t ht)).1]
  have hbr : (a:ℝ)/1000 ≤ (b:ℝ)/1000 := by linarith only [hab']
  have hz : (0:ℝ) ∈ Ioo (F ((a:ℝ)/1000)) (F ((b:ℝ)/1000)) :=
    ⟨hL _ ⟨by positivity,le_rfl⟩,hR _ ⟨le_rfl,by linarith only [hbc']⟩⟩
  obtain ⟨t,ht,htF⟩ := intermediate_value_Ioo hbr hcont hz
  refine ⟨⟨t,⟨⟨by linarith only [ha',ht.1],by linarith only [ht.2,hbc']⟩,htF⟩,?_⟩,locate⟩
  intro y hy
  exact hmono.injOn (Ioo_subset_Icc_self (locate y hy.1 hy.2))
    (Ioo_subset_Icc_self ht) (hy.2.trans htF.symm)
#print axioms rootFromIntegerRow
end MiddleZ
namespace MiddleZ
open Set

def qev : List ℚ → ℝ → ℝ
 | [], _ => 0
 | c::cs, x => (c:ℝ)+x*qev cs x

theorem qev_append (p q : List ℚ) (x : ℝ) :
    qev (p++q) x = qev p x+x^p.length*qev q x := by
  induction p with
  | nil => simp [qev]
  | cons c cs ih =>
    simp only [List.cons_append,List.length_cons,qev,ih,pow_succ]
    ring

theorem qev_all_zero (p : List ℚ) (x : ℝ) (hp : p.all (fun x => x == 0) = true) :
    qev p x=0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hp
    have hc : c=0 := by simpa using hp.1
    simp [qev,hc,ih hp.2]

theorem qev_int_scaled (p : List ℤ) (k : ℤ) (x : ℝ) :
    qev (p.map (fun a : Int => Rat.ofInt a/(500*(k:Rat)))) x = ev p x/(500*(k:ℝ)) := by
  induction p with
  | nil => simp [qev,ev]
  | cons c cs ih =>
    simp only [List.map_cons,qev,ev,ih,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
    change ((↑((c:ℤ):ℚ):ℝ)/(500*(↑((k:ℤ):ℚ):ℝ)))+
      x*(ev cs x/(500*(k:ℝ))) = ((c:ℝ)+x*ev cs x)/(500*(k:ℝ))
    rw [Rat.cast_intCast,Rat.cast_intCast]
    ring

theorem qev_poly_matches_int (d : ℕ) (p : List ℤ) (k : ℤ) (h : exactRow d p k) (x : ℝ) :
    qev (fTrunc d) x = ev p x/(500*(k:ℝ)) := by
  rw [← List.take_append_drop p.length (fTrunc d),qev_append,h.1,
      qev_all_zero _ x h.2.1,mul_zero,add_zero,qev_int_scaled]

def weight (p : List ℤ) (n : Nat) : List ℤ :=
  (p.zipIdx n).map fun (x,k) => (k:ℤ)*x

theorem weight_succ (p : List ℤ) (n : Nat) : weight p (n+1) = add p (weight p n) := by
  induction p generalizing n with
  | nil => rfl
  | cons c cs ih =>
    change ((↑(n+1):ℤ)*c)::weight cs (n+1+1) =
      (c+(n:ℤ)*c)::add cs (weight cs (n+1))
    rw [ih]
    congr 1
    push_cast
    ring

theorem weight_succ_zip (p : List ℤ) (n : Nat) :
    weight p (n+1) = (p.zipIdx n).map fun (x,k) => (k+1 : Nat) * x := by
  induction p generalizing n with
  | nil => rfl
  | cons c cs ih =>
    change ((↑(n+1):ℤ)*c)::weight cs (n+1+1) =
      ((↑(n+1):ℤ)*c)::((cs.zipIdx (n+1)).map fun (x,k) => (k+1 : Nat) * x)
    rw [ih]

theorem derv_cons (c : ℤ) (p : List ℤ) : derv (c::p) = weight p 1 := by
  simpa only [derv,List.tail_cons,Nat.zero_add] using (weight_succ_zip p 0).symm

theorem ev_derv_cons (c : ℤ) (cs : List ℤ) (t : ℝ) :
    ev (derv (c::cs)) t = ev cs t+t*ev (derv cs) t := by
  induction cs with
  | nil => simp [derv,ev]
  | cons d ds _ =>
    rw [derv_cons,derv_cons]
    change ((↑((1:ℤ)*d):ℝ))+t*ev (weight ds 2) t =
         ((d:ℝ)+t*ev ds t)+t*ev (weight ds 1) t
    rw [show (2:Nat) = 1+1 from rfl,weight_succ,ev_add]
    simp
    ring

theorem ev_derv (p : List ℤ) (t : ℝ) : HasDerivAt (ev p) (ev (derv p) t) t := by
  induction p with
  | nil => simpa [derv,ev] using (hasDerivAt_const t (0:ℝ))
  | cons c cs ih =>
    have H' : HasDerivAt (fun x : ℝ => x*ev cs x) (1*ev cs t+t*ev (derv cs) t) t := by
      exact (hasDerivAt_id t).mul ih
    have H := H'.const_add (c:ℝ)
    change HasDerivAt (fun x : ℝ => (c:ℝ)+x*ev cs x) (ev (derv (c::cs)) t) t
    simpa only [ev_derv_cons, one_mul] using H

theorem deriv_qev_poly_matches (d : ℕ) (p : List ℤ) (k : ℤ) (h : exactRow d p k) (t : ℝ) :
    deriv (qev (fTrunc d)) t = ev (derv p) t/(500*(k:ℝ)) := by
  have he : qev (fTrunc d) = fun x => ev p x/(500*(k:ℝ)) :=
    funext (qev_poly_matches_int _ _ _ h)
  rw [he]
  exact ((ev_derv p t).div_const _).deriv

theorem rootFromExactRationalRow (d : ℕ) (F : ℝ → ℝ) (p : List ℤ) (K a b c : ℤ) (hK : 0<K)
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hp : exactRow d p K)
    (hl : checkFast (add (sc (-1) p) [-K]) 0 a 1000 = true)
    (hm : checkFast (add (derv p) [-K]) a b 1000 = true)
    (hr : checkFast (add p [-K]) b c 1000 = true)
    (hcont : ContinuousOn F (Icc ((a:ℝ)/1000) ((b:ℝ)/1000)))
    (hF : ∀ t ∈ Icc 0 ((c:ℝ)/1000), |F t-qev (fTrunc d) t| ≤ 1/1000)
    (hD : ∀ t ∈ Ioo ((a:ℝ)/1000) ((b:ℝ)/1000),
        |deriv F t-deriv (qev (fTrunc d)) t| ≤ 1/1000) :
    (∃! t : ℝ, t ∈ Icc 0 ((c:ℝ)/1000) ∧ F t = 0) ∧
        (∀ t ∈ Icc 0 ((c:ℝ)/1000), F t=0 → t ∈ Ioo ((a:ℝ)/1000) ((b:ℝ)/1000)) := by
  apply rootFromIntegerRow F p K a b c hK ha hab hbc hl hm hr hcont
  · intro t ht
    simpa only [qev_poly_matches_int _ _ _ hp] using hF t ht
  · intro t ht
    simpa only [deriv_qev_poly_matches _ _ _ hp] using hD t ht
#print axioms rootFromExactRationalRow
end MiddleZ
