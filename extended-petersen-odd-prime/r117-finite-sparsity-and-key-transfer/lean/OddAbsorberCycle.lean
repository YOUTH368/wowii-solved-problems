/- SPDX-License-Identifier: MIT -/
import OddAbsorberArithmetic
import SignedCycleKey

namespace OddAbsorberCycle
open Finset EPGOrbit SignedCycleKey OddAbsorberArithmetic OddAbsorberOrder

abbrev V (k : ℕ) := ZMod (4*k+1)

def walk6 {k : ℕ} (s : Fin 6→V k) (i : Fin 6) : V k :=
  ![0,s 0,s 0+s 1,s 0+s 1+s 2,s 0+s 1+s 2+s 3,s 0+s 1+s 2+s 3+s 4] i

theorem walk6_step {k : ℕ} (s : Fin 6→V k) (hs : s 0+s 1+s 2+s 3+s 4+s 5=0)
    (i : Fin 6) : walk6 s (i+1)-walk6 s i=s i := by
  fin_cases i
  · change s 0-0=s 0; ring
  · change s 0+s 1-s 0=s 1; ring
  · change s 0+s 1+s 2-(s 0+s 1)=s 2; ring
  · change s 0+s 1+s 2+s 3-(s 0+s 1+s 2)=s 3; ring
  · change s 0+s 1+s 2+s 3+s 4-(s 0+s 1+s 2+s 3)=s 4; ring
  · change 0-(s 0+s 1+s 2+s 3+s 4)=s 5
    linear_combination -hs

theorem walk6_inj {k : ℕ} (s : Fin 6→V k) (hs : s 0+s 1+s 2+s 3+s 4+s 5=0)
    (h1 : ∀ i,s i≠0) (h2 : ∀ i,s i+s (i+1)≠0)
    (h3 : ∀ i,s i+s (i+1)+s (i+2)≠0) : Function.Injective (walk6 s) := by
  intro i j
  fin_cases i <;> fin_cases j
  · intro _; rfl
  · intro he
    change 0=s 0 at he
    exfalso
    apply h1 0
    linear_combination -he
  · intro he
    change 0=s 0+s 1 at he
    exfalso
    apply h2 0
    change s 0+s 1=0
    linear_combination -he
  · intro he
    change 0=s 0+s 1+s 2 at he
    exfalso
    apply h3 0
    change s 0+s 1+s 2=0
    linear_combination -he
  · intro he
    change 0=s 0+s 1+s 2+s 3 at he
    exfalso
    apply h2 4
    change s 4+s 5=0
    linear_combination hs  + he
  · intro he
    change 0=s 0+s 1+s 2+s 3+s 4 at he
    exfalso
    apply h1 5
    linear_combination hs  + he
  · intro he
    change s 0=0 at he
    exfalso
    apply h1 0
    linear_combination he
  · intro _; rfl
  · intro he
    change s 0=s 0+s 1 at he
    exfalso
    apply h1 1
    linear_combination -he
  · intro he
    change s 0=s 0+s 1+s 2 at he
    exfalso
    apply h2 1
    change s 1+s 2=0
    linear_combination -he
  · intro he
    change s 0=s 0+s 1+s 2+s 3 at he
    exfalso
    apply h3 1
    change s 1+s 2+s 3=0
    linear_combination -he
  · intro he
    change s 0=s 0+s 1+s 2+s 3+s 4 at he
    exfalso
    apply h2 5
    change s 5+s 0=0
    linear_combination hs  + he
  · intro he
    change s 0+s 1=0 at he
    exfalso
    apply h2 0
    change s 0+s 1=0
    linear_combination he
  · intro he
    change s 0+s 1=s 0 at he
    exfalso
    apply h1 1
    linear_combination he
  · intro _; rfl
  · intro he
    change s 0+s 1=s 0+s 1+s 2 at he
    exfalso
    apply h1 2
    linear_combination -he
  · intro he
    change s 0+s 1=s 0+s 1+s 2+s 3 at he
    exfalso
    apply h2 2
    change s 2+s 3=0
    linear_combination -he
  · intro he
    change s 0+s 1=s 0+s 1+s 2+s 3+s 4 at he
    exfalso
    apply h3 2
    change s 2+s 3+s 4=0
    linear_combination -he
  · intro he
    change s 0+s 1+s 2=0 at he
    exfalso
    apply h3 3
    change s 3+s 4+s 5=0
    linear_combination hs  - he
  · intro he
    change s 0+s 1+s 2=s 0 at he
    exfalso
    apply h2 1
    change s 1+s 2=0
    linear_combination he
  · intro he
    change s 0+s 1+s 2=s 0+s 1 at he
    exfalso
    apply h1 2
    linear_combination he
  · intro _; rfl
  · intro he
    change s 0+s 1+s 2=s 0+s 1+s 2+s 3 at he
    exfalso
    apply h1 3
    linear_combination -he
  · intro he
    change s 0+s 1+s 2=s 0+s 1+s 2+s 3+s 4 at he
    exfalso
    apply h2 3
    change s 3+s 4=0
    linear_combination -he
  · intro he
    change s 0+s 1+s 2+s 3=0 at he
    exfalso
    apply h2 4
    change s 4+s 5=0
    linear_combination hs  - he
  · intro he
    change s 0+s 1+s 2+s 3=s 0 at he
    exfalso
    apply h3 4
    change s 4+s 5+s 0=0
    linear_combination hs  - he
  · intro he
    change s 0+s 1+s 2+s 3=s 0+s 1 at he
    exfalso
    apply h2 2
    change s 2+s 3=0
    linear_combination he
  · intro he
    change s 0+s 1+s 2+s 3=s 0+s 1+s 2 at he
    exfalso
    apply h1 3
    linear_combination he
  · intro _; rfl
  · intro he
    change s 0+s 1+s 2+s 3=s 0+s 1+s 2+s 3+s 4 at he
    exfalso
    apply h1 4
    linear_combination -he
  · intro he
    change s 0+s 1+s 2+s 3+s 4=0 at he
    exfalso
    apply h1 5
    linear_combination hs  - he
  · intro he
    change s 0+s 1+s 2+s 3+s 4=s 0 at he
    exfalso
    apply h2 5
    change s 5+s 0=0
    linear_combination hs  - he
  · intro he
    change s 0+s 1+s 2+s 3+s 4=s 0+s 1 at he
    exfalso
    apply h3 5
    change s 5+s 0+s 1=0
    linear_combination hs  - he
  · intro he
    change s 0+s 1+s 2+s 3+s 4=s 0+s 1+s 2 at he
    exfalso
    apply h2 3
    change s 3+s 4=0
    linear_combination he
  · intro he
    change s 0+s 1+s 2+s 3+s 4=s 0+s 1+s 2+s 3 at he
    exfalso
    apply h1 4
    linear_combination he
  · intro _; rfl

theorem steps_sum_perm (k x y : ℤ) (p : Fin 6→Fin 6) (hp : Function.Injective p) :
    step k x y (p 0)+step k x y (p 1)+step k x y (p 2)+
      step k x y (p 3)+step k x y (p 4)+step k x y (p 5)=4*k+1 := by
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hp,rfl⟩)
  have h := Fintype.sum_equiv e (fun i=>step k x y (p i)) (step k x y) (fun _=>rfl)
  rw [sum_steps] at h
  simpa [Fin.sum_univ_succ,add_assoc] using h

theorem adjacent2 : ∀ i : Fin 6,i≠i+1 := by decide

theorem window_indices_distinct : ∀ i : Fin 6,i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2 := by decide

theorem triple_mod_nonzero (k : ℕ) (x y : ℤ) (hx : 1≤x) (hxy : x+1<y) (hy : y+1<2*(k:ℤ)-1)
    (hxo : x%2=1) (hyo : y%2=1) (p : Fin 6→Fin 6) (hp : Function.Injective p)
    (hbad : ∀ i,({p i,p (i+1),p (i+2)} : Finset (Fin 6))≠badA ∧ ({p i,p (i+1),p (i+2)} : Finset (Fin 6))≠badB)
    (i : Fin 6) :
    ((step k x y (p i):ℤ):V k)+((step k x y (p (i+1)):ℤ):V k)+((step k x y (p (i+2)):ℤ):V k)≠0 := by
  let f := step (k:ℤ) x y
  have hsum := steps_sum_perm k x y p hp
  change f (p 0)+f (p 1)+f (p 2)+f (p 3)+f (p 4)+f (p 5)=4*(k:ℤ)+1 at hsum
  have hdist (u : Fin 6) : p u≠p (u+1) ∧ p u≠p (u+2) ∧ p (u+1)≠p (u+2) := by
    obtain ⟨h1,h2,h3⟩:=window_indices_distinct u
    exact ⟨fun he=>h1 (hp he),fun he=>h2 (hp he),fun he=>h3 (hp he)⟩
  have hcard (u : Fin 6) : ({p u,p (u+1),p (u+2)}:Finset (Fin 6)).card=3 := by
    obtain ⟨h1,h2,h3⟩:=hdist u
    simp [h1,h2,h3]
  have hsum3 (u : Fin 6) : (∑ j∈({p u,p (u+1),p (u+2)}:Finset (Fin 6)),f j)=
      f (p u)+f (p (u+1))+f (p (u+2)) := by
    obtain ⟨h1,h2,h3⟩:=hdist u
    simp [h1,h2,h3,add_assoc]
  have hzero (u : Fin 6) : f (p u)+f (p (u+1))+f (p (u+2))≠0 := by
    intro he
    have hh := triple_zero k x y hx hxy hy hxo hyo _ (hcard u) (by rw [hsum3]; exact he)
    exact hh.elim (hbad u).1 (hbad u).2
  have hn : f (p i)+f (p (i+1))+f (p (i+2))≠4*(k:ℤ)+1 := by
    intro he
    have hsum' : f (p i)+f (p (i+1))+f (p (i+2))+
        (f (p (i+3))+f (p (i+4))+f (p (i+5)))=4*(k:ℤ)+1 := by
      fin_cases i
      · change f (p 0)+f (p 1)+f (p 2)+(f (p 3)+f (p 4)+f (p 5))=4*(k:ℤ)+1
        omega
      · change f (p 1)+f (p 2)+f (p 3)+(f (p 4)+f (p 5)+f (p 0))=4*(k:ℤ)+1
        omega
      · change f (p 2)+f (p 3)+f (p 4)+(f (p 5)+f (p 0)+f (p 1))=4*(k:ℤ)+1
        omega
      · change f (p 3)+f (p 4)+f (p 5)+(f (p 0)+f (p 1)+f (p 2))=4*(k:ℤ)+1
        omega
      · change f (p 4)+f (p 5)+f (p 0)+(f (p 1)+f (p 2)+f (p 3))=4*(k:ℤ)+1
        omega
      · change f (p 5)+f (p 0)+f (p 1)+(f (p 2)+f (p 3)+f (p 4))=4*(k:ℤ)+1
        omega
    have hc : f (p (i+3))+f (p ((i+3)+1))+f (p ((i+3)+2))=0 := by
      rw [show i+3+1=i+4 by fin_cases i <;> decide,show i+3+2=i+5 by fin_cases i <;> decide]
      omega
    exact hzero (i+3) hc
  have hb := triple_bounds k x y hx hxy hy _ (hcard i)
  rw [hsum3] at hb
  rw [←Int.cast_add,←Int.cast_add]
  exact zmod_nonzero (4*k+1) (by omega) _ (by push_cast; exact hb.1) (by push_cast; exact hb.2)
    (hzero i) (by push_cast; exact hn)

/-- All six original folded directions occur once in the simple alternating
winding cycle, for every balanced coloring of the three reserved pairs. -/
theorem odd_absorber_cycle (k : ℕ) (x y : ℤ) (hx : 1≤x) (hxy : x+1<y)
    (hy : y+1<2*(k:ℤ)-1) (hxo : x%2=1) (hyo : y%2=1)
    (S : Finset (Fin 6)) (hS : S.card=3) :
    ∃ (p : Fin 6→Fin 6) (v : Fin 6→V k), Function.Bijective p ∧ Function.Injective v ∧
      (∀ i,p i∈S ↔ i.val%2=0) ∧
      ∀ i,SameFold (v (i+1)-v i) ((len k x y (p i):ℤ):V k) := by
  obtain ⟨p,hp,hcolor,hbad⟩:=alternating_avoid S hS badA badB
  let s : Fin 6→V k := fun i=>(step k x y (p i):ℤ)
  have hs' := steps_sum_perm k x y p hp
  have hs : s 0+s 1+s 2+s 3+s 4+s 5=0 := by
    dsimp [s]
    rw [←Int.cast_add,←Int.cast_add,←Int.cast_add,←Int.cast_add,←Int.cast_add,hs']
    rw [show 4*(k:ℤ)+1=((4*k+1:ℕ):ℤ) by push_cast; ring,Int.cast_natCast,ZMod.natCast_self]
  have hb (i : Fin 6) : -(2*(k:ℤ))≤step k x y (p i) ∧ step k x y (p i)≤2*(k:ℤ) ∧ step k x y (p i)≠0 := by
    have ha:=step_abs k x y hx hxy hy (p i)
    have hl:=len_bounds k x y hx hxy hy (p i)
    rw [abs_eq_max_neg] at ha
    have h1 := le_max_left (step k x y (p i)) (-step k x y (p i))
    have h2 := le_max_right (step k x y (p i)) (-step k x y (p i))
    constructor
    · omega
    constructor
    · omega
    · intro he
      rw [he] at ha
      norm_num at ha
      omega
  have h1 (i : Fin 6) : s i≠0 := by
    have h:=hb i
    exact zmod_nonzero (4*k+1) (by omega) _ (by push_cast; omega) (by push_cast; omega) h.2.2 (by push_cast; omega)
  have h2 (i : Fin 6) : s i+s (i+1)≠0 := by
    have hi:=hb i
    have hj:=hb (i+1)
    have hne : step k x y (p i)+step k x y (p (i+1))≠0 := by
      intro he
      have he' : step k x y (p i)= -step k x y (p (i+1)) := by omega
      have hEq:=congrArg abs he'
      rw [abs_neg,step_abs k x y hx hxy hy,step_abs k x y hx hxy hy] at hEq
      exact adjacent2 i (hp (len_inj k x y hx hxy hy hEq))
    dsimp [s]
    rw [←Int.cast_add]
    exact zmod_nonzero (4*k+1) (by omega) _ (by push_cast; omega) (by push_cast; omega) hne (by push_cast; omega)
  have h3 (i : Fin 6) : s i+s (i+1)+s (i+2)≠0 := triple_mod_nonzero k x y hx hxy hy hxo hyo p hp hbad i
  refine ⟨p,walk6 s,(Fintype.bijective_iff_injective_and_card _).mpr ⟨hp,rfl⟩,walk6_inj s hs h1 h2 h3,hcolor,?_⟩
  intro i
  rw [walk6_step s hs i]
  have ha:=step_abs k x y hx hxy hy (p i)
  rcases le_total 0 (step k x y (p i)) with h|h
  · rw [abs_of_nonneg h] at ha
    exact Or.inl (by dsimp [s]; rw [ha])
  · rw [abs_of_nonpos h] at ha
    exact Or.inr (by dsimp [s]; rw [←ha,Int.cast_neg,neg_neg])

#print axioms walk6_step
#print axioms walk6_inj
#print axioms steps_sum_perm
#print axioms triple_mod_nonzero
#print axioms odd_absorber_cycle
end OddAbsorberCycle
