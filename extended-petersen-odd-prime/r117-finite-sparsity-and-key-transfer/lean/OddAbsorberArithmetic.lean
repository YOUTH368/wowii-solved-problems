/- SPDX-License-Identifier: MIT -/
import OddAbsorberOrder
import Mathlib.Data.ZMod.Basic

namespace OddAbsorberArithmetic
open Finset

def step (k x y : ℤ) (i : Fin 6) : ℤ :=
  ![2*k-1,2*k,-x,x+1,-y,y+1] i

def len (k x y : ℤ) (i : Fin 6) : ℤ :=
  ![2*k-1,2*k,x,x+1,y,y+1] i

def badA : Finset (Fin 6) := {1,2,4}
def badB : Finset (Fin 6) := {2,4,5}

theorem len_bounds (k x y : ℤ) (hx : 1≤x) (hxy : x+1<y) (hy : y+1<2*k-1) (i : Fin 6) :
    1≤len k x y i ∧ len k x y i≤2*k := by
  fin_cases i <;> norm_num [len,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> omega

theorem step_abs (k x y : ℤ) (hx : 1≤x) (hxy : x+1<y) (hy : y+1<2*k-1) (i : Fin 6) :
    |step k x y i|=len k x y i := by
  fin_cases i
  · change |2*k-1|=2*k-1
    exact abs_of_nonneg (by omega)
  · change |2*k|=2*k
    exact abs_of_nonneg (by omega)
  · change |-x|=x
    rw [abs_neg,abs_of_nonneg (by omega)]
  · change |x+1|=x+1
    exact abs_of_nonneg (by omega)
  · change |-y|=y
    rw [abs_neg,abs_of_nonneg (by omega)]
  · change |y+1|=y+1
    exact abs_of_nonneg (by omega)

theorem len_inj (k x y : ℤ) (_hx : 1≤x) (hxy : x+1<y) (hy : y+1<2*k-1) :
    Function.Injective (len k x y) := by
  intro i j
  fin_cases i <;> fin_cases j
  · intro _; rfl
  · intro he; change (2*k-1)=(2*k) at he; omega
  · intro he; change (2*k-1)=(x) at he; omega
  · intro he; change (2*k-1)=(x+1) at he; omega
  · intro he; change (2*k-1)=(y) at he; omega
  · intro he; change (2*k-1)=(y+1) at he; omega
  · intro he; change (2*k)=(2*k-1) at he; omega
  · intro _; rfl
  · intro he; change (2*k)=(x) at he; omega
  · intro he; change (2*k)=(x+1) at he; omega
  · intro he; change (2*k)=(y) at he; omega
  · intro he; change (2*k)=(y+1) at he; omega
  · intro he; change (x)=(2*k-1) at he; omega
  · intro he; change (x)=(2*k) at he; omega
  · intro _; rfl
  · intro he; change (x)=(x+1) at he; omega
  · intro he; change (x)=(y) at he; omega
  · intro he; change (x)=(y+1) at he; omega
  · intro he; change (x+1)=(2*k-1) at he; omega
  · intro he; change (x+1)=(2*k) at he; omega
  · intro he; change (x+1)=(x) at he; omega
  · intro _; rfl
  · intro he; change (x+1)=(y) at he; omega
  · intro he; change (x+1)=(y+1) at he; omega
  · intro he; change (y)=(2*k-1) at he; omega
  · intro he; change (y)=(2*k) at he; omega
  · intro he; change (y)=(x) at he; omega
  · intro he; change (y)=(x+1) at he; omega
  · intro _; rfl
  · intro he; change (y)=(y+1) at he; omega
  · intro he; change (y+1)=(2*k-1) at he; omega
  · intro he; change (y+1)=(2*k) at he; omega
  · intro he; change (y+1)=(x) at he; omega
  · intro he; change (y+1)=(x+1) at he; omega
  · intro he; change (y+1)=(y) at he; omega
  · intro _; rfl

theorem sum_steps (k x y : ℤ) : ∑ i : Fin 6, step k x y i=4*k+1 := by
  rw [Fin.sum_univ_six]
  simp [step]
  ring

def triples : Finset (Finset (Fin 6)) :=
  {{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,4,5},
    {1,2,3},{1,2,4},{1,2,5},{1,3,4},{1,3,5},{1,4,5},{2,3,4},{2,3,5},{2,4,5},{3,4,5}}

theorem triples_complete : ∀ S : Finset (Fin 6),S.card=3 → S∈triples := by decide

theorem triple_bounds (k x y : ℤ) (hx : 1≤x) (hxy : x+1<y) (hy : y+1<2*k-1)
    (S : Finset (Fin 6)) (hS : S.card=3) :
    -(4*k+1)<∑ i∈S,step k x y i ∧ (∑ i∈S,step k x y i)<2*(4*k+1) := by
  have hs:=triples_complete S hS
  simp only [triples,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({1,2}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({2}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k-1)+((2*k)+(-x)) ∧ (2*k-1)+((2*k)+(-x))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({1,3}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({3}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k-1)+((2*k)+(x+1)) ∧ (2*k-1)+((2*k)+(x+1))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({1,4}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({4}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k-1)+((2*k)+(-y)) ∧ (2*k-1)+((2*k)+(-y))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({1,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k-1)+((2*k)+(y+1)) ∧ (2*k-1)+((2*k)+(y+1))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({2,3}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({3}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k-1)+((-x)+(x+1)) ∧ (2*k-1)+((-x)+(x+1))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({2,4}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({4}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k-1)+((-x)+(-y)) ∧ (2*k-1)+((-x)+(-y))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({2,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k-1)+((-x)+(y+1)) ∧ (2*k-1)+((-x)+(y+1))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({3,4}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({4}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k-1)+((x+1)+(-y)) ∧ (2*k-1)+((x+1)+(-y))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({3,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k-1)+((x+1)+(y+1)) ∧ (2*k-1)+((x+1)+(y+1))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k-1)+((-y)+(y+1)) ∧ (2*k-1)+((-y)+(y+1))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (1:Fin 6)∉({2,3}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({3}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k)+((-x)+(x+1)) ∧ (2*k)+((-x)+(x+1))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (1:Fin 6)∉({2,4}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({4}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k)+((-x)+(-y)) ∧ (2*k)+((-x)+(-y))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (1:Fin 6)∉({2,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k)+((-x)+(y+1)) ∧ (2*k)+((-x)+(y+1))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (1:Fin 6)∉({3,4}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({4}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k)+((x+1)+(-y)) ∧ (2*k)+((x+1)+(-y))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (1:Fin 6)∉({3,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k)+((x+1)+(y+1)) ∧ (2*k)+((x+1)+(y+1))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (1:Fin 6)∉({4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(2*k)+((-y)+(y+1)) ∧ (2*k)+((-y)+(y+1))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (2:Fin 6)∉({3,4}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({4}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(-x)+((x+1)+(-y)) ∧ (-x)+((x+1)+(-y))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (2:Fin 6)∉({3,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(-x)+((x+1)+(y+1)) ∧ (-x)+((x+1)+(y+1))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (2:Fin 6)∉({4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(-x)+((-y)+(y+1)) ∧ (-x)+((-y)+(y+1))<2*(4*k+1)
    omega
  · rw [Finset.sum_insert (by decide : (3:Fin 6)∉({4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    change -(4*k+1)<(x+1)+((-y)+(y+1)) ∧ (x+1)+((-y)+(y+1))<2*(4*k+1)
    omega

theorem triple_zero (k x y : ℤ) (hx : 1≤x) (hxy : x+1<y) (hy : y+1<2*k-1)
    (hxo : x%2=1) (hyo : y%2=1) (S : Finset (Fin 6)) (hS : S.card=3)
    (he : (∑ i∈S,step k x y i)=0) : S=badA ∨ S=badB := by
  have hs:=triples_complete S hS
  simp only [triples,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({1,2}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({2}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k-1)+((2*k)+(-x))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({1,3}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({3}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k-1)+((2*k)+(x+1))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({1,4}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({4}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k-1)+((2*k)+(-y))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({1,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k-1)+((2*k)+(y+1))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({2,3}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({3}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k-1)+((-x)+(x+1))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({2,4}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({4}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k-1)+((-x)+(-y))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({2,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k-1)+((-x)+(y+1))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({3,4}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({4}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k-1)+((x+1)+(-y))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({3,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k-1)+((x+1)+(y+1))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (0:Fin 6)∉({4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k-1)+((-y)+(y+1))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (1:Fin 6)∉({2,3}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({3}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k)+((-x)+(x+1))=0 at he
    omega
  · exact Or.inl rfl
  · rw [Finset.sum_insert (by decide : (1:Fin 6)∉({2,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k)+((-x)+(y+1))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (1:Fin 6)∉({3,4}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({4}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k)+((x+1)+(-y))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (1:Fin 6)∉({3,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k)+((x+1)+(y+1))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (1:Fin 6)∉({4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (2*k)+((-y)+(y+1))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (2:Fin 6)∉({3,4}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({4}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (-x)+((x+1)+(-y))=0 at he
    omega
  · rw [Finset.sum_insert (by decide : (2:Fin 6)∉({3,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (-x)+((x+1)+(y+1))=0 at he
    omega
  · exact Or.inr rfl
  · rw [Finset.sum_insert (by decide : (3:Fin 6)∉({4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton] at he
    change (x+1)+((-y)+(y+1))=0 at he
    omega

/-- A nonzero integer in the open fundamental doubled range can vanish
modulo n only at n itself. -/
theorem zmod_nonzero (n : ℕ) (_hn : 0<n) (a : ℤ)
    (hl : -(n:ℤ)<a) (hu : a<2*(n:ℤ)) (ha : a≠0) (hb : a≠n) :
    (a:ZMod n)≠0 := by
  intro he
  have h0 : ((a:ℤ):ZMod n)=((0:ℤ):ZMod n) := by simpa using he
  rw [ZMod.intCast_eq_intCast_iff',Int.zero_emod] at h0
  by_cases hlt : a<0
  · have h1 : 0≤a+(n:ℤ) ∧ a+(n:ℤ)<n := by omega
    have h2 : (a+(n:ℤ))%n=a%n := by
      rw [Int.add_emod,Int.emod_self,add_zero,Int.emod_emod]
    rw [Int.emod_eq_of_lt h1.1 h1.2,h0] at h2
    omega
  · by_cases hlt' : a<n
    · rw [Int.emod_eq_of_lt (by omega) hlt'] at h0
      omega
    · have h1 : 0≤a-(n:ℤ) ∧ a-(n:ℤ)<n := by omega
      have h2 : (a-(n:ℤ))%n=a%n := by
        rw [Int.sub_emod,Int.emod_self,sub_zero,Int.emod_emod]
      rw [Int.emod_eq_of_lt h1.1 h1.2,h0] at h2
      omega

#print axioms len_bounds
#print axioms step_abs
#print axioms len_inj
#print axioms sum_steps
#print axioms triples_complete
#print axioms triple_bounds
#print axioms triple_zero
#print axioms zmod_nonzero
end OddAbsorberArithmetic
