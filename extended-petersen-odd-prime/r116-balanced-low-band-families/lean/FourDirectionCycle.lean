/- SPDX-License-Identifier: MIT -/
import SignedCycleKey
import Mathlib.Data.Fin.VecNotation

namespace FourDirectionCycle
open Finset EPGOrbit SignedCycleKey
variable {G : Type*} [AddCommGroup G]

def walk (x y z : G) (i : Fin 4) : G := ![0,x,x+y,x+y+z] i

def steps (x y z w : G) (i : Fin 4) : G := ![x,y,z,w] i

/-- Four oriented step labels summing to zero form a simple cycle if
single steps are nonzero and adjacent two-step sums cannot vanish. -/
theorem walk_injective (x y z w : G) (hcl : x+y+z+w=0)
    (hx : x≠0) (hy : y≠0) (hz : z≠0) (hw : w≠0)
    (hxy : x+y≠0) (hyz : y+z≠0) : Function.Injective (walk x y z) := by
  have h01 : (0:G)≠x := Ne.symm hx
  have h02 : (0:G)≠x+y := Ne.symm hxy
  have h03 : (0:G)≠x+y+z := by
    intro he
    apply hw
    calc w = (x+y+z+w)-(x+y+z) := by abel
         _ = 0 := by rw [hcl,←he,sub_zero]
  have h12 : x≠x+y := by
    intro he
    apply hy
    calc y = (x+y)-x := by abel
         _ = 0 := by rw [←he,sub_self]
  have h13 : x≠x+y+z := by
    intro he
    apply hyz
    calc y+z = (x+y+z)-x := by abel
         _ = 0 := by rw [←he,sub_self]
  intro i j he
  by_contra hn
  fin_cases i <;> fin_cases j <;> simp [walk] at hn he <;>
    first
    | exact hy he
    | exact hy he.symm
    | exact hz he
    | exact hz he.symm
    | exact hyz he
    | exact hyz he.symm
    | exact hx he
    | exact hx he.symm
    | exact h01 he
    | exact h01 he.symm
    | exact h02 he
    | exact h02 he.symm
    | exact h03 he
    | exact h03 he.symm
    | exact h12 he
    | exact h12 he.symm
    | exact h13 he
    | exact h13 he.symm

theorem walk_step (x y z w : G) (hcl : x+y+z+w=0) (i : Fin 4) :
    walk x y z (i+1)-walk x y z i=steps x y z w i := by
  fin_cases i
  · change x-0=x
    abel
  · change (x+y)-x=y
    abel
  · change (x+y+z)-(x+y)=z
    abel
  · change 0-(x+y+z)=w
    calc 0-(x+y+z)=w-(x+y+z+w) := by abel
         _=w := by rw [hcl,sub_zero]

def start (b : Bool) (i : Fin 2) : Fin 4 := ⟨2*i.val+(if b then 1 else 0),by cases b <;> simp <;> omega⟩

def endPos (b : Bool) (p : Fin 2×Bool) : Fin 4 := start b p.1+(if p.2 then 1 else 0)

theorem endPos_injective (b : Bool) : Function.Injective (endPos b) := by cases b <;> decide

theorem endPos_surjective (b : Bool) : Function.Surjective (endPos b) := by cases b <;> decide

def match4 (f : Fin 4→G) (b : Bool) (p : Fin 2×Bool) : G := f (endPos b p)

omit [AddCommGroup G] in
theorem match4_inj (f : Fin 4→G) (hf : Function.Injective f) (b : Bool) :
    Function.Injective (match4 f b) := hf.comp (endPos_injective b)

omit [AddCommGroup G] in
theorem range_match4 (f : Fin 4→G) (b : Bool) : Set.range (match4 f b)=Set.range f := by
  ext v
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨endPos b p,rfl⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨p,hp⟩:=endPos_surjective b i
    exact ⟨p,by unfold match4;rw [hp]⟩

/-- A common translation retains reduced directions and injectivity. -/
def translate4 (f : Fin 4→G) (t : G) : Fin 4→G := fun i=>t+f i

theorem translate4_injective (f : Fin 4→G) (hf : Function.Injective f) (t : G) :
    Function.Injective (translate4 f t) := by
  intro i j h
  exact hf (add_left_cancel h)

theorem translate4_step (f : Fin 4→G) (t : G) (i : Fin 4) :
    translate4 f t (i+1)-translate4 f t i=f (i+1)-f i := by
  unfold translate4
  abel

#print axioms walk_injective
#print axioms walk_step
#print axioms endPos_injective
#print axioms endPos_surjective
#print axioms match4_inj
#print axioms range_match4
#print axioms translate4_injective
#print axioms translate4_step
end FourDirectionCycle
