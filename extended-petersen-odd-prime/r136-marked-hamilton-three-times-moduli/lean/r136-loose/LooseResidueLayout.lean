/- SPDX-License-Identifier: MIT -/
import LooseChainMultiplicity
namespace LooseResidueLayout
open Finset LooseGadgetLift LooseLiftFamily LooseLiftAssembly LooseResidueChain LooseChainMultiplicity
variable {R Q:Type*} [DecidableEq Q] [AddGroup R] [AddGroup Q]

omit [AddGroup Q] in
theorem band_iff (e:ℕ→Q) (g a l i:ℕ)
    (hinj:Set.InjOn e (Set.Iio g)) (hb:a+l<g) (hi:i<g) :
    e i∈band e a l ↔ a≤i ∧ i≤a+l := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩:=mem_image.mp h
    have hv0:=mem_Icc.mp hv
    have hh:=hinj (show v∈Set.Iio g by simp;omega) (show i∈Set.Iio g by exact hi) he
    omega
  · intro h;exact mem_band e _ _ _ h.1 h.2

def roots (e:ℕ→Q) (v:ℕ) : Finset Q := {e 0,e v,e (2*v)}
def seedSet (e:ℕ→Q) (v:ℕ) : Finset Q :=
  if v%2=0 then roots e v ∪ {e (v-1),e (v+1)} else roots e v

def seed (e:ℕ→Q) (b c:R) (v:ℕ) : List (Q×R) :=
  if v%2=0 then [(e (v-1),b),(e 0,c)] else [(e 0,c)]

omit [DecidableEq Q] in
theorem root_path (rho:R→+Q) (e:ℕ→Q) (c:R) (v:ℕ)
    (h0:e 0+rho c=e v) (h1:e v+rho c=e (2*v)) :
    ∀i:Fin 3,path (e 0) (rho c) i=e (v*i.val) := by
  intro i
  fin_cases i <;> simp [path,h0,h1,Nat.mul_two,two_mul]

omit [AddGroup Q] in
theorem roots_iff (e:ℕ→Q) (g v i:ℕ)
    (hinj:Set.InjOn e (Set.Iio g)) (hb:2*v<g) (hi:i<g) :
    e i∈roots e v ↔ i=0∨i=v∨i=2*v := by
  simp only [roots,mem_insert,mem_singleton]
  constructor
  · rintro (h|h|h)
    · exact Or.inl (hinj hi (by show 0<g;omega) h)
    · exact Or.inr (Or.inl (hinj hi (by show v<g;omega) h))
    · exact Or.inr (Or.inr (hinj hi hb h))
  · rintro (rfl|rfl|rfl) <;> simp

omit [AddGroup Q] in
theorem seed_iff (e:ℕ→Q) (g v i:ℕ)
    (hinj:Set.InjOn e (Set.Iio g)) (hv:0<v) (hb:2*v<g) (hi:i<g) :
    e i∈seedSet e v ↔ i=0∨i=v∨i=2*v∨(v%2=0 ∧ (i=v-1∨i=v+1)) := by
  by_cases h:v%2=0
  · have hv1:v+1<g:=by omega
    have hv0:v-1<g:=by omega
    simp only [seedSet,h,if_true,mem_union,mem_insert,mem_singleton,roots_iff e g v i hinj hb hi,true_and]
    constructor
    · rintro ((h|h|h)|h|h)
      · tauto
      · tauto
      · tauto
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hinj hi hv0 h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hinj hi hv1 h))))
    · rintro (rfl|rfl|rfl|rfl|rfl) <;> simp
  · simp [seedSet,h,roots_iff e g v i hinj hb hi]

theorem seed_grows (rho:R→+Q) (e:ℕ→Q) (b c:R) (g v:ℕ)
    (hinj:Set.InjOn e (Set.Iio g)) (hv:0<v) (hb:2*v<g)
    (hstep:∀i,e (i+1)=e i+rho b)
    (h0:e 0+rho c=e v) (h1:e v+rho c=e (2*v)) :
    Growth (e 0) (seedSet e v) (residuePaths rho (seed e b c v)) := by
  let T:=path (e 0) (rho c)
  have he:=root_path rho e c v h0 h1
  have hTi:Function.Injective T := by
    intro i j hij
    have h:=hinj (show v*i.val∈Set.Iio g by simp;fin_cases i <;> simp <;> omega)
      (show v*j.val∈Set.Iio g by simp;fin_cases j <;> simp <;> omega) (by simpa only [T,he] using hij)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hv h)
  have h0T:T 0∈({e 0}:Finset Q):=by simp [T,path]
  have hf:∀i:Fin 3,i≠0→T i∉({e 0}:Finset Q):=by
    intro i hi hm
    have hh:T i=T 0:=by simpa [T,path] using hm
    exact hi (hTi hh)
  have hG:=Growth.cons T 0 (Growth.nil (q0:=e 0)) h0T hf hTi
  have hset:{e 0}∪rows T=roots e v := by
    ext x
    simp only [rows,mem_union,mem_singleton,mem_image,mem_univ,true_and,roots,mem_insert]
    constructor
    · rintro (rfl|⟨i,rfl⟩)
      · tauto
      · fin_cases i <;> simp [T,he,Nat.mul_two,two_mul]
    · rintro (rfl|rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨1,by simp [T,he]⟩
      · exact Or.inr ⟨2,by simp [T,he,Nat.mul_two,two_mul]⟩
  rw [hset] at hG
  by_cases hvp:v%2=0
  · let U:=path (e (v-1)) (rho b)
    have hu:∀i:Fin 3,U i=e (v-1+i.val):=path_eq rho e b hstep _
    have hU:Function.Injective U := by
      intro i j hij
      rw [hu,hu] at hij
      have heq:=hinj (show v-1+i.val∈Set.Iio g by simp;have:=i.isLt;omega)
        (show v-1+j.val∈Set.Iio g by simp;have:=j.isLt;omega) hij
      exact Fin.ext (by omega)
    have hU1:U 1∈roots e v:=by rw [hu];simp only [Fin.val_one,show v-1+1=v by omega];simp [roots]
    have hUf:∀i:Fin 3,i≠1→U i∉roots e v:=by
      intro i hi
      rw [hu,roots_iff e g v _ hinj hb (by have:=i.isLt;omega)]
      fin_cases i <;> simp_all <;> omega
    have hG2:=Growth.cons U 1 hG hU1 hUf hU
    have heq:roots e v∪rows U=seedSet e v := by
      simp only [seedSet,hvp,if_true]
      ext x
      simp only [rows,mem_union,mem_image,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · rintro (h|⟨i,rfl⟩)
        · exact Or.inl h
        · fin_cases i <;> simp [U,hu,show v-1+1=v by omega,show v-1+2=v+1 by omega,roots]
      · rintro (h|rfl|rfl)
        · exact Or.inl h
        · exact Or.inr ⟨0,by simp [U,hu]⟩
        · exact Or.inr ⟨2,by simp [U,hu,show v-1+2=v+1 by omega]⟩
    rw [heq] at hG2
    simpa [seed,hvp,residuePaths,T,U] using hG2
  · simpa [seed,seedSet,hvp,residuePaths,T] using hG

#print axioms seed_iff
#print axioms seed_grows
end LooseResidueLayout
