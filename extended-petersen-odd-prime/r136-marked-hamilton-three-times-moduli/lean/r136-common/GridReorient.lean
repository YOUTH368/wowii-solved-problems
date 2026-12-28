/- SPDX-License-Identifier: MIT -/
import GridDirectionSign
import Mathlib.Tactic.FinCases
namespace GridReorient
open GridKeyedAssembly GridDirectionSign ThreeRectangleTransport

theorem b_sign_suffices (k d L a b c b':ℕ) (hn:d*L=4*k+1)
    (hinj:Function.Injective (actDir k d a b c)) (hno:∀i j,actDir k d a b c i≠-actDir k d a b c j)
    (hbb:(b':ZMod L)=b∨(b':ZMod L)=-(b:ZMod L))
    (H:Function.Injective (actDir k d a b' c)→(∀i j,actDir k d a b' c i≠-actDir k d a b' c j)→
      ∀x y z:W k,KeyedTriple k a (d*b':ℕ) (d*c:ℕ) x y z) :
    ∀x y z:W k,KeyedTriple k a (d*b:ℕ) (d*c:ℕ) x y z := by
  have he:((d*b':ℕ):W k)=(d*b:ℕ)∨((d*b':ℕ):W k)=-((d*b:ℕ):W k) := by
    rcases hbb with hh|hh
    · exact Or.inl (lifted_equal hn b' b hh)
    · exact Or.inr (lifted_neg hn b' b hh)
  have hf:∀i,actDir k d a b' c i=actDir k d a b c i∨actDir k d a b' c i=-actDir k d a b c i := by
    intro i
    unfold actDir
    by_cases h:i=0
    · simp [h]
    · by_cases hh:i=1
      · subst i;simpa [Nat.cast_mul] using he
      · simp [hh]
  obtain ⟨hi,hn'⟩:=sign_transport hinj hno hf
  intro x y z
  rcases he with hh|hh
  · simpa [hh] using H hi hn' x y z
  · apply triple_neg_second
    simpa [hh] using H hi hn' x (y+(d*b:ℕ)) z

theorem swap_suffices (k d a b c:ℕ)
    (hinj:Function.Injective (actDir k d a b c)) (hno:∀i j,actDir k d a b c i≠-actDir k d a b c j)
    (H:Function.Injective (actDir k d a c b)→(∀i j,actDir k d a c b i≠-actDir k d a c b j)→
      ∀x y z:W k,KeyedTriple k a (d*c:ℕ) (d*b:ℕ) x y z) :
    ∀x y z:W k,KeyedTriple k a (d*b:ℕ) (d*c:ℕ) x y z := by
  let s:Equiv.Perm (Fin 3):=Equiv.swap 1 2
  have hs:∀i,actDir k d a c b i=actDir k d a b c (s i):=by intro i;fin_cases i <;> rfl
  have hi:Function.Injective (actDir k d a c b):=by
    intro i j he
    exact s.injective (hinj (by rw [←hs,←hs];exact he))
  have hn:∀i j,actDir k d a c b i≠-actDir k d a c b j:=by intro i j h;exact hno (s i) (s j) (by rw [←hs,←hs];exact h)
  intro x y z
  exact triple_swap_last k a (d*b:ℕ) (d*c:ℕ) x y z (H hi hn x z y)

theorem signs_suffice (k d L a b c b' c':ℕ) (hn:d*L=4*k+1)
    (hinj:Function.Injective (actDir k d a b c)) (hno:∀i j,actDir k d a b c i≠-actDir k d a b c j)
    (hbb:(b':ZMod L)=b∨(b':ZMod L)=-(b:ZMod L))
    (hcc:(c':ZMod L)=c∨(c':ZMod L)=-(c:ZMod L))
    (H:Function.Injective (actDir k d a b' c')→(∀i j,actDir k d a b' c' i≠-actDir k d a b' c' j)→
      ∀x y z:W k,KeyedTriple k a (d*b':ℕ) (d*c':ℕ) x y z) :
    ∀x y z:W k,KeyedTriple k a (d*b:ℕ) (d*c:ℕ) x y z :=
  b_sign_suffices k d L a b c b' hn hinj hno hbb (fun hi hn' => c_sign_suffices k d L a b' c c' hn hi hn' hcc H)

#print axioms signs_suffice
#print axioms swap_suffices
end GridReorient
