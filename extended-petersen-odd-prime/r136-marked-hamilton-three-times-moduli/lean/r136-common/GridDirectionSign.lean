/- SPDX-License-Identifier: MIT -/
import GridArbitraryKeyed
namespace GridDirectionSign
open GridKeyedAssembly ThreeRectangleTransport

theorem sign_transport {I G:Type*} [AddCommGroup G] {f g:I→G}
    (hf:Function.Injective f) (hno:∀i j,f i≠-f j) (h:∀i,g i=f i∨g i=-f i) :
    Function.Injective g ∧ ∀i j,g i≠-g j := by
  constructor
  · intro i j he
    rcases h i with hi|hi <;> rcases h j with hj|hj
    · exact hf (hi.symm.trans (he.trans hj))
    · exact (hno i j (hi.symm.trans (he.trans hj))).elim
    · exact (hno j i (hj.symm.trans (he.symm.trans hi))).elim
    · exact hf (neg_injective (hi.symm.trans (he.trans hj)))
  · intro i j he
    rcases h i with hi|hi <;> rcases h j with hj|hj
    · exact hno i j (by rw [←hi,←hj];exact he)
    · have hij:f i=f j:=by rw [←hi,←neg_neg (f j),←hj];exact he
      have hidx:=hf hij
      subst j
      exact hno i i (hi.symm.trans hj)
    · have hij:f i=f j:=by
        apply neg_injective
        rw [←hi,←hj]
        exact he
      have hidx:=hf hij
      subst j
      exact hno i i (hj.symm.trans hi)
    · rw [hi,hj,neg_neg] at he
      exact hno j i he.symm

theorem lifted_equal {d L k:ℕ} (hn:d*L=4*k+1) (b c:ℕ) (h:(b:ZMod L)=c) :
    ((d*b:ℕ):W k)=(d*c:ℕ) := by
  have hm: b≡c [MOD L]:=(ZMod.natCast_eq_natCast_iff _ _ _).mp h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hn ▸ hm.mul_left' d)

theorem lifted_neg {d L k:ℕ} (hn:d*L=4*k+1) (b c:ℕ) (h:(b:ZMod L)=-(c:ZMod L)) :
    ((d*b:ℕ):W k)=-((d*c:ℕ):W k) := by
  have hm: ((b+c:ℕ):ZMod L)=0:=by rw [Nat.cast_add,h,neg_add_cancel]
  have hdvd:L∣b+c:=(ZMod.natCast_eq_zero_iff _ _).mp hm
  have hm': ((d*(b+c):ℕ):W k)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr (hn ▸ Nat.mul_dvd_mul_left d hdvd)
  rw [Nat.mul_add,Nat.cast_add] at hm'
  exact eq_neg_iff_add_eq_zero.mpr hm'

theorem c_sign_suffices (k d L a b c c':ℕ) (hn:d*L=4*k+1)
    (hinj:Function.Injective (actDir k d a b c)) (hno:∀i j,actDir k d a b c i≠-actDir k d a b c j)
    (hcc:(c':ZMod L)=c∨(c':ZMod L)=-(c:ZMod L))
    (H:Function.Injective (actDir k d a b c')→(∀i j,actDir k d a b c' i≠-actDir k d a b c' j)→
      ∀x y z:W k,KeyedTriple k a (d*b:ℕ) (d*c':ℕ) x y z) :
    ∀x y z:W k,KeyedTriple k a (d*b:ℕ) (d*c:ℕ) x y z := by
  have he:((d*c':ℕ):W k)=(d*c:ℕ)∨((d*c':ℕ):W k)=-((d*c:ℕ):W k) := by
    rcases hcc with hh|hh
    · exact Or.inl (lifted_equal hn c' c hh)
    · exact Or.inr (lifted_neg hn c' c hh)
  have hf:∀i,actDir k d a b c' i=actDir k d a b c i∨actDir k d a b c' i=-actDir k d a b c i := by
    intro i
    unfold actDir
    by_cases h:i=0
    · simp [h]
    · by_cases hh:i=1
      · simp [hh]
      · simpa only [h,if_false,hh,Nat.cast_mul] using he
  obtain ⟨hi,hn'⟩:=sign_transport hinj hno hf
  intro x y z
  rcases he with hh|hh
  · simpa [hh] using H hi hn' x y z
  · apply triple_neg_third
    simpa [hh] using H hi hn' x y (z+(d*c:ℕ))

#print axioms sign_transport
#print axioms lifted_equal
#print axioms lifted_neg
#print axioms c_sign_suffices
end GridDirectionSign
