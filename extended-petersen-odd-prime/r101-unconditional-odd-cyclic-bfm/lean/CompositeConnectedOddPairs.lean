/- SPDX-License-Identifier: MIT -/
import CompositeOddNonzeroGrid
import CompositeUnitNecessary

namespace CompositeConnectedOddPairs
open Finset EPGOrbit EPGGeneral CompositeDoubleLoop CompositeUnitNecessary
open CompositeOddPairPrimitives CompositeOddUniversalOneUnit CompositeOddGridParameters
open CompositeColoredGrid CompositeColoredTransport CompositeOddNonzeroGrid
abbrev V (k : ℕ) := ZMod (k+1)

/-- Only the zero-twist Cartesian grid remains to be supplied by the
generic seam expansion of its explicit 3x3 base. -/
def ZeroGridAt : Prop :=
  ∀ A m : ℕ, 3 ≤ A → A%2=1 → 3 ≤ m → m%2=1 →
    ∀ c : Fin m,c.val=0 → Nonempty (ColoredPair A m c)

theorem folded_pair_of_zero_grid (k a b : ℕ) (hk : 2 ≤ k) (hodd : (k+1)%2=1)
    (ha : 0 < a) (hb : 0 < b) (hfa : 2*a < k+1) (hfb : 2*b < k+1)
    (hne : a≠b) (hg : (k+1).gcd (a.gcd b)=1) (hzero : ZeroGridAt) :
    PairDecomp k (a:V k) (b:V k) := by
  have hvalA : (a:V k).val=a := ZMod.val_natCast_of_lt (by omega)
  have hvalB : (b:V k).val=b := ZMod.val_natCast_of_lt (by omega)
  have hposA : (a:V k)∈positiveLengths (k+1) := (mem_positiveLengths_iff _).mpr (by rw [hvalA]; exact ⟨ha,hfa⟩)
  have hposB : (b:V k)∈positiveLengths (k+1) := (mem_positiveLengths_iff _).mpr (by rw [hvalB]; exact ⟨hb,hfb⟩)
  have ha0 : (a:V k)≠0 := by intro h; have hv := congrArg ZMod.val h; rw [hvalA,ZMod.val_zero] at hv; omega
  have hb0 : (b:V k)≠0 := by intro h; have hv := congrArg ZMod.val h; rw [hvalB,ZMod.val_zero] at hv; omega
  have hab : (a:V k)≠b := by intro h; have hv := congrArg ZMod.val h; rw [hvalA,hvalB] at hv; exact hne hv
  have han : (a:V k)≠ -(b:V k) := fun h=> positiveLengths_noOpposite (b:V k) hposB (h ▸ hposA)
  have haa : (a:V k)≠ -(a:V k) := fun h=>positiveLengths_noOpposite (a:V k) hposA (h ▸ hposA)
  have hbb : (b:V k)≠ -(b:V k) := fun h=>positiveLengths_noOpposite (b:V k) hposB (h ▸ hposB)
  by_cases hau : IsUnit (a:V k)
  · exact odd_one_unit k hk hodd _ _ ha0 hb0 hab han (Or.inl hau)
  have hnu : ¬(k+1).Coprime a := fun hu=>hau ((ZMod.isUnit_iff_coprime a (k+1)).mpr hu.symm)
  obtain ⟨A,m,d,c,hA,hAo,hm,hmo,hd,hdm,hn,he,hco,hAb,hc⟩ :=
    grid_twist_parameters k a b hodd ha hfa hnu hg
  have hP : Nonempty (ColoredPair A m c) := by
    by_cases hc0 : c.val=0
    · exact hzero A m hA hAo hm hmo c hc0
    · obtain ⟨P,_⟩ := odd_nonzero_grid A m hA hAo hm hmo c hc0
      exact ⟨P⟩
  obtain ⟨P⟩ := hP
  rw [he] at haa hab han ⊢
  exact colored_pair_actual k A m d b hn (by omega) hco hAb c hc haa hbb hab han P

/-- The connected double-loop criterion is necessary as well as sufficient.
Reduction modulo a hypothetical common prime gives a contradiction. -/
theorem connected_gcd_one {n : ℕ} [NeZero n] (a b : ZMod n)
    (h : (doubleLoop a b).Connected) : n.gcd (a.val.gcd b.val)=1 := by
  by_contra hne
  have hnc : ¬n.Coprime (a.val.gcd b.val) := hne
  obtain ⟨p,hp,hdn,hdg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  exact connected_not_common_divisor hp.one_lt hdn a b h
    ⟨hdg.trans (Nat.gcd_dvd_left _ _),hdg.trans (Nat.gcd_dvd_right _ _)⟩

theorem doubleLoop_neg_left {n : ℕ} (a b : ZMod n) :
    doubleLoop (-a) b=doubleLoop a b := by
  ext x y
  change (x≠y ∧ (y-x= -a ∨ x-y= -a ∨ y-x=b ∨ x-y=b)) ↔
    (x≠y ∧ (y-x=a ∨ x-y=a ∨ y-x=b ∨ x-y=b))
  have h1 : y-x= -a ↔ x-y=a := by constructor <;> intro h <;> linear_combination -h
  have h2 : x-y= -a ↔ y-x=a := by constructor <;> intro h <;> linear_combination -h
  rw [h1,h2]
  tauto

theorem doubleLoop_swap {n : ℕ} (a b : ZMod n) : doubleLoop a b=doubleLoop b a := by
  ext x y
  change (x≠y ∧ (y-x=a ∨ x-y=a ∨ y-x=b ∨ x-y=b)) ↔
    (x≠y ∧ (y-x=b ∨ x-y=b ∨ y-x=a ∨ x-y=a))
  tauto

theorem doubleLoop_neg_right {n : ℕ} (a b : ZMod n) :
    doubleLoop a (-b)=doubleLoop a b := by rw [doubleLoop_swap a (-b),doubleLoop_neg_left,doubleLoop_swap]

theorem actual_positive_pair (k : ℕ) (hk : 2 ≤ k) (hodd : (k+1)%2=1)
    (a b : V k) (ha : a∈positiveLengths (k+1)) (hb : b∈positiveLengths (k+1))
    (hne : a≠b) (hc : (doubleLoop a b).Connected) (hzero : ZeroGridAt) : PairDecomp k a b := by
  obtain ⟨hA,hfa⟩ := (mem_positiveLengths_iff a).mp ha
  obtain ⟨hB,hfb⟩ := (mem_positiveLengths_iff b).mp hb
  have hd : a.val≠b.val := fun h=>hne (ZMod.val_injective _ h)
  have hg := connected_gcd_one a b hc
  simpa only [ZMod.natCast_zmod_val] using
    folded_pair_of_zero_grid k a.val b.val hk hodd hA hB hfa hfb hd hg hzero

theorem actual_connected_pair (k : ℕ) (hk : 2 ≤ k) (hodd : (k+1)%2=1)
    (a b : V k) (ha : a≠0) (hb : b≠0) (hne : a≠b) (hopp : a≠ -b)
    (hc : (doubleLoop a b).Connected) (hzero : ZeroGridAt) : PairDecomp k a b := by
  rcases positiveLengths_one_orientation hodd ha with hA|hA <;>
    rcases positiveLengths_one_orientation hodd hb with hB|hB
  · exact actual_positive_pair k hk hodd a b hA hB hne hc hzero
  · have h := actual_positive_pair k hk hodd a (-b) hA hB hopp (by rwa [doubleLoop_neg_right]) hzero
    exact pair_swap (pair_neg_left (pair_swap h))
  · have hn : -a≠b := fun h=>hopp (neg_eq_iff_eq_neg.mp h)
    exact pair_neg_left (actual_positive_pair k hk hodd (-a) b hA hB hn (by rwa [doubleLoop_neg_left]) hzero)
  · have hn : -a≠ -b := fun h=>hne (neg_injective h)
    have h := actual_positive_pair k hk hodd (-a) (-b) hA hB hn (by rwa [doubleLoop_neg_left,doubleLoop_neg_right]) hzero
    exact pair_neg_left (pair_swap (pair_neg_left (pair_swap h)))

#print axioms folded_pair_of_zero_grid
#print axioms connected_gcd_one
#print axioms doubleLoop_neg_left
#print axioms doubleLoop_swap
#print axioms doubleLoop_neg_right
#print axioms actual_positive_pair
#print axioms actual_connected_pair
end CompositeConnectedOddPairs
