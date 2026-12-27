import CompositeUnitNormalize

namespace CompositeUnitNecessary
open Finset EPGOrbit CompositeDoubleLoop CompositeUnitNormalize CompositePairCycles

theorem nonunit_prime_pow_dvd {n p r : ℕ} [NeZero n] (hn : n=p^r) (hp : p.Prime)
    (hr : 0<r) (a : ZMod n) (ha : ¬IsUnit a) : p∣a.val := by
  by_contra hnp
  have hc : p.Coprime a.val := hp.coprime_iff_not_dvd.mpr hnp
  have hnc : (p^r).Coprime a.val := (Nat.coprime_pow_left_iff hr p a.val).mpr hc
  rw [←hn] at hnc
  apply ha
  rw [← ZMod.natCast_zmod_val a]
  exact (ZMod.isUnit_iff_coprime a.val n).mpr hnc.symm

/-- Reduction modulo a common divisor is constant along every graph walk. -/
theorem walk_cast_eq {n p : ℕ} [NeZero n] (hpn : p∣n) (a b : ZMod n)
    (ha : ZMod.castHom hpn (ZMod p) a=0) (hb : ZMod.castHom hpn (ZMod p) b=0)
    {x y : ZMod n} (w : (doubleLoop a b).Walk x y) :
    ZMod.castHom hpn (ZMod p) x = ZMod.castHom hpn (ZMod p) y := by
  let φ := ZMod.castHom hpn (ZMod p)
  induction w with
  | nil => rfl
  | @cons x y z hxy w ih =>
    change φ x=φ z
    have he : φ x=φ y := by
      change x≠y ∧ (y-x=a ∨ x-y=a ∨ y-x=b ∨ x-y=b) at hxy
      rcases hxy.2 with h|h|h|h
      · have he := congrArg φ h
        rw [map_sub,show φ a=0 from ha] at he
        exact (sub_eq_zero.mp he).symm
      · have he := congrArg φ h
        rw [map_sub,show φ a=0 from ha] at he
        exact sub_eq_zero.mp he
      · have he := congrArg φ h
        rw [map_sub,show φ b=0 from hb] at he
        exact (sub_eq_zero.mp he).symm
      · have he := congrArg φ h
        rw [map_sub,show φ b=0 from hb] at he
        exact sub_eq_zero.mp he
    exact he.trans ih

theorem connected_not_common_divisor {n p : ℕ} [NeZero n] (hp : 1<p) (hpn : p∣n)
    (a b : ZMod n) (hc : (doubleLoop a b).Connected) :
    ¬(p∣a.val ∧ p∣b.val) := by
  intro h
  let φ := ZMod.castHom hpn (ZMod p)
  have ha0 : φ a=0 := by
    rw [← ZMod.natCast_zmod_val a,map_natCast]
    exact (ZMod.natCast_eq_zero_iff a.val p).mpr h.1
  have hb0 : φ b=0 := by
    rw [← ZMod.natCast_zmod_val b,map_natCast]
    exact (ZMod.natCast_eq_zero_iff b.val p).mpr h.2
  obtain ⟨w⟩ := hc.preconnected 0 1
  have he := walk_cast_eq hpn a b ha0 hb0 w
  rw [map_zero,map_one] at he
  have hd := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using he.symm)
  have hEq := Nat.dvd_one.mp hd
  omega

/-- Any actual connected double-loop graph over a prime power has at least
one unit generator. This is a necessary condition, not a BFM assumption. -/
theorem connected_prime_pow_one_unit {n p r : ℕ} [NeZero n] (hn : n=p^r)
    (hp : p.Prime) (hr : 0<r) (a b : ZMod n) (hc : (doubleLoop a b).Connected) :
    IsUnit a ∨ IsUnit b := by
  by_contra! hh
  have hpn : p∣n := by rw [hn]; exact dvd_pow_self p (by omega)
  exact connected_not_common_divisor hp.one_lt hpn a b hc
    ⟨nonunit_prime_pow_dvd hn hp hr a hh.1, nonunit_prime_pow_dvd hn hp hr b hh.2⟩

theorem triple_card_le {α : Type*} [DecidableEq α] (a b c : α) :
    ({a,b,c}:Finset α).card≤3 := by
  have h1 := card_insert_le b ({c}:Finset α)
  rw [card_singleton] at h1
  exact (card_insert_le a {b,c}).trans (by omega)

/-- Degree four rules out all collapsed directions; this is shown by
bounding the actual neighbor finset at 0. -/
theorem degree_four_distinct {n : ℕ} [NeZero n] (a b : ZMod n)
    (hd : doubleLoopDegree a b 0=4) :
    a≠0 ∧ b≠0 ∧ a≠b ∧ a≠-b := by
  classical
  let G := doubleLoop a b
  let : Fintype (G.neighborSet 0) := Fintype.ofFinite _
  have hsub : G.neighborFinset 0 ⊆ ({a,-a,b,-b}:Finset (ZMod n)) := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    have h := hx
    change 0≠x ∧ (x-0=a ∨ 0-x=a ∨ x-0=b ∨ 0-x=b) at h
    simp only [mem_insert,mem_singleton]
    rcases h.2 with h|h|h|h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (Or.inl (by simpa using congrArg Neg.neg h))
    · exact Or.inr (Or.inr (Or.inl (by simpa using h)))
    · exact Or.inr (Or.inr (Or.inr (by simpa using congrArg Neg.neg h)))
  have hc : 4≤({a,-a,b,-b}:Finset (ZMod n)).card := by
    have hle := card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    change doubleLoopDegree a b 0 ≤ _ at hle
    rwa [hd] at hle
  refine ⟨?_,?_,?_,?_⟩
  · intro ha
    have hsub' : ({a,-a,b,-b}:Finset (ZMod n))⊆{0,b,-b} := by
      intro x hx
      simpa [ha] using hx
    have hh := card_le_card hsub'
    have h3 := triple_card_le (0 : ZMod n) b (-b)
    omega
  · intro hb
    have hsub' : ({a,-a,b,-b}:Finset (ZMod n))⊆{a,-a,0} := by
      intro x hx
      simpa [hb] using hx
    have hh := card_le_card hsub'
    have h3 := triple_card_le a (-a) (0 : ZMod n)
    omega
  · intro hab
    have hsub' : ({a,-a,b,-b}:Finset (ZMod n))⊆{a,-a,a} := by
      intro x hx
      simp only [mem_insert,mem_singleton,←hab] at hx ⊢
      tauto
    have hh := card_le_card hsub'
    have h3 := triple_card_le a (-a) a
    omega
  · intro hab
    have hsub' : ({a,-a,b,-b}:Finset (ZMod n))⊆{b,-b,b} := by
      intro x hx
      simp only [mem_insert,mem_singleton,hab,neg_neg] at hx ⊢
      tauto
    have hh := card_le_card hsub'
    have h3 := triple_card_le b (-b) b
    omega

/-- Prime-power BFM interface follows from the one-unit decomposition
property, using actual graph connectivity necessity and degree. -/
theorem bfm_prime_pow_from_one_unit (k p r : ℕ) (hn : 4*k+1=p^r)
    (hp : p.Prime) (hr : 0<r) (hu : OneUnitAt k) : BFMAt k := by
  intro a b hc hd
  obtain ⟨ha,hb,hab,hnab⟩ := degree_four_distinct a b (hd 0)
  obtain ⟨c,d,hc',hd',hdis,hcov⟩ :=
    hu a b ha hb hab hnab (connected_prime_pow_one_unit hn hp hr a b hc)
  refine ⟨c,d,hc',hd',hdis,?_⟩
  rw [hcov]
  ext e
  refine Sym2.ind ?_ e
  intro x y
  rw [SimpleGraph.mem_edgeSet]
  change s(x,y) ∈ edgeCover {a,b} ↔ _
  rw [edgeCover_mem_iff,doubleLoop_adj_iff a b x y ha hb]
  simp only [mem_insert,mem_singleton]
  tauto

#print axioms nonunit_prime_pow_dvd
#print axioms walk_cast_eq
#print axioms connected_not_common_divisor
#print axioms connected_prime_pow_one_unit
#print axioms triple_card_le
#print axioms degree_four_distinct
#print axioms bfm_prime_pow_from_one_unit
end CompositeUnitNecessary
