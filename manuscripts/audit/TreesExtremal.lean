import TreesRuzsa
import TreesPrimes
import TreesReal

noncomputable section
open Filter Topology
namespace CaterpillarTwins.Refined

def attainable (n m : ℕ) := ∃ s > 0, ∃ w : Fin s → ℕ,
    n = s + ∑ i, w i ∧ ¬ hasTwins (cat w) (m+1)
def f (n : ℕ) := sInf {m | attainable n m}

theorem extremal_meaning (n m : ℕ) :
    attainable n m ↔ ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      isCaterpillar G ∧ Fintype.card V = n ∧ ¬ hasTwins G (m+1) := by
  constructor
  · rintro ⟨s,hs,w,hn,hh⟩
    exact ⟨Vert w,inferInstance,cat w,⟨s,hs,w,⟨SimpleGraph.Iso.refl⟩⟩,
      (cat_order w).trans hn.symm,hh⟩
  · rintro ⟨V,_,G,⟨s,hs,w,⟨e⟩⟩,rfl,h⟩
    exact ⟨s,hs,w,(Fintype.card_congr e.toEquiv).symm.trans (cat_order w),
      fun ht => h (hasTwins_copy e.toCopy ht)⟩

theorem f_spec {n : ℕ} (hn : 512 ≤ n) : attainable n (f n) := by
  obtain ⟨V,hV,G,hG,hc,hh⟩ := existential_upper_threshold hn
  let y := 5832*n^2
  have hy : attainable n y := by
    apply (extremal_meaning _ _).mpr
    refine ⟨V,hV,G,hG,hc,fun ht => ?_⟩
    have he : (y+1)^3 ≤ y := hh _ ht
    nlinarith [show 0 ≤ y^3 by positivity]
  exact Nat.sInf_mem (s := {m | attainable n m}) ⟨y,hy⟩

theorem lower_eventually (t : ℕ) (ht : 1 ≤ t) :
    ∀ᶠ n : ℕ in atTop, (t*n)^2 ≤ (2*t+10)^2*(f n)^3 := by
  filter_upwards [eventually_ge_atTop 512,eventually_gt_atTop (2*(t^2+1)*t+5*t^2+3)] with n hn hs
  obtain ⟨s,h,w,h1,h2⟩ := f_spec hn
  exact lower_coefficient w h h2 h1 ht hs

theorem upper_eventually (t : ℕ) (ht : 1 ≤ t) :
    ∀ᶠ n : ℕ in atTop, (2*t^3*f n)^3 ≤ ((3*t+12)*(t+1)^2)^3*n^2 := by
  filter_upwards [prime_for_ruler t ht] with n hh
  obtain ⟨p,hp,htp,hs,hn,hnear⟩ := hh
  have hp2 := hp.two_le
  obtain ⟨e,hu⟩ := Rulers.ruzsa hp
  obtain ⟨w,hw,hm⟩ := Rulers.distribute_on_ruler (by omega) hs e hu
  have hq : (n-p*(p-1)+(p-1)-1)/(p-1) ≤ p^2+3 := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hd : p-1+1 = p := by omega
    have hn' : n-p*(p-1)+(p-1)-1+p*(p-1) ≤ p^3+(p-1) := by omega
    nlinarith [congrArg (fun z : ℕ => p*z) hd,congrArg (fun z : ℕ => p^2*z) hd]
  have hf : f n ≤ (3*p^2+9)/2 := by
    apply Nat.sInf_le
    refine ⟨_,by exact Nat.mul_pos (by omega : 0 < p) (by omega),w,hw.symm,?_⟩
    intro he
    have h0 := hm _ he
    have hs' : p*(p-1) ≤ p^2 := by rw [sq]; gcongr; omega
    omega
  have h2 : 2*t*f n ≤ (3*t+12)*p^2 := by
    have h3 := Nat.mul_le_mul_left t (show 2*f n ≤ 3*p^2+9 by omega)
    nlinarith
  calc
    _ = (2*t*f n)^3 * (t^3)^2 := by ring
    _ ≤ ((3*t+12)*p^2)^3 * (t^3)^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 3)
    _ = (3*t+12)^3 * (t^3*p^3)^2 := by ring
    _ ≤ (3*t+12)^3 * ((t+1)^3*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnear 2)
    _ = _ := by ring
end CaterpillarTwins.Refined
