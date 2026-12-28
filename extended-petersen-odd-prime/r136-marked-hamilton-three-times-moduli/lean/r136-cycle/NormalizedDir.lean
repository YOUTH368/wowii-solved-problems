/- SPDX-License-Identifier: MIT -/
import GridKeyedAssembly

namespace ZeroShiftNormalize
open GridKeyedAssembly
theorem normalized_dir (k d L a t : ℕ) (hn : d*L=4*k+1)
    (hd : 1 < d) (ht3 : 3≤t) (htL : t≤L-2) (ha : d.Coprime a) :
    Function.Injective (actDir k d a 1 t) ∧
      ∀ i j, actDir k d a 1 t i ≠ -actDir k d a 1 t j := by
  let N := 4*k+1
  let f := ZMod.castHom (show d ∣ N from ⟨L,hn.symm⟩) (ZMod d)
  have hn0 : (a : ZMod d) ≠ 0 := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff a d).mp h
    have he := Nat.eq_one_of_dvd_coprimes ha (dvd_refl d) hh
    omega
  have hfA : f (a : ZMod N) = a := map_natCast f a
  have hfD : f (d : ZMod N) = 0 := by rw [map_natCast, ZMod.natCast_self]
  have hfT : f ((d*t : ℕ) : ZMod N) = 0 := by rw [map_natCast,Nat.cast_mul,ZMod.natCast_self,zero_mul]
  have hA : (a : ZMod N) ≠ 0 := by
    intro h
    apply hn0
    rw [← hfA,h,map_zero]
  have hAD : (a : ZMod N) ≠ d := by
    intro h
    exact hn0 (hfA.symm.trans ((congrArg f h).trans hfD))
  have hAT : (a : ZMod N) ≠ (d*t : ℕ) := by
    intro h
    exact hn0 (hfA.symm.trans ((congrArg f h).trans hfT))
  have hADn : (a : ZMod N) ≠ -(d : ZMod N) := by
    intro h
    apply hn0
    rw [←hfA,h,map_neg,hfD,neg_zero]
  have hATn : (a : ZMod N) ≠ -((d*t : ℕ) : ZMod N) := by
    intro h
    apply hn0
    rw [←hfA,h,map_neg,hfT,neg_zero]
  have byD : 0<d := by omega
  have hdt : d*t < N := by
    dsimp [N]
    rw [←hn]
    exact Nat.mul_lt_mul_of_pos_left (by omega) byD
  have hdn : d<N := by
    dsimp [N]
    rw [←hn]
    simpa using Nat.mul_lt_mul_of_pos_left (show 1<L by omega) byD
  have hdtpos : 0<d*t := Nat.mul_pos byD (by omega)
  have hsum : d+d*t<N := by
    dsimp [N]
    rw [←hn]
    calc
      d+d*t = d*(1+t) := by ring
      _ < d*L := Nat.mul_lt_mul_of_pos_left (by omega) byD
  have hvalD : (d : ZMod N).val = d := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hdn]
  have hvalT : ((d*t : ℕ) : ZMod N).val = d*t := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hdt]
  have hD : (d : ZMod N) ≠ 0 := by
    intro h
    rw [h,ZMod.val_zero] at hvalD
    omega
  have hT : ((d*t : ℕ) : ZMod N) ≠ 0 := by
    intro h
    rw [h,ZMod.val_zero] at hvalT
    omega
  have hDT : (d : ZMod N) ≠ (d*t : ℕ) := by
    intro he
    rw [he,hvalT] at hvalD
    have hle := Nat.mul_lt_mul_of_pos_left (show 1<t by omega) byD
    simp only [Nat.mul_one] at hle
    omega
  have hDTn : (d : ZMod N) ≠ -((d*t : ℕ) : ZMod N) := by
    intro he
    have hz := eq_neg_iff_add_eq_zero.mp he
    rw [←Nat.cast_add] at hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hsum,ZMod.val_zero] at hv
    omega
  have hodd : Odd N := ⟨2*k,by dsimp [N];omega⟩
  have hAAn := ZMod.ne_neg_self hodd hA
  have hDDn := ZMod.ne_neg_self hodd hD
  have hTTn := ZMod.ne_neg_self hodd hT
  have hDAn : (d : ZMod N) ≠ -(a : ZMod N) := fun h => hADn (by linear_combination h)
  have hTAn : ((d*t : ℕ) : ZMod N) ≠ -(a : ZMod N) := fun h => hATn (by linear_combination h)
  have hTDn : ((d*t : ℕ) : ZMod N) ≠ -(d : ZMod N) := fun h => hDTn (by linear_combination h)
  push_cast at hAT hDT hATn hTAn hDTn hTDn hTTn
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [actDir] at hij ⊢ <;>
      exact False.elim (by first | exact hAD hij | exact hAD hij.symm | exact hAT hij | exact hAT hij.symm | exact hDT hij | exact hDT hij.symm)
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [actDir] <;>
      first | exact hAAn | exact hDDn | exact hTTn | exact hADn | exact hATn | exact hDAn | exact hTAn | exact hDTn | exact hTDn

#print axioms normalized_dir
end ZeroShiftNormalize
