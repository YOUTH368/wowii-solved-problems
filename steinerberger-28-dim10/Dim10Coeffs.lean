import Dim8Coeffs

namespace VarianceDTen
open VarianceDSix (binCoeff)

/-- Algebraic convolution of the sine^8 Fourier bands; geometry is separate. -/
def rawAngularCoeff (j : ℕ) : ℚ :=
  binCoeff j ^ 2 -
    (if 1 ≤ j then (8/5)*binCoeff (j-1)*binCoeff (j+1) else 0) +
    (if 2 ≤ j then (4/5)*binCoeff (j-2)*binCoeff (j+2) else 0) -
    (if 3 ≤ j then (8/35)*binCoeff (j-3)*binCoeff (j+3) else 0) +
    (if 4 ≤ j then (1/35)*binCoeff (j-4)*binCoeff (j+4) else 0)

def angularCoeffTen : ℕ → ℚ
  | 0 => 1
  | j+1 => angularCoeffTen j * ((2*(j:ℚ)-1)*(2*(j:ℚ)-9)/((20+4*(j:ℚ))*((j:ℚ)+1)))

set_option maxHeartbeats 2500000 in
theorem rawAngularCoeff_factor (n : ℕ) :
    rawAngularCoeff (n+4) = binCoeff (n+4)^2 *
      (22680/(((n:ℚ)+5)*((n:ℚ)+6)*((n:ℚ)+7)*((n:ℚ)+8)*
        (2*(n:ℚ)-1)*(2*(n:ℚ)+1)*(2*(n:ℚ)+3)*(2*(n:ℚ)+5))) := by
  unfold rawAngularCoeff
  rw [if_pos (by omega),if_pos (by omega),if_pos (by omega),if_pos (by omega)]
  rw [show n+4-1=n+3 by omega,show n+4-2=n+2 by omega,show n+4-3=n+1 by omega,show n+4-4=n by omega]
  change binCoeff (n+4)^2 -
     (8/5)*binCoeff (n+3)*binCoeff (n+5) +
     (4/5)*binCoeff (n+2)*binCoeff (n+6) -
     (8/35)*binCoeff (n+1)*binCoeff (n+7) +
     (1/35)*binCoeff n*binCoeff (n+8) = _
  simp only [binCoeff, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hA1 : (n:ℚ)+1 ≠ 0 := by positivity
  have hA2 : (n:ℚ)+2 ≠ 0 := by positivity
  have hA3 : (n:ℚ)+3 ≠ 0 := by positivity
  have hA4 : (n:ℚ)+4 ≠ 0 := by positivity
  have hA5 : (n:ℚ)+5 ≠ 0 := by positivity
  have hA6 : (n:ℚ)+6 ≠ 0 := by positivity
  have hA7 : (n:ℚ)+7 ≠ 0 := by positivity
  have hA8 : (n:ℚ)+8 ≠ 0 := by positivity
  have hG : 2*(n:ℚ)+1 ≠ 0 := by positivity
  have hH : 2*(n:ℚ)+3 ≠ 0 := by positivity
  have hI : 2*(n:ℚ)+5 ≠ 0 := by positivity
  field_simp [hA1,hA2,hA3,hA4,hA5,hA6,hA7,hA8,hG,hH,hI,VarianceDEight.odd_linear_ne n]
  ring

set_option maxHeartbeats 2500000 in
theorem rawAngularCoeff_eq (n : ℕ) : rawAngularCoeff n = angularCoeffTen n := by
  induction n with
  | zero => norm_num [rawAngularCoeff,binCoeff,angularCoeffTen]
  | succ n ih =>
    rcases n with _| ⟨_|⟨_|⟨_|n⟩⟩⟩
    · norm_num [rawAngularCoeff,binCoeff,angularCoeffTen]
    · norm_num [rawAngularCoeff,binCoeff,angularCoeffTen]
    · norm_num [rawAngularCoeff,binCoeff,angularCoeffTen]
    · norm_num [rawAngularCoeff,binCoeff,angularCoeffTen]
    · rw [show n+1+1+1+1+1 = (n+1)+4 by omega,rawAngularCoeff_factor,
        show angularCoeffTen ((n+1)+4)=angularCoeffTen (n+4) *
          ((2*((n+4:ℕ):ℚ)-1)*(2*((n+4:ℕ):ℚ)-9)/
            ((20+4*((n+4:ℕ):ℚ))*(((n+4:ℕ):ℚ)+1))) from rfl,
        ← ih,show n+1+1+1+1=n+4 by omega,rawAngularCoeff_factor,
        show binCoeff ((n+1)+4)=binCoeff (n+4)*((((n+4:ℕ):ℚ)-1/2)/(((n+4:ℕ):ℚ)+1)) from rfl]
      push_cast
      have hp₁ : 2*(n:ℚ)+1 ≠ 0 := by positivity
      have hp₂ : 2*(n:ℚ)+3 ≠ 0 := by positivity
      have hp₃ : 2*(n:ℚ)+5 ≠ 0 := by positivity
      have hp₄ : 2*(n:ℚ)+7 ≠ 0 := by positivity
      have hp₅ : 2*((n:ℚ)+1)-1 ≠ 0 := by linarith
      have ho' : -1+(n:ℚ)*2 ≠ 0 := by convert VarianceDEight.odd_linear_ne n using 1; ring
      field_simp [VarianceDEight.odd_linear_ne n,ho',hp₁,hp₂,hp₃,hp₄,hp₅]
      ring_nf
      field_simp [ho']
      ring

#print axioms rawAngularCoeff_factor
#print axioms rawAngularCoeff_eq
end VarianceDTen
