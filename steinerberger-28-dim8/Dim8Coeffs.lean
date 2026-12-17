import Dim6Coeffs

namespace VarianceDEight
open VarianceDSix

/-- The coefficient obtained by expanding the four Fourier bands of the
normalized sine-to-the-sixth weight. This lemma does not yet identify it
with the eight-dimensional geometric angular integral. -/
def rawAngularCoeff (j : ℕ) : ℚ :=
  binCoeff j ^ 2 -
    (if 1 ≤ j then (3/2)*binCoeff (j-1)*binCoeff (j+1) else 0) +
    (if 2 ≤ j then (3/5)*binCoeff (j-2)*binCoeff (j+2) else 0) -
    (if 3 ≤ j then (1/10)*binCoeff (j-3)*binCoeff (j+3) else 0)

def angularCoeffEight : ℕ → ℚ
  | 0 => 1
  | j+1 => angularCoeffEight j * ((2*(j:ℚ)-1)*(2*(j:ℚ)-7)/((16+4*(j:ℚ))*((j:ℚ)+1)))

theorem odd_linear_ne (n : ℕ) : 2*(n:ℚ)-1 ≠ 0 := by
  rcases n with _|n
  · norm_num
  · push_cast
    have : (0:ℚ) ≤ n := by positivity
    linarith

theorem rawAngularCoeff_factor (n : ℕ) :
    rawAngularCoeff (n+3) = binCoeff (n+3)^2 *
      (-630/(((n:ℚ)+4)*((n:ℚ)+5)*((n:ℚ)+6)*(2*(n:ℚ)-1)*(2*(n:ℚ)+1)*(2*(n:ℚ)+3))) := by
  unfold rawAngularCoeff
  rw [if_pos (by omega),if_pos (by omega),if_pos (by omega)]
  rw [show n+3-1=n+2 by omega,show n+3-2=n+1 by omega,show n+3-3=n by omega]
  change binCoeff (n+3)^2 -
     (3/2)*binCoeff (n+2)*binCoeff (n+4) +
     (3/5)*binCoeff (n+1)*binCoeff (n+5) -
     (1/10)*binCoeff n*binCoeff (n+6) = _
  simp only [binCoeff, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hA : (n:ℚ)+1 ≠ 0 := by positivity
  have hB : (n:ℚ)+2 ≠ 0 := by positivity
  have hC : (n:ℚ)+3 ≠ 0 := by positivity
  have hD : (n:ℚ)+4 ≠ 0 := by positivity
  have hE : (n:ℚ)+5 ≠ 0 := by positivity
  have hF : (n:ℚ)+6 ≠ 0 := by positivity
  have hG : 2*(n:ℚ)+1 ≠ 0 := by positivity
  have hH : 2*(n:ℚ)+3 ≠ 0 := by positivity
  field_simp [hA,hB,hC,hD,hE,hF,hG,hH,odd_linear_ne n]
  ring

theorem rawAngularCoeff_eq (n : ℕ) : rawAngularCoeff n = angularCoeffEight n := by
  induction n with
  | zero => norm_num [rawAngularCoeff,binCoeff,angularCoeffEight]
  | succ n ih =>
    rcases n with _| ⟨_|⟨_|n⟩⟩
    · norm_num [rawAngularCoeff,binCoeff,angularCoeffEight]
    · norm_num [rawAngularCoeff,binCoeff,angularCoeffEight]
    · norm_num [rawAngularCoeff,binCoeff,angularCoeffEight]
    · rw [show n+1+1+1+1 = (n+1)+3 by omega,rawAngularCoeff_factor,
        show angularCoeffEight ((n+1)+3)=angularCoeffEight (n+3) *
          ((2*((n+3:ℕ):ℚ)-1)*(2*((n+3:ℕ):ℚ)-7)/
            ((16+4*((n+3:ℕ):ℚ))*(((n+3:ℕ):ℚ)+1))) from rfl,
        ← ih,show n+1+1+1=n+3 by omega,rawAngularCoeff_factor,
        show binCoeff ((n+1)+3)=binCoeff (n+3)*((((n+3:ℕ):ℚ)-1/2)/(((n+3:ℕ):ℚ)+1)) from rfl]
      push_cast
      have hp₁ : 2*(n:ℚ)+1 ≠ 0 := by positivity
      have hp₂ : 2*(n:ℚ)+3 ≠ 0 := by positivity
      have hp₃ : 2*(n:ℚ)+5 ≠ 0 := by positivity
      have hp₄ : 2*((n:ℚ)+1)-1 ≠ 0 := by linarith
      have ho' : -1+(n:ℚ)*2 ≠ 0 := by convert odd_linear_ne n using 1; ring
      field_simp [odd_linear_ne n,ho',hp₁,hp₂,hp₃,hp₄]
      ring_nf
      field_simp [ho']
      ring

#print axioms rawAngularCoeff_factor
#print axioms rawAngularCoeff_eq
end VarianceDEight
