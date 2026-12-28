/- SPDX-License-Identifier: MIT -/
import GridKeyedAssembly
namespace FoldedGridDirections
open GridKeyedAssembly
theorem cast_inj (k x y:ℕ) (hx:x≤2*k) (hy:y≤2*k) (h:(x:W k)=(y:W k)) : x=y := by
  have hh:=congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hh
theorem cast_no (k x y:ℕ) (hx:1≤x) (hx':x≤2*k) (hy:1≤y) (hy':y≤2*k) : (x:W k)≠-(y:W k) := by
  intro h
  have hm:(↑(x+y):W k)=0:=by rw [Nat.cast_add,h];ring
  have hd:(4*k+1)∣x+y:=(ZMod.natCast_eq_zero_iff _ _).mp hm
  have :=Nat.le_of_dvd (by omega : 0<x+y) hd
  omega
theorem folded (k d a b c:ℕ) (ha:1≤a) (ha':a≤2*k) (hb:1≤d*b) (hb':d*b≤2*k)
    (hc:1≤d*c) (hc':d*c≤2*k) (hab:a≠d*b) (hac:a≠d*c) (hbc:d*b≠d*c) :
    Function.Injective (actDir k d a b c) ∧ ∀i j,actDir k d a b c i≠-actDir k d a b c j := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · have h' : ((a:ℕ):W k)=(((d*b):ℕ):W k) := by simpa [actDir,Nat.cast_mul] using h
      exact (hab (cast_inj _ _ _ ha' hb' h')).elim
    · have h' : ((a:ℕ):W k)=(((d*c):ℕ):W k) := by simpa [actDir,Nat.cast_mul] using h
      exact (hac (cast_inj _ _ _ ha' hc' h')).elim
    · have h' : (((d*b):ℕ):W k)=((a:ℕ):W k) := by simpa [actDir,Nat.cast_mul] using h
      exact (hab (cast_inj _ _ _ ha' hb' h'.symm)).elim
    · rfl
    · have h' : (((d*b):ℕ):W k)=(((d*c):ℕ):W k) := by simpa [actDir,Nat.cast_mul] using h
      exact (hbc (cast_inj _ _ _ hb' hc' h')).elim
    · have h' : (((d*c):ℕ):W k)=((a:ℕ):W k) := by simpa [actDir,Nat.cast_mul] using h
      exact (hac (cast_inj _ _ _ ha' hc' h'.symm)).elim
    · have h' : (((d*c):ℕ):W k)=(((d*b):ℕ):W k) := by simpa [actDir,Nat.cast_mul] using h
      exact (hbc (cast_inj _ _ _ hb' hc' h'.symm)).elim
    · rfl
  · intro i j
    fin_cases i <;> fin_cases j
    · simpa [actDir,Nat.cast_mul] using cast_no _ _ _ ha ha' ha ha'
    · simpa [actDir,Nat.cast_mul] using cast_no _ _ _ ha ha' hb hb'
    · simpa [actDir,Nat.cast_mul] using cast_no _ _ _ ha ha' hc hc'
    · simpa [actDir,Nat.cast_mul] using cast_no _ _ _ hb hb' ha ha'
    · simpa [actDir,Nat.cast_mul] using cast_no _ _ _ hb hb' hb hb'
    · simpa [actDir,Nat.cast_mul] using cast_no _ _ _ hb hb' hc hc'
    · simpa [actDir,Nat.cast_mul] using cast_no _ _ _ hc hc' ha ha'
    · simpa [actDir,Nat.cast_mul] using cast_no _ _ _ hc hc' hb hb'
    · simpa [actDir,Nat.cast_mul] using cast_no _ _ _ hc hc' hc hc'
#print axioms cast_inj
#print axioms cast_no
#print axioms folded
end FoldedGridDirections
