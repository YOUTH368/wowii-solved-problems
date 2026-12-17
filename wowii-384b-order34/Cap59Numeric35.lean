import AffineMulti35

namespace Wowii384b.Marking
open Finset

def cap59Mask : Caps39 := fun j => decide (j.val≠2)

theorem cap59_mask_of_code : ∀ m : Caps39, caps39Code m=59 → m=cap59Mask := by decide +kernel

def cap59Share : ℤ := 5643456
def cap59Low : ℤ := 1352078

def cap59Fast (d : ℕ) (a b : Bool) : ℕ :=
  if a && b then fastGuarded 31 20 1 else
  if a || b then fastCapOne 32 d 20 else fastNominal 32 d 20

def cap59Price (a b : Bool) : ℤ :=
  (if a then cap59Share else 0)+(if b then cap59Low else 0)

def cap59Floor (d : ℕ) : ℤ :=
  min ((cap59Fast d false false : ℤ)-cap59Price false false)
    (min ((cap59Fast d true false : ℤ)-cap59Price true false)
      (min ((cap59Fast d false true : ℤ)-cap59Price false true)
        ((cap59Fast d true true : ℤ)-cap59Price true true)))

def cap59Sum : ℤ := ∑ i : Fin 33, if i.val=8 then 0 else cap59Floor (caps39Degree cap59Mask i.val)

theorem cap59_floor_le (d : ℕ) (a b : Bool) :
    cap59Floor d+cap59Price a b≤
      (availableSlotWeight 32 d 20 ((if a then 1 else 0)+(if b then 1 else 0)) : ℤ) := by
  have h : cap59Floor d+cap59Price a b≤(cap59Fast d a b : ℤ) := by
    cases a <;> cases b <;> simp only [cap59Floor,←le_sub_iff_add_le,inf_le_iff,le_refl,true_or,or_true]
  cases a <;> cases b <;>
    simpa [cap59Fast,availableSlotWeight,fastGuarded_eq,fastCapOne_eq,fastNominal_eq] using h

set_option maxRecDepth 19000 in
set_option maxHeartbeats 0 in
theorem cap59_exact_score :
    (fastChoose 32 20*17 : ℤ) <
      cap59Sum+5*cap59Share+2*cap59Low+(fastAlwaysCenter 32 5 20 : ℤ)+fastChoose 30 20 := by
  decide +kernel

#print axioms cap59_floor_le
#print axioms cap59_exact_score
end Wowii384b.Marking
