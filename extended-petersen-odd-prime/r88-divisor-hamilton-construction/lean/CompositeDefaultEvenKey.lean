import CompositeSignedFamilies

namespace CompositeDefaultEvenKey
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral EvenEPG
open CompositeIntegerRainbow CompositeSignedFamilies Finset

abbrev W (h : ℕ) := ZMod (4*(2*h)+1)

def defaultEvenDiff (h : ℕ) (b : Bool) (i : Fin (2*h)) : W h :=
  compositeIntSlotDiff (2*h) (slotInt h (fun _=>false)) b i

def defaultEvenLabel (h : ℕ) (q : Fin (2*(2*h))) : W h :=
  zLabel (2*h) (label h (fun _=>false)) q

theorem defaultEven_admissible (h : ℕ) : admissible h (fun _=>false) := by
  simp [admissible]

theorem defaultEvenDiff_injective (h : ℕ) (hh : 1≤h) :
    Function.Injective (fun p : Bool × Fin (2*h) => defaultEvenDiff h p.1 p.2) := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  rintro ⟨b,i⟩ ⟨c,j⟩ hEq
  have hi : (i.val:ℤ)<2*(h:ℤ) := by exact_mod_cast i.isLt
  have hj : (j.val:ℤ)<2*(h:ℤ) := by exact_mod_cast j.isLt
  have h0i : 0≤(i.val:ℤ) := by positivity
  have h0j : 0≤(j.val:ℤ) := by positivity
  have hbi := slotInt_bounds (fun _=>false) b hhi h0i hi
  have hcj := slotInt_bounds (fun _=>false) c hhi h0j hj
  have he : slotInt (h:ℤ) (fun _=>false) b i.val =
      slotInt (h:ℤ) (fun _=>false) c j.val := by
    apply intLength_cast_inj (k:=2*h) (by exact ⟨hbi.1, by push_cast; omega⟩)
      (by exact ⟨hcj.1, by push_cast; omega⟩)
    exact hEq
  obtain ⟨hbc,hij⟩ := slotInt_inj (fun _=>false) b c hhi h0i hi h0j hj he
  exact Prod.ext hbc (Fin.ext (by exact_mod_cast hij))

theorem defaultEvenDiff_positive (h : ℕ) (hh : 1≤h) (b : Bool) (i : Fin (2*h)) :
    defaultEvenDiff h b i ∈ positiveLengths (4*(2*h)+1) := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  have hi : (i.val:ℤ)<2*(h:ℤ) := by exact_mod_cast i.isLt
  have hb := slotInt_bounds (fun _=>false) b hhi (by positivity) hi
  exact intLength_mem_pos (k:=2*h) ⟨hb.1, by push_cast; omega⟩

/-- The actual positive modular value is the unswapped integer slot length. -/
theorem defaultEvenDiff_val (h : ℕ) (hh : 1≤h) (b : Bool) (i : Fin (2*h)) :
    ((defaultEvenDiff h b i).val:ℤ)=slotInt (h:ℤ) (fun _=>false) b i.val := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  have hi : (i.val:ℤ)<2*(h:ℤ) := by exact_mod_cast i.isLt
  have hb := slotInt_bounds (fun _=>false) b hhi (by positivity) hi
  change (((slotInt (h:ℤ) (fun _=>false) b i.val : W h)).val:ℤ)=_
  rw [ZMod.val_intCast,Int.emod_eq_of_lt (by omega)]
  push_cast
  omega

theorem defaultEvenDiff_surj (h : ℕ) (hh : 1≤h) (x : W h)
    (hx : x∈positiveLengths (4*(2*h)+1)) :
    ∃ b i, defaultEvenDiff h b i=x := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  have hxv := (mem_positiveLengths_iff x).mp hx
  have hx0 : 1≤(x.val:ℤ) := by exact_mod_cast hxv.1
  have hx1 : (x.val:ℤ)≤4*(h:ℤ) := by
    have ht : x.val≤4*h := by omega
    exact_mod_cast ht
  obtain ⟨b,j,hj,hju,he⟩ := slotInt_surj (fun _=>false) hhi hx0 hx1
  let i : Fin (2*h) := ⟨j.toNat,by omega⟩
  refine ⟨b,i,ZMod.val_injective _ ?_⟩
  have hij : (i.val:ℤ)=j := by dsimp [i]; omega
  have hv := defaultEvenDiff_val h hh b i
  rw [hij,he] at hv
  exact_mod_cast hv

theorem defaultEvenLabel_injective (h : ℕ) (hh : 1≤h) :
    Function.Injective (defaultEvenLabel h) := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  apply zLabel_injective
  · intro q hq hu
    push_cast at hu ⊢
    obtain ⟨h1,h2⟩ := label_range hhi (defaultEven_admissible h) hq (by omega)
    exact ⟨h1,by omega⟩
  · intro q r hq hqr hru he
    push_cast at hru
    exact (ne_of_lt hqr) (label_inj hhi (defaultEven_admissible h) hq (by omega) (by omega) (by omega) he)

theorem defaultEven_key (h : ℕ) (hh : 1≤h) (b : Bool) (i : Fin (2*h)) :
    s((pairForSide (defaultEvenLabel h) b i).1,(pairForSide (defaultEvenLabel h) b i).2) ∈
      edgeOrbit (defaultEvenDiff h b i) := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  have hi : (i.val:ℤ)<2*(h:ℤ) := by exact_mod_cast i.isLt
  cases b
  · exact zLabel_left_orbit (label h (fun _=>false)) i _
      (left_cyclic_length hhi (defaultEven_admissible h) (by positivity) hi)
  · exact zLabel_right_orbit (label h (fun _=>false)) i _
      (right_cyclic_length hhi (defaultEven_admissible h) (by positivity) hi)

/-- Unswapped false layer uses every positive odd length, true the positive even lengths. -/
theorem defaultEvenDiff_parity (h : ℕ) (hh : 1≤h) (b : Bool) (i : Fin (2*h)) :
    (defaultEvenDiff h b i).val%2 = if b then 0 else 1 := by
  have hv := defaultEvenDiff_val h hh b i
  have hpar : ((defaultEvenDiff h b i).val:ℤ)%2 = if b then 0 else 1 := by
    rw [hv]
    cases b <;> simp [slotInt,oddLen,evenLen]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hpar ⊢ <;> exact_mod_cast hpar

/-- Division by any positive odd divisor of a slot value produces another
slot on exactly the same side; the actual modular slot order is retained. -/
theorem defaultEven_division_closed (h : ℕ) (hh : 1≤h) (p : ℕ)
    (hp : 0<p) (hodd : p%2=1) (b : Bool) (i : Fin (2*h))
    (hdiv : p∣(defaultEvenDiff h b i).val) :
    ∃ j : Fin (2*h), (defaultEvenDiff h b j).val=(defaultEvenDiff h b i).val/p := by
  let a := (defaultEvenDiff h b i).val
  obtain ⟨q,hq⟩ := hdiv
  change a=p*q at hq
  have hap := (mem_positiveLengths_iff (defaultEvenDiff h b i)).mp (defaultEvenDiff_positive h hh b i)
  change 0<a ∧ 2*a<4*(2*h)+1 at hap
  have hq0 : 0<q := by
    by_contra! hqz
    have he : q=0 := by omega
    rw [he,mul_zero] at hq
    omega
  have hqa : q≤a := by
    rw [hq]
    exact (Nat.mul_le_mul_right q (show 1≤p by omega)).trans' (by simp)
  have hqmax : q≤4*h := by omega
  have hcast : (q:W h)∈positiveLengths (4*(2*h)+1) := by
    apply (mem_positiveLengths_iff _).mpr
    have hlt : q<4*(2*h)+1 := by omega
    rw [ZMod.val_natCast_of_lt hlt]
    constructor <;> omega
  obtain ⟨c,j,hj⟩ := defaultEvenDiff_surj h hh _ hcast
  have hjv : (defaultEvenDiff h c j).val=q := by
    rw [hj,ZMod.val_natCast_of_lt (by omega)]
  have hbpar := defaultEvenDiff_parity h hh b i
  change a%2=if b then 0 else 1 at hbpar
  have hcpar := defaultEvenDiff_parity h hh c j
  rw [hjv] at hcpar
  have hpar : a%2=q%2 := by
    rw [hq,Nat.mul_mod,hodd,one_mul,Nat.mod_mod]
  have hbc : c=b := by
    cases b <;> cases c <;> simp at hbpar hcpar ⊢ <;> omega
  subst c
  refine ⟨j,?_⟩
  rw [hjv,show (defaultEvenDiff h b i).val=a from rfl,hq,Nat.mul_div_cancel_left _ hp]

#print axioms defaultEvenDiff_injective
#print axioms defaultEvenDiff_positive
#print axioms defaultEvenDiff_val
#print axioms defaultEvenDiff_surj
#print axioms defaultEvenLabel_injective
#print axioms defaultEven_key
#print axioms defaultEvenDiff_parity
#print axioms defaultEven_division_closed

end CompositeDefaultEvenKey
