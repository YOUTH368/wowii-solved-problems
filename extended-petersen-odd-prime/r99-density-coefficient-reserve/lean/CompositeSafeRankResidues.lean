/- SPDX-License-Identifier: MIT -/
import CompositeAdjacentCRT
import CompositeFixedRadicalCapacity

namespace CompositeSafeRankResidues
open Finset CompositeFixedRadicalCapacity CompositeAdjacentCRT

def safeResidues (n D : ℕ) : Finset ℕ :=
  (Icc 1 D).filter fun i=>n.Coprime (2*i-1) ∧ n.Coprime (2*i)

theorem coprime_radical_iff (n D a : ℕ) (hn : 0<n) (hD : D=radical n) :
    n.Coprime a ↔ D.Coprime a := by
  constructor
  · intro h
    apply h.of_dvd_left
    rw [hD]
    exact radical_dvd n
  · intro h
    by_contra! hnc
    obtain ⟨p,hp,hdn,hda⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hd : p∣D := by
      rw [hD,radical]
      exact dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hdn,by omega⟩)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,hda⟩) h

theorem safeResidues_period (n D i t : ℕ) (hn : 0<n) (hD : D=radical n)
    (hi : 1 ≤ i) :
    (n.Coprime (2*(D*t+i)-1) ∧ n.Coprime (2*(D*t+i))) ↔
    (n.Coprime (2*i-1) ∧ n.Coprime (2*i)) := by
  simp only [coprime_radical_iff n D _ hn hD]
  have h1 : 2*(D*t+i)-1=2*i-1+D*(2*t) := by
    have he : 2*(D*t)=D*(2*t) := by ring
    rw [Nat.mul_add,he]
    omega
  have h2 : 2*(D*t+i)=2*i+D*(2*t) := by ring
  rw [h1,h2,Nat.coprime_add_mul_left_right,Nat.coprime_add_mul_left_right]

theorem positive_rank_equiv (D : ℕ) (hD : 0<D) :
    ∃ e : {i : ℕ // i∈Icc 1 D} ≃ ZMod D, ∀ i, e i = ((i.val-1:ℕ):ZMod D) := by
  have : NeZero D := ⟨by omega⟩
  let e : {i : ℕ // i∈Icc 1 D} ≃ ZMod D :=
    { toFun := fun i=>((i.val-1:ℕ):ZMod D)
      invFun := fun x=>⟨x.val+1,mem_Icc.mpr ⟨by omega,by have h:=ZMod.val_lt x; omega⟩⟩
      left_inv := by
        intro i
        apply Subtype.ext
        obtain ⟨h1,h2⟩ := mem_Icc.mp i.property
        change (((i.val-1:ℕ):ZMod D).val)+1=i.val
        rw [ZMod.val_natCast_of_lt (by omega)]
        omega
      right_inv := by intro x; change ((x.val+1-1:ℕ):ZMod D)=x; simp }
  exact ⟨e,fun _=>rfl⟩

theorem safeResidues_card (n D : ℕ) (hn : 0<n) (hodd : n%2=1)
    (hD : D=radical n) :
    (safeResidues n D).card=∏ p∈n.primeFactors,(p-2) := by
  classical
  have hDp : 0<D := hD ▸ radical_pos _
  have : NeZero D := ⟨by omega⟩
  have hdvd : D∣n := hD.symm ▸ radical_dvd n
  have hnot : ¬2∣D := fun h=>by have hz:=Nat.mod_eq_zero_of_dvd (h.trans hdvd); omega
  have hu : IsUnit (2:ZMod D) := by
    change IsUnit ((2:ℕ):ZMod D)
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.prime_two.coprime_iff_not_dvd).mpr hnot
  obtain ⟨u,hu⟩ := hu
  obtain ⟨e,he⟩ := positive_rank_equiv D hDp
  let f := (e.trans (Units.mulLeft u)).trans (Equiv.addRight (1:ZMod D))
  have hf : ∀ i : {i : ℕ // i∈Icc 1 D}, f i=((2*i.val-1:ℕ):ZMod D) := by
    intro i
    have hi := (mem_Icc.mp i.property).1
    change (u:ZMod D)*e i+1=_
    rw [hu,he]
    have heq : 2*i.val-1=2*(i.val-1)+1 := by omega
    rw [heq,Nat.cast_add,Nat.cast_mul]
    norm_num
  let g : {i : {i : ℕ // i∈Icc 1 D} // n.Coprime (2*i.val-1) ∧ n.Coprime (2*i.val)} ≃ Adjacent D := by
    unfold Adjacent
    apply Equiv.subtypeEquiv f
    intro i
    have hi := (mem_Icc.mp i.property).1
    rw [hf]
    have h2 : ((2*i.val-1:ℕ):ZMod D)+1=((2*i.val:ℕ):ZMod D) := by
      calc
        _ = ((2*i.val-1+1:ℕ):ZMod D) := by simp only [Nat.cast_add,Nat.cast_one]
        _ = _ := congrArg (fun x : ℕ=>(x:ZMod D)) (by omega)
    rw [h2,ZMod.isUnit_iff_coprime,ZMod.isUnit_iff_coprime]
    simp only [coprime_radical_iff n D _ hn hD]
    exact and_congr Nat.coprime_comm Nat.coprime_comm
  have hcard : (safeResidues n D).card=Nat.card (Adjacent D) := by
    let h : {i : ℕ // i∈safeResidues n D} ≃
        {i : {i : ℕ // i∈Icc 1 D} // n.Coprime (2*i.val-1) ∧ n.Coprime (2*i.val)} :=
      { toFun := fun i=>⟨⟨i.val,(mem_filter.mp i.property).1⟩,(mem_filter.mp i.property).2⟩
        invFun := fun i=>⟨i.val.val,mem_filter.mpr ⟨i.val.property,i.property⟩⟩
        left_inv := fun _=>rfl
        right_inv := fun _=>rfl }
    rw [←Nat.card_congr g,←Nat.card_congr h,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [hcard,hD]
  exact adjacent_prime_product _ (fun p hp=>Nat.prime_of_mem_primeFactors hp)

#print axioms coprime_radical_iff
#print axioms safeResidues_period
#print axioms positive_rank_equiv
#print axioms safeResidues_card
end CompositeSafeRankResidues
