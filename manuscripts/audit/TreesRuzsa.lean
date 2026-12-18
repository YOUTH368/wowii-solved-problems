import TreesCoefficients
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

noncomputable section
namespace CaterpillarTwins.Rulers

theorem ruzsa {p : ℕ} (hp : p.Prime) :
    ∃ e : Fin (p-1) ↪ Fin (p*(p-1)), UniqueDistances e := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  let : NeZero (p-1) := ⟨by omega⟩
  let : NeZero (p*(p-1)) := ⟨by exact mul_ne_zero hp.ne_zero (by omega)⟩
  let f := Fintype.equivFinOfCardEq (ZMod.card (p-1))
  let g : Multiplicative (ZMod (p-1)) ≃* (ZMod p)ˣ :=
    mulEquivOfCyclicCardEq (by
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card_units]
      rw [Fintype.card_congr (Multiplicative.ofAdd : ZMod (p-1) ≃ _).symm, ZMod.card])
  let x (i : Fin (p-1)) := f.symm i
  let y (i : Fin (p-1)) : ZMod p := g (Multiplicative.ofAdd (x i))
  have inj : Function.Injective y := by
    intro a b he
    exact f.symm.injective (Multiplicative.ofAdd.injective (g.injective (Units.ext he)))
  let c := ZMod.chineseRemainder ((Nat.coprime_self_sub_right (show 1 ≤ p by omega)).mpr
    (Nat.coprime_one_right p))
  let z (i : Fin (p-1)) := c.symm (y i,x i)
  let a (i : Fin (p-1)) : Fin (p*(p-1)) := ⟨(z i).val,ZMod.val_lt _⟩
  have az (i : Fin (p-1)) : ((a i).val : ZMod (p*(p-1))) = z i := ZMod.natCast_zmod_val _
  have cz (i : Fin (p-1)) : c (z i) = (y i,x i) := c.apply_symm_apply _
  have ia : Function.Injective a := by
    intro i j h
    have hh : z i = z j := by rw [← az,← az,h]
    apply inj
    exact congrArg Prod.fst ((cz i).symm.trans ((congrArg c hh).trans (cz j)))
  have sid (i j k l) (he : (a i).val + (a j).val = (a k).val + (a l).val) :
      (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
    have ht := congrArg (fun m : ℕ => (m : ZMod (p*(p-1)))) he
    simp only [Nat.cast_add,az] at ht
    have hs := congrArg c ht
    rw [map_add,map_add,cz,cz,cz,cz] at hs
    have h1 : y i + y j = y k + y l := congrArg Prod.fst hs
    have h2 : x i + x j = x k + x l := congrArg Prod.snd hs
    have h3 : y i*y j = y k*y l := by
      have h4 := congrArg (fun t => g (Multiplicative.ofAdd t)) h2
      simp only [ofAdd_add,map_mul] at h4
      exact congrArg Units.val h4
    have hh : (y i-y k)*(y i-y l) = 0 := by linear_combination y i*h1 - h3
    rcases mul_eq_zero.mp hh with h|h
    · have hi := sub_eq_zero.mp h
      rw [hi] at h1
      exact Or.inl ⟨inj hi,inj (add_left_cancel h1)⟩
    · have hi := sub_eq_zero.mp h
      rw [hi,add_comm (y k)] at h1
      exact Or.inr ⟨inj hi,inj (add_left_cancel h1)⟩
  refine ⟨⟨a,ia⟩,?_⟩
  intro i j k l hij hkl he
  simp only [Function.Embedding.coeFn_mk] at *
  have h : (a i).val + (a l).val = (a j).val + (a k).val ∨
      (a i).val + (a k).val = (a j).val + (a l).val := by omega
  rcases h with h|h
  · rcases sid i l j k h with ⟨rfl,_⟩|⟨rfl,rfl⟩
    · contradiction
    · exact Or.inl ⟨rfl,rfl⟩
  · rcases sid i k j l h with ⟨rfl,_⟩|⟨rfl,rfl⟩
    · contradiction
    · exact Or.inr ⟨rfl,rfl⟩
end CaterpillarTwins.Rulers
