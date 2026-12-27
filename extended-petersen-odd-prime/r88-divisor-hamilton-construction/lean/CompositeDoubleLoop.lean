import Mathlib

namespace CompositeDoubleLoop
open Finset

/-- The actual simple, undirected double-loop Cayley graph. -/
def doubleLoop {n : ℕ} (a b : ZMod n) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ (y-x=a ∨ x-y=a ∨ y-x=b ∨ x-y=b)
  symm := ⟨by intro x y h; rcases h with ⟨hne,h⟩; exact ⟨hne.symm,by tauto⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem doubleLoop_adj_iff {n : ℕ} (a b x y : ZMod n)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (doubleLoop a b).Adj x y ↔ (y-x=a ∨ x-y=a ∨ y-x=b ∨ x-y=b) := by
  change (x ≠ y ∧ (y-x=a ∨ x-y=a ∨ y-x=b ∨ x-y=b)) ↔ _
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_,h⟩
    intro he
    subst y
    simp only [sub_self] at h
    rcases h with h|h|h|h
    · exact ha h.symm
    · exact ha h.symm
    · exact hb h.symm
    · exact hb h.symm

def translateHom {n : ℕ} (a b t : ZMod n) : doubleLoop a b →g doubleLoop a b where
  toFun x := x+t
  map_rel' := by
    intro x y h
    change x ≠ y ∧ (y-x=a ∨ x-y=a ∨ y-x=b ∨ x-y=b) at h
    change x+t ≠ y+t ∧ (y+t-(x+t)=a ∨ x+t-(y+t)=a ∨ y+t-(x+t)=b ∨ x+t-(y+t)=b)
    have h1 : y+t-(x+t)=y-x := by abel
    have h2 : x+t-(y+t)=x-y := by abel
    exact ⟨fun he => h.1 (add_right_cancel he), by rw [h1,h2]; exact h.2⟩

/-- Vertices accessible from 0 form an actual additive subgroup. -/
def reachableSubgroup {n : ℕ} (a b : ZMod n) : AddSubgroup (ZMod n) where
  carrier := {x | (doubleLoop a b).Reachable 0 x}
  zero_mem' := SimpleGraph.Reachable.refl _
  add_mem' := by
    intro x y hx hy
    have h := hy.map (translateHom a b x)
    have hh : (doubleLoop a b).Reachable x (x+y) := by simpa [translateHom,add_comm] using h
    exact hx.trans hh
  neg_mem' := by
    intro x hx
    have h := hx.symm.map (translateHom a b (-x))
    simpa [translateHom] using h

/-- The Bezout combination of the standard integer representatives lies in
the same actual reachability subgroup. -/
theorem reachable_gcd {n : ℕ} [NeZero n] (a b : ZMod n)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a.val.gcd b.val : ℕ) : ZMod n) ∈ reachableSubgroup a b := by
  let H := reachableSubgroup a b
  have haH : a ∈ H := by
    apply SimpleGraph.Adj.reachable
    apply (doubleLoop_adj_iff a b 0 a ha hb).mpr
    exact Or.inl (by simp)
  have hbH : b ∈ H := by
    apply SimpleGraph.Adj.reachable
    apply (doubleLoop_adj_iff a b 0 b ha hb).mpr
    exact Or.inr (Or.inr (Or.inl (by simp)))
  have hlin := H.add_mem (H.zsmul_mem haH (Nat.gcdA a.val b.val))
     (H.zsmul_mem hbH (Nat.gcdB a.val b.val))
  rw [zsmul_eq_mul,zsmul_eq_mul] at hlin
  have hg := congrArg (fun z : ℤ => (z : ZMod n)) (Nat.gcd_eq_gcd_ab a.val b.val)
  push_cast at hg
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hg
  change ((a.val.gcd b.val : ℕ) : ZMod n) ∈ H
  rw [hg,mul_comm a,mul_comm b]
  exact hlin

/-- The number-theoretic gcd criterion implies actual graph connectivity,
not just abstract connectivity of a formal orbit count. -/
theorem doubleLoop_connected {n : ℕ} [NeZero n] (a b : ZMod n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hg : n.gcd (a.val.gcd b.val)=1) :
    (doubleLoop a b).Connected := by
  let H := reachableSubgroup a b
  let g := a.val.gcd b.val
  have h_g : (g : ZMod n) ∈ H := reachable_gcd a b ha hb
  have hlin := H.zsmul_mem h_g (Nat.gcdB n g)
  rw [zsmul_eq_mul] at hlin
  have hBez := congrArg (fun z : ℤ => (z : ZMod n)) (Nat.gcd_eq_gcd_ab n g)
  push_cast at hBez
  rw [ZMod.natCast_self,zero_mul,zero_add] at hBez
  change n.gcd g=1 at hg
  rw [hg,Nat.cast_one] at hBez
  have hOne : (1 : ZMod n) ∈ H := by rw [hBez,mul_comm]; exact hlin
  have hall (z : ZMod n) : z ∈ H := by
    have hz := H.nsmul_mem hOne z.val
    rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at hz
    exact hz
  constructor
  · intro x y
    have hx : (doubleLoop a b).Reachable 0 x := hall x
    have hy : (doubleLoop a b).Reachable 0 y := hall y
    exact hx.symm.trans hy

noncomputable def doubleLoopDegree {n : ℕ} [NeZero n] (a b x : ZMod n) : ℕ :=
  letI : Fintype ((doubleLoop a b).neighborSet x) := Fintype.ofFinite _
  (doubleLoop a b).degree x

/-- Exact four distinct neighbors when the generators are distinct and no
generator is the negative of itself or the other. -/
theorem doubleLoop_degree {n : ℕ} [NeZero n] (a b x : ZMod n)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (haa : a ≠ -a) (hbb : b ≠ -b) (hab : a ≠ b) (hab' : a ≠ -b) :
    doubleLoopDegree a b x = 4 := by
  classical
  unfold doubleLoopDegree
  let G := doubleLoop a b
  let : Fintype (G.neighborSet x) := Fintype.ofFinite _
  have he : G.neighborFinset x={x+a,x-a,x+b,x-b} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton]
    rw [show G=doubleLoop a b from rfl, doubleLoop_adj_iff a b x y ha hb]
    constructor
    · intro hy
      rcases hy with hy|hy|hy|hy
      · exact Or.inl (by linear_combination hy)
      · exact Or.inr (Or.inl (by linear_combination -hy))
      · exact Or.inr (Or.inr (Or.inl (by linear_combination hy)))
      · exact Or.inr (Or.inr (Or.inr (by linear_combination -hy)))
    · intro hy
      rcases hy with rfl|rfl|rfl|rfl <;> simp
  change G.degree x=4
  rw [← SimpleGraph.card_neighborFinset_eq_degree,he]
  have h1 : x+a ≠ x-a := by
    intro h; apply haa; linear_combination h
  have h2 : x+a ≠ x+b := by
    intro h; apply hab; linear_combination h
  have h3 : x+a ≠ x-b := by
    intro h; apply hab'; linear_combination h
  have h4 : x-a ≠ x+b := by
    intro h; apply hab'; linear_combination -h
  have h5 : x-a ≠ x-b := by
    intro h; apply hab; linear_combination -h
  have h6 : x+b ≠ x-b := by
    intro h; apply hbb; linear_combination h
  simp [card_insert_of_notMem,h1,h2,h3,h4,h5,h6]

#print axioms doubleLoop_adj_iff
#print axioms reachable_gcd
#print axioms doubleLoop_connected
#print axioms doubleLoop_degree

end CompositeDoubleLoop
