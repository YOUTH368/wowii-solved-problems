/- SPDX-License-Identifier: MIT -/
import OddEPGClosedWalk
import HolePairing
import OrbitExactCover
set_option warningAsError true
namespace OddEPG
open Set EPGHole EPGOrbit

def evenPos {k : ℕ} (i : Fin k) : Fin (2*k) :=
  ⟨2*i.val,by have := i.isLt; omega⟩
def oddPos {k : ℕ} (i : Fin k) : Fin (2*k) :=
  ⟨2*i.val+1,by have := i.isLt; omega⟩
def nextEvenPos {k : ℕ} (i : Fin k) : Fin (2*k) :=
  ⟨if i.val+1=k then 0 else 2*i.val+2,by
    have := i.isLt
    split <;> omega⟩

def leftIndex {k : ℕ} (p : Fin (2*k)) : Fin k :=
  ⟨p.val/2,by have := p.isLt; omega⟩
def rightIndex {k : ℕ} (p : Fin (2*k)) : Fin k :=
  ⟨if p.val=0 then k-1 else (p.val-1)/2,by
    have := p.isLt
    split <;> omega⟩

theorem left_cover {k : ℕ} (p : Fin (2*k)) (i : Fin k) :
    (evenPos i=p ∨ oddPos i=p) ↔ i=leftIndex p := by
  rw [Fin.ext_iff,Fin.ext_iff,Fin.ext_iff]
  change (2*i.val=p.val ∨ 2*i.val+1=p.val) ↔ i.val=p.val/2
  omega

theorem right_cover {k : ℕ} (p : Fin (2*k)) (i : Fin k) :
    (oddPos i=p ∨ nextEvenPos i=p) ↔ i=rightIndex p := by
  rw [Fin.ext_iff,Fin.ext_iff,Fin.ext_iff]
  change (2*i.val+1=p.val ∨ (if i.val+1=k then 0 else 2*i.val+2)=p.val) ↔
    i.val=(if p.val=0 then k-1 else (p.val-1)/2)
  have hp := p.isLt
  have hi := i.isLt
  split <;> split <;> omega

def pairEdges {V : Type*} {k : ℕ} (f : Fin (2*k) → V)
    (a b : Fin k → Fin (2*k)) : List (Edge V) :=
  List.ofFn (fun i => (f (a i),f (b i)))

def leftEdges {V : Type*} {k : ℕ} (f : Fin (2*k) → V) : List (Edge V) :=
  pairEdges f evenPos oddPos

def rightEdges {V : Type*} {k : ℕ} (f : Fin (2*k) → V) : List (Edge V) :=
  pairEdges f oddPos nextEvenPos

/-- A partition of the position set into pairs gives exactly one incidence
at every used label, and none at unused labels. -/
theorem pairEdges_degree {V : Type*} [DecidableEq V] {k : ℕ}
    (f : Fin (2*k) → V) (hf : Function.Injective f) (v : V)
    (a b : Fin k → Fin (2*k)) (inv : Fin (2*k) → Fin k)
    (hcover : ∀ p i, (a i=p ∨ b i=p) ↔ i=inv p) :
    deg (pairEdges f a b) v = if v∈range f then 1 else 0 := by
  classical
  unfold deg pairEdges
  rw [List.ofFn_eq_map,List.countP_map]
  by_cases h : v∈range f
  · rw [if_pos h]
    obtain ⟨p,rfl⟩ := h
    have hh : (List.finRange k).countP
        ((fun e : Edge V => decide (e.1=f p ∨ e.2=f p)) ∘ fun i => (f (a i),f (b i))) =
        (List.finRange k).countP (fun i => i == inv p) := by
      apply List.countP_congr
      intro i _
      simp only [Function.comp_apply,decide_eq_true_eq,beq_iff_eq]
      constructor
      · intro he
        apply (hcover p i).mp
        exact he.elim (fun h => Or.inl (hf h)) (fun h => Or.inr (hf h))
      · intro he
        exact ((hcover p i).mpr he).elim (fun h => Or.inl (congrArg f h))
          (fun h => Or.inr (congrArg f h))
    rw [hh,← List.count_eq_countP,(List.nodup_finRange k).count]
    simp
  · rw [if_neg h]
    apply List.countP_eq_zero.mpr
    intro i _ hi
    simp only [Function.comp_apply,decide_eq_true_eq] at hi
    exact h (hi.elim (fun he => ⟨a i,he⟩) fun he => ⟨b i,he⟩)

theorem leftEdges_degree {V : Type*} [DecidableEq V] {k : ℕ}
    (f : Fin (2*k) → V) (hf : Function.Injective f) (v : V) :
    deg (leftEdges f) v = if v∈range f then 1 else 0 := by
  classical
  exact pairEdges_degree f hf v evenPos oddPos leftIndex left_cover

theorem rightEdges_degree {V : Type*} [DecidableEq V] {k : ℕ}
    (f : Fin (2*k) → V) (hf : Function.Injective f) (v : V) :
    deg (rightEdges f) v = if v∈range f then 1 else 0 := by
  classical
  exact pairEdges_degree f hf v oddPos nextEvenPos rightIndex right_cover

def zLabel (k : ℕ) (f : ℤ → ℤ) (q : Fin (2*k)) : ZMod (4*k+1) := f q.val

theorem zLabel_injective {k : ℕ} (f : ℤ → ℤ)
    (hR : ∀ q : ℤ, 0 ≤ q → q < 2*(k:ℤ) → 0 ≤ f q ∧ f q < 4*(k:ℤ)+1)
    (hI : ∀ q q' : ℤ, 0 ≤ q → q < q' → q'<2*(k:ℤ) → f q ≠ f q') :
    Function.Injective (zLabel k f) := by
  intro p q he
  have hp : (p.val:ℤ)<2*(k:ℤ) := by exact_mod_cast p.isLt
  have hq : (q.val:ℤ)<2*(k:ℤ) := by exact_mod_cast q.isLt
  have h₁ := hR p.val (by positivity) hp
  have h₂ := hR q.val (by positivity) hq
  change ((f p.val : ℤ):ZMod (4*k+1)) = ((f q.val : ℤ):ZMod (4*k+1)) at he
  rw [ZMod.intCast_eq_intCast_iff',show ((4*k+1:ℕ):ℤ)=4*(k:ℤ)+1 by push_cast;ring,
    Int.emod_eq_of_lt h₁.1 h₁.2,Int.emod_eq_of_lt h₂.1 h₂.2] at he
  have hh : (p.val:ℤ)=(q.val:ℤ) := by
    rcases lt_trichotomy (p.val:ℤ) (q.val:ℤ) with h|h|h
    · exact False.elim ((hI p.val q.val (by positivity) h hq) he)
    · exact h
    · exact False.elim ((hI q.val p.val (by positivity) h hp) he.symm)
  exact Fin.ext (by exact_mod_cast hh)

/-- The actual modular vertex labeling from case A or B is injective. -/
theorem aZLabel_injective (k : ℕ) (r : ℤ) (sw : ℤ → Bool)
    (hk : 3 ≤ (k:ℤ)) (hr : 4*r=3*((k:ℤ)+1)) (hW : WideA k r sw) :
    Function.Injective (zLabel k (aLabel k r sw)) :=
  zLabel_injective _ (fun _ h0 h1 => aLabel_range sw hk hr h0 h1 hW)
    (fun _ _ h0 hlt h1 => aLabel_distinct sw hk hr h0 hlt h1 hW)

theorem bZLabel_injective (k : ℕ) (r : ℤ) (sw : ℤ → Bool)
    (hk : 5 ≤ (k:ℤ)) (hr : 4*r=3*(k:ℤ)+1) (hW : WideB k r sw) :
    Function.Injective (zLabel k (bLabel k r sw)) :=
  zLabel_injective _ (fun _ h0 h1 => bLabel_range sw hk hr h0 h1 hW)
    (fun _ _ h0 hlt h1 => bLabel_distinct sw hk hr h0 hlt h1 hW)

/-- A bounded integer cyclic distance is an actual positive or negative
difference in the finite additive group. -/
theorem cyclicDist_orbit {k : ℕ} {x y d : ℤ} (h : cyclicDist k x y=d) :
    s((x:ZMod (4*k+1)),(y:ZMod (4*k+1)))∈edgeOrbit (d:ZMod (4*k+1)) := by
  apply (edgeOrbit_mem_iff _ _ _).mpr
  have hzero : (((4*(k:ℤ)+1 : ℤ):ZMod (4*k+1)))=0 := by
    rw [show 4*(k:ℤ)+1=((4*k+1:ℕ):ℤ) by push_cast; ring]
    simp only [Int.cast_natCast,ZMod.natCast_self]
  unfold cyclicDist at h
  by_cases h₀ : |y-x| ≤ 4*(k:ℤ)+1-|y-x|
  · rw [min_eq_left h₀] at h
    rcases le_or_gt 0 (y-x) with hp|hn
    · left
      rw [abs_of_nonneg hp] at h
      rw [← Int.cast_sub,h]
    · right
      rw [abs_of_nonpos hn.le] at h
      have h' : x-y=d := by omega
      rw [← Int.cast_sub,h']
  · rw [min_eq_right (le_of_not_ge h₀)] at h
    rcases le_or_gt 0 (y-x) with hp|hn
    · right
      rw [abs_of_nonneg hp] at h
      have h' : d=4*(k:ℤ)+1+(x-y) := by omega
      rw [h',Int.cast_add,hzero,zero_add,Int.cast_sub]
    · left
      rw [abs_of_nonpos hn.le] at h
      have h' : d=4*(k:ℤ)+1+(y-x) := by omega
      rw [h',Int.cast_add,hzero,zero_add,Int.cast_sub]

theorem zLabel_left_orbit {k : ℕ} (f : ℤ → ℤ) (i : Fin k) (d : ℤ)
    (h : cyclicDist k (f (2*(i.val:ℤ))) (f (2*(i.val:ℤ)+1))=d) :
    s((zLabel k f (evenPos i)),(zLabel k f (oddPos i)))∈edgeOrbit (d:ZMod (4*k+1)) := by
  have h' := cyclicDist_orbit h
  simpa [zLabel,evenPos,oddPos] using h'

theorem zLabel_right_orbit {k : ℕ} (f : ℤ → ℤ) (i : Fin k) (d : ℤ)
    (h : cyclicDist k (f (2*(i.val:ℤ)+1))
      (closeLabel k f (2*(i.val:ℤ)+2))=d) :
    s((zLabel k f (oddPos i)),(zLabel k f (nextEvenPos i)))∈edgeOrbit (d:ZMod (4*k+1)) := by
  have h' := cyclicDist_orbit h
  unfold zLabel oddPos nextEvenPos
  push_cast
  by_cases hq : i.val+1=k
  · simp only [hq,if_true]
    have he : 2*(i.val:ℤ)+2=2*(k:ℤ) := by exact_mod_cast (show 2*i.val+2=2*k by omega)
    simpa only [closeLabel,he,if_true,Int.cast_ofNat] using h'
  · simp only [hq,if_false]
    have he : 2*(i.val:ℤ)+2≠2*(k:ℤ) := by
      intro hh
      apply hq
      exact_mod_cast (show (i.val:ℤ)+1=k by omega)
    simpa only [closeLabel,if_neg he] using h'

theorem a_key_edge_orbits (k : ℕ) (r : ℤ) (sw : ℤ → Bool)
    (hk : 3 ≤ (k:ℤ)) (hr : 4*r=3*((k:ℤ)+1)) (hW : WideA k r sw) (hsp : sw r=false)
    (i : Fin k) :
    let j : ℤ := i.val+1
    let f := zLabel k (aLabel k r sw)
    s(f (evenPos i),f (oddPos i)) ∈ edgeOrbit (leftLength sw (aPairIndex k r j):ZMod (4*k+1)) ∧
    s(f (oddPos i),f (nextEvenPos i)) ∈ edgeOrbit (rightLength sw (aPairIndex k r j):ZMod (4*k+1)) := by
  let j : ℤ := i.val+1
  have hj : j∈Icc 1 (k:ℤ) := ⟨by dsimp [j]; omega,by dsimp [j]; have := i.isLt; omega⟩
  obtain ⟨h₁,h₂⟩ := a_closed_pair_lengths sw hk hr hW hsp hj
  have e0 : 2*j-2=2*(i.val:ℤ) := by dsimp [j]; ring
  have e1 : 2*j-1=2*(i.val:ℤ)+1 := by dsimp [j]; ring
  have e2 : 2*j=2*(i.val:ℤ)+2 := by dsimp [j]; ring
  rw [e0,e1] at h₁
  rw [e1,e2] at h₂
  exact ⟨zLabel_left_orbit _ i _ h₁,zLabel_right_orbit _ i _ h₂⟩

theorem b_key_edge_orbits (k : ℕ) (r : ℤ) (sw : ℤ → Bool)
    (hk : 5 ≤ (k:ℤ)) (hr : 4*r=3*(k:ℤ)+1) (hW : WideB k r sw)
    (hsp1 : sw 1=false) (hsp : sw r=false) (i : Fin k) :
    let j : ℤ := i.val+1
    let f := zLabel k (bLabel k r sw)
    s(f (evenPos i),f (oddPos i)) ∈ edgeOrbit (leftLength sw (bPairIndex k r j):ZMod (4*k+1)) ∧
    s(f (oddPos i),f (nextEvenPos i)) ∈ edgeOrbit (rightLength sw (bPairIndex k r j):ZMod (4*k+1)) := by
  let j : ℤ := i.val+1
  have hj : j∈Icc 1 (k:ℤ) := ⟨by dsimp [j]; omega,by dsimp [j]; have := i.isLt; omega⟩
  obtain ⟨h₁,h₂⟩ := b_closed_pair_lengths sw hk hr hW hsp1 hsp hj
  have e0 : 2*j-2=2*(i.val:ℤ) := by dsimp [j]; ring
  have e1 : 2*j-1=2*(i.val:ℤ)+1 := by dsimp [j]; ring
  have e2 : 2*j=2*(i.val:ℤ)+2 := by dsimp [j]; ring
  rw [e0,e1] at h₁
  rw [e1,e2] at h₂
  exact ⟨zLabel_left_orbit _ i _ h₁,zLabel_right_orbit _ i _ h₂⟩

#print axioms left_cover
#print axioms right_cover
#print axioms leftEdges_degree
#print axioms rightEdges_degree
#print axioms aZLabel_injective
#print axioms bZLabel_injective
#print axioms cyclicDist_orbit
#print axioms a_key_edge_orbits
#print axioms b_key_edge_orbits
end OddEPG
