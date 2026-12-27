/- SPDX-License-Identifier: MIT -/
import CompositeFixedSnakeEdges
import CompositeOddGridCoordinates
import CompositeOddPairPrimitives

namespace CompositeOddTwistTransport
open EPGOrbit CompositeOddGridCoordinates CompositeFixedIntervals CompositeFixedSnakeEdges
open CompositeOddPairPrimitives
abbrev X (m : ℕ) := ZMod m ⊕ (ℕ×ℕ)

/-- The grid has R inserted rows and the original row 0. -/
def good (m R : ℕ) : X m → Prop
  | Sum.inl _ => True
  | Sum.inr (r,c) => r < R  ∧  c < m

def point (k R d r j : ℕ) : V k := (r+(R+1)*(d*j):ℕ)

def place (k R m d : ℕ) : X m → V k
  | Sum.inl j => point k R d 0 j.val
  | Sum.inr (r,j) => point k R d (r+1) j

theorem point_inj (k R m d r s j l : ℕ) (hn : k+1=(R+1)*m)
    (_hm : 0 < m) (hd : m.Coprime d) (hr : r ≤ R) (hs : s ≤ R) (hj : j < m) (hl : l < m)
    (he : point k R d r j=point k R d s l) : r=s  ∧  j=l := by
  have h := generalCoord_injective (k+1) (R+1) m d 1 hn (by omega) hd (Nat.coprime_one_right _)
    (a₁:= (⟨r,by omega⟩,⟨j,hj⟩)) (a₂:=(⟨s,by omega⟩,⟨l,hl⟩)) (by simpa [generalCoord,point] using he)
  exact ⟨congrArg (fun x : Fin (R+1)×Fin m=>x.1.val) h,
    congrArg (fun x : Fin (R+1)×Fin m=>x.2.val) h⟩

theorem place_injOn (k R m d : ℕ) [NeZero m] (hn : k+1=(R+1)*m)
    (hd : m.Coprime d) : Set.InjOn (place k R m d) {x | good m R x} := by
  intro x hx y hy he
  cases x with
  | inl j =>
    cases y with
    | inl l =>
      have h := point_inj k R m d 0 0 j.val l.val hn (NeZero.pos m) hd
        (by omega) (by omega) j.val_lt l.val_lt he
      exact congrArg Sum.inl (ZMod.val_injective m h.2)
    | inr p =>
      rcases p with ⟨s,l⟩
      change s < R  ∧  l < m at hy
      have h := point_inj k R m d 0 (s+1) j.val l hn (NeZero.pos m) hd
        (by omega) (by omega) j.val_lt hy.2 he
      omega
  | inr p =>
    rcases p with ⟨r,j⟩
    change r < R  ∧  j < m at hx
    cases y with
    | inl l =>
      have h := point_inj k R m d (r+1) 0 j l.val hn (NeZero.pos m) hd
        (by omega) (by omega) hx.2 l.val_lt he
      omega
    | inr p =>
      rcases p with ⟨s,l⟩
      change s < R  ∧  l < m at hy
      obtain ⟨hr,hj⟩ := point_inj k R m d (r+1) (s+1) j l hn (NeZero.pos m) hd
        (by omega) (by omega) hx.2 hy.2 he
      have hrs : r=s := by omega
      simp [hrs,hj]

theorem place_surjGood (k R m d : ℕ) [NeZero m] (hn : k+1=(R+1)*m)
    (hd : m.Coprime d) : ∀ z : V k, ∃ x, good m R x  ∧  place k R m d x=z := by
  intro z
  obtain ⟨⟨r,j⟩,hj⟩ := (generalCoord_bijective (k+1) (R+1) m d 1 (by omega) hn (by omega) hd (Nat.coprime_one_right _)).surjective z
  by_cases hr : r.val=0
  · refine ⟨Sum.inl (j.val:ZMod m),trivial,?_⟩
    change point k R d 0 ((j.val:ZMod m).val)=z
    rw [ZMod.val_natCast_of_lt j.isLt]
    simpa [generalCoord,point,hr] using hj
  · refine ⟨Sum.inr (r.val-1,j.val),⟨by have := r.isLt; omega,j.isLt⟩,?_⟩
    change point k R d (r.val-1+1) j.val=z
    rw [show r.val-1+1=r.val by omega]
    simpa [generalCoord,point] using hj

theorem odd_column_mod (k A m d r j : ℕ) (hn:k+1=A*m) :
    ((r+A*(d*(j%m)):ℕ):V k)=((r+A*(d*j):ℕ):V k) := by
  simpa only [mul_one] using general_column_mod (k+1) A m d 1 r j hn

theorem point_vertical (k R m d r j : ℕ) (hn : k+1=(R+1)*m) :
    point k R d r ((j+1)%m)=point k R d r j+(((R+1)*d:ℕ):V k) := by
  unfold point
  rw [odd_column_mod k (R+1) m d r (j+1) hn]
  push_cast
  ring

theorem point_horizontal (k R d r j : ℕ) :
    point k R d (r+1) j=point k R d r j+1 := by
  unfold point
  push_cast
  ring

theorem point_wrap (k R m d j t : ℕ) (hn : k+1=(R+1)*m)
    (hmod : d*t≡1 [MOD m]) :
    point k R d 0 ((j+t)%m)=point k R d R j+1 := by
  have he := hmod.mul_left' (R+1)
  rw [←hn] at he
  have hcast : (((R+1)*(d*t):ℕ):V k)=(((R+1)*1:ℕ):V k) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  unfold point
  rw [odd_column_mod k (R+1) m d 0 (j+t) hn]
  push_cast at hcast ⊢
  calc
    _=((R:V k)+1)*(d:V k)*(j:V k)+((R:V k)+1)*((d:V k)*(t:V k)) := by ring
    _=_ := by rw [hcast]; ring

/-- At the old row use the switched vertical origin flags. The other
rows are assigned by the successor column not being an interval origin. -/
def verticalFlag (b : Bool) (m t r j : ℕ) : Prop :=
  if r=0 then if b then j=0  ∨  j=t else j ≠ 0  ∧  j ≠ t
  else ¬J b m (step m j)

/-- Both external row boundaries use the interval origin; the inner
boundaries alternate between interval start and interval end. -/
def horizontalFlag (b : Bool) (R m r j : ℕ) : Prop :=
  if r=0  ∨  r=R then J b m j
  else if r%2=1 then J b m (step m j) else J b m j

def colorEdge (k R m d t : ℕ) (b : Bool) (e : Sym2 (V k)) : Prop :=
  ∃ r j : ℕ, r ≤ R  ∧  j < m  ∧ 
    ((verticalFlag b m t r j  ∧  e=orbitEdge (((R+1)*d:ℕ):V k) (point k R d r j))  ∨ 
     (horizontalFlag b R m r j  ∧  e=orbitEdge 1 (point k R d r j)))

theorem color_flags_disjoint (R m t r j : ℕ) (hm : 0 < m) (_hj : j < m) :
    ¬(verticalFlag false m t r j  ∧  verticalFlag true m t r j)  ∧ 
    ¬(horizontalFlag false R m r j  ∧  horizontalFlag true R m r j) := by
  have hstep : step m j < m := Nat.mod_lt _ hm
  constructor
  · unfold verticalFlag J
    by_cases he : r=0 <;> (simp [he]; try omega)
  · unfold horizontalFlag J
    by_cases he : r=0  ∨  r=R
    · simp [he]
      omega
    · by_cases ho : r%2=1  <;> simp [he,ho]  <;> omega

theorem color_edge_disjoint (k R m d t : ℕ) (hn : k+1=(R+1)*m)
    (hm : 0 < m) (hd : m.Coprime d)
    (hpos : ({(((R+1)*d:ℕ):V k),1}:Finset (V k))⊆positiveLengths (k+1))
    (hne : (((R+1)*d:ℕ):V k) ≠ 1) (e : Sym2 (V k))
    (hF : colorEdge k R m d t false e) (hT : colorEdge k R m d t true e) : False := by
  have hno : NoOpposite ({(((R+1)*d:ℕ):V k),1}:Finset (V k)) := by
    intro a ha hn'
    exact positiveLengths_noOpposite a (hpos ha) (hpos hn')
  let a : V k := ((R+1)*d:ℕ)
  have ha : a∈({a,1}:Finset (V k)) := Finset.mem_insert_self _ _
  have h1 : (1:V k)∈({a,1}:Finset (V k)) := by simp
  obtain ⟨r,j,hr,hj,hF⟩ := hF
  obtain ⟨s,l,hs,hl,hT⟩ := hT
  rcases hF with ⟨hf,he⟩|⟨hf,he⟩  <;> rcases hT with ⟨ht,hg⟩|⟨ht,hg⟩
  · rcases (orbitEdge_eq_iff a a _ _).mp (he.symm.trans hg) with h|h
    · obtain ⟨rfl,rfl⟩ := point_inj k R m d r s j l hn hm hd hr hs hj hl h.1
      exact (color_flags_disjoint R m t r j hm hj).1 ⟨hf,ht⟩
    · exact hno a ha (h.2 ▸ ha)
  · rcases (orbitEdge_eq_iff a 1 _ _).mp (he.symm.trans hg) with h|h
    · exact hne h.2
    · exact hno 1 h1 (h.2 ▸ ha)
  · rcases (orbitEdge_eq_iff 1 a _ _).mp (he.symm.trans hg) with h|h
    · exact hne h.2.symm
    · exact hno a ha (h.2 ▸ h1)
  · rcases (orbitEdge_eq_iff 1 1 _ _).mp (he.symm.trans hg) with h|h
    · obtain ⟨rfl,rfl⟩ := point_inj k R m d r s j l hn hm hd hr hs hj hl h.1
      exact (color_flags_disjoint R m t r j hm hj).2 ⟨hf,ht⟩
    · exact hno 1 h1 (h.2 ▸ h1)

theorem color_edge_mem (k R m d t : ℕ) (b : Bool) (e : Sym2 (V k))
    (h : colorEdge k R m d t b e) :
    e∈edgeCover ({(((R+1)*d:ℕ):V k),1}:Finset (V k)) := by
  obtain ⟨r,j,_,_,h⟩ := h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact Finset.mem_biUnion.mpr ⟨_,by simp,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨_,by simp,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩

#print axioms point_inj
#print axioms place_injOn
#print axioms place_surjGood
#print axioms odd_column_mod
#print axioms point_vertical
#print axioms point_horizontal
#print axioms point_wrap
#print axioms color_flags_disjoint
#print axioms color_edge_disjoint
#print axioms color_edge_mem
end CompositeOddTwistTransport
