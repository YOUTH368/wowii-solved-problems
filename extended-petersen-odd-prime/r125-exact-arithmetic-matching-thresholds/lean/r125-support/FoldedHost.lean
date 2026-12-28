/- SPDX-License-Identifier: MIT -/
import PrimeSupportCounts
import TypeGraph
namespace FoldedHost
open Finset SimpleGraph PrimeSupportCounts BlowupComponents BlowupBounds
noncomputable section

def vertices (P : Finset ℕ) (m : ℕ) := Icc 1 (prodP P*m/2)
abbrev V (P : Finset ℕ) (m : ℕ) := ↥(vertices P m)

def typ {P : Finset ℕ} {m : ℕ} (x : V P m) := support P x.val

def nonunits (P : Finset ℕ) (m : ℕ) : Set (V P m) := {x | (typ x).Nonempty}

def graph (P : Finset ℕ) (m : ℕ) : SimpleGraph (V P m) where
  Adj x y := x≠y ∧ Disjoint (typ x) (typ y)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem adj_actual {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p, p∈P ↔ p.Prime ∧ p ∣ prodP P*m) (x y : V P m) :
    (graph P m).Adj x y ↔ x≠y ∧ (prodP P*m).gcd (x.val.gcd y.val)=1 := by
  change x≠y ∧ Disjoint (support P x.val) (support P y.val) ↔ _
  rw [CompositeSupportBridge.gcd_eq_one_iff_disjoint P hP]
  rfl

theorem unit_universal {P : Finset ℕ} {m : ℕ} {x : V P m} (hx : x∉nonunits P m) :
    (graph P m).IsUniversal x := by
  intro y hy
  have hh : typ x=∅ := not_nonempty_iff_eq_empty.mp hx
  exact ⟨hy,by simp [hh]⟩

theorem typ_subset {P : Finset ℕ} {m : ℕ} (x : V P m) : typ x⊆P :=
  filter_subset _ _

theorem isolated_full {P : Finset ℕ} {m : ℕ} {x : V P m} (hx : typ x=P) :
    ∀ y∈nonunits P m, ¬(graph P m).Adj x y := by
  intro y hy h
  obtain ⟨p,hp⟩ := hy
  exact disjoint_left.mp h.2 (by rw [hx]; exact typ_subset y hp) hp

def fiber {P : Finset ℕ} {m : ℕ} (A : Finset ℕ) : Set (V P m) :=
  {x | typ x=A}

theorem fiber_count {P A : Finset ℕ} {m : ℕ}
    (hp : ∀ p∈P,p.Prime) (hA : A⊆P) (ho : Odd (prodP P*m)) :
    2*(fiber (m:=m) A : Set (V P m)).ncard =
      m*weight P A - (if A=P then 1 else 0) := by
  have he : Subtype.val '' (fiber (m:=m) A : Set (V P m)) =
      ↑((vertices P m).filter (fun x => support P x=A)) := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact mem_filter.mpr ⟨a.prop,ha⟩
    · intro hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact ⟨⟨x,hx⟩,hx',rfl⟩
  have hc := Set.ncard_image_of_injective (fiber (m:=m) A : Set (V P m)) Subtype.val_injective
  rw [he,Set.ncard_coe_finset] at hc
  rw [← hc]
  exact exact_support_count hp hA ho

theorem fiber_nonempty {P A : Finset ℕ} {m : ℕ}
    (hp : ∀ p∈P,p.Prime) (hA : A⊆P) (ho : Odd (prodP P*m)) (hm : 3 ≤ m) :
    (fiber A : Set (V P m)).Nonempty := by
  have h := fiber_count hp hA ho
  have hw : 0<weight P A := by
    apply Finset.prod_pos
    intro p h
    have := (hp p (mem_sdiff.mp h).1).two_le
    omega
  have hh : m ≤ m*weight P A := by
    simpa using Nat.mul_le_mul_left m (show 1≤weight P A by omega)
  apply (Set.ncard_pos).mp
  split at h <;> omega

def active {P : Finset ℕ} {m : ℕ} (W : Set (V P m)) : Finset (Finset ℕ) :=
  (Set.toFinite W).toFinset.image typ

theorem active_mem {P : Finset ℕ} {m : ℕ} {W : Set (V P m)} {A : Finset ℕ} :
    A∈active W ↔ ∃ x∈W,typ x=A := by simp [active]

theorem active_nonempty {P : Finset ℕ} {m : ℕ} {W : Set (V P m)}
    (hW : W⊆nonunits P m) : ∀ A∈active W,A.Nonempty := by
  intro A ha
  obtain ⟨x,hx,rfl⟩ := active_mem.mp ha
  exact hW hx

def activeMap {P : Finset ℕ} {m : ℕ} (W : Set (V P m)) : W → active W :=
  fun x => ⟨typ x.val,active_mem.mpr ⟨x.val,x.prop,rfl⟩⟩

theorem active_surj {P : Finset ℕ} {m : ℕ} (W : Set (V P m)) :
    Function.Surjective (activeMap W) := by
  intro A
  obtain ⟨x,hx,he⟩ := active_mem.mp A.prop
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem active_comap {P : Finset ℕ} {m : ℕ} (W : Set (V P m))
    (hW : W⊆nonunits P m) :
    (graph P m).induce W = (TypeGraph.graph (active W) (active_nonempty hW)).comap (activeMap W) := by
  ext x y
  change (x.val≠y.val ∧ Disjoint (typ x.val) (typ y.val)) ↔ Disjoint (typ x.val) (typ y.val)
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro he
  exact (hW x.prop).ne_empty (disjoint_self.mp (he ▸ h))

#print axioms adj_actual
#print axioms unit_universal
#print axioms isolated_full
#print axioms fiber_count
#print axioms fiber_nonempty
#print axioms active_mem
#print axioms active_surj
#print axioms active_comap
end
end FoldedHost
