/- SPDX-License-Identifier: MIT -/
import RawObjectiveBridge

namespace Problem14
open GraphDeletionBridge ComponentOrderCost
variable {V : Type}

def degree (A : V→V→Bool) (vs : List V) (v : V) : Nat := vs.countP (A v)

def IndependentEven (A : V→V→Bool) (vs : List V) : Prop :=
  ∀ u∈vs, ∀ v∈vs, degree A vs u%2=0 → degree A vs v%2=0 → A u v=false

def BipartiteBy (A : V→V→Bool) (vs : List V) (side : V→Bool) : Prop :=
  ∀ u∈vs, ∀ v∈vs, side u=side v → A u v=false

def TypeA (A : V→V→Bool) (vs : List V) : Prop :=
  ∃ w,vs.Perm w ∧ rawCost A false [] w=0

theorem degree_split (A : V→V→Bool) (vs keep removed : List V)
    (hp : vs.Perm (keep++removed)) (u : V) :
    degree A vs u=degree A keep u+degree A removed u := by
  rw [degree, hp.countP_eq (A u),List.countP_append]
  rfl

theorem block_count_zero (A : V→V→Bool) (vs removed : List V) (side : V→Bool) (b : Bool)
    (hb : BipartiteBy A vs side) (hs : removed⊆vs)
    (hside : ∀ u∈removed,side u=b) (u : V) (hu : u∈vs) (h : side u=b) :
    degree A removed u=0 := by
  apply List.countP_eq_zero.mpr
  intro v hv
  rw [hb u hu v (hs hv) (h.trans (hside v hv).symm)]
  decide

theorem same_side_degree (A : V→V→Bool) (vs keep removed : List V)
    (side : V→Bool) (b : Bool) (hb : BipartiteBy A vs side)
    (hp : vs.Perm (keep++removed)) (hside : ∀ u∈removed,side u=b)
    (u : V) (hu : u∈vs) (h : side u=b) :
    degree A vs u=degree A keep u := by
  rw [degree_split A vs keep removed hp u,
    block_count_zero A vs removed side b hb
      (fun _ hv=>hp.mem_iff.mpr (List.mem_append_right keep hv)) hside u hu h,Nat.add_zero]

/-- A precise test for which same-side odd blocks preserve the
hypothesis of Problem 14: every originally odd opposite-side vertex
adjacent to an even vertex on the deletion side must lose an even
number of neighbors. -/
theorem safe_block_iff (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs keep removed : List V) (side : V→Bool) (b : Bool)
    (hp : vs.Perm (keep++removed)) (hb : BipartiteBy A vs side)
    (he : IndependentEven A vs)
    (hr : ∀ u∈removed,side u=b ∧ degree A vs u%2=1) :
    IndependentEven A keep ↔
      ∀ v∈vs,side v≠b → degree A vs v%2=1 →
        (∃ u∈vs,side u=b ∧ degree A vs u%2=0 ∧ A u v=true) →
        degree A removed v%2=0 := by
  have hk : keep⊆vs := fun _ hv=>hp.mem_iff.mpr (List.mem_append_left removed hv)
  have hsame := same_side_degree A vs keep removed side b hb hp (fun u hu=>(hr u hu).1)
  constructor
  · intro h v hv hside hodd hex
    obtain ⟨u,hu,hus,hue,hAdj⟩ := hex
    have hkeepu : u∈keep := by
      rcases List.mem_append.mp (hp.mem_iff.mp hu) with hm|hm
      · exact hm
      · have h := (hr u hm).2; omega
    have hkeepv : v∈keep := by
      rcases List.mem_append.mp (hp.mem_iff.mp hv) with hm|hm
      · exact hm
      · exact False.elim (hside (hr v hm).1)
    have hue' : degree A keep u%2=0 := by rw [←hsame u hu hus]; exact hue
    have hvo : degree A keep v%2=1 := by
      by_cases hz : degree A keep v%2=0
      · have hf := h u hkeepu v hkeepv hue' hz
        rw [hAdj] at hf
        contradiction
      · omega
    have hs := degree_split A vs keep removed hp v
    omega
  · intro h u hu v hv hue hve
    by_cases hSame : side u=side v
    · exact hb u (hk hu) v (hk hv) hSame
    · by_cases hub : side u=b
      · have hvb : side v≠b := fun he=>hSame (hub.trans he.symm)
        have huo : degree A vs u%2=0 := by rw [hsame u (hk hu) hub]; exact hue
        by_cases hvO : degree A vs v%2=0
        · exact he u (hk hu) v (hk hv) huo hvO
        · cases ha : A u v with
          | false=>rfl
          | true=>
            have vo : degree A vs v%2=1 := by omega
            have hrem := h v (hk hv) hvb vo ⟨u,hk hu,hub,huo,ha⟩
            have hs := degree_split A vs keep removed hp v
            omega
      · have hvb : side v=b := by
          cases hsu : side u <;> cases hsv : side v <;> cases b <;> simp_all
        have hvo : degree A vs v%2=0 := by rw [hsame v (hk hv) hvb]; exact hve
        by_cases huO : degree A vs u%2=0
        · exact he u (hk hu) v (hk hv) huO hvo
        · cases ha : A u v with
          | false=>rfl
          | true=>
            have uo : degree A vs u%2=1 := by omega
            have hrem := h u (hk hu) hub uo ⟨v,hk hv,hvb,hvo,(sym v u).trans ha⟩
            have hs := degree_split A vs keep removed hp u
            omega

#print axioms degree_split
#print axioms block_count_zero
#print axioms same_side_degree
#print axioms safe_block_iff
end Problem14
