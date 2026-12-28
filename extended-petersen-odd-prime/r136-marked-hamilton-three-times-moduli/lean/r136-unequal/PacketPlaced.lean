/- SPDX-License-Identifier: MIT -/
import PacketCuts
namespace PacketPlaced
open Finset PacketPath PacketCuts

def shift (b:ℕ) := 3*b-1
def finish (b c:ℕ) := shift b+3*c-1
def moved (t:ℕ) (S:Finset ℕ) := S.image (fun x=>t+x)
def path2 (b c i:ℕ) : ℕ :=
  if i ≤ shift b then path b i
  else if i ≤ finish b c then shift b+path c (i-shift b)
  else i

theorem shift_pos (b:ℕ) (hb:3 ≤ b) : 0 < shift b :=by unfold shift;omega

theorem path_pos (d i:ℕ) (hd:3 ≤ d) (ho:d%2=1) (hi:0 < i) (hii:i < 3*d) :
    0 < path d i := by
  by_contra h
  have he:path d i=path d 0:=by rw [path_start];omega
  have :=path_inj d i 0 hd ho hii (by omega) he
  omega

theorem path2_left (b c i:ℕ) (hi:i ≤ shift b) : path2 b c i=path b i:=if_pos hi
theorem path2_right (b c i:ℕ) (hb:3 ≤ b) (hi:shift b ≤ i) (hif:i ≤ finish b c) :
    path2 b c i=shift b+path c (i-shift b) := by
  by_cases hh:i ≤ shift b
  · have he:i=shift b:=by omega
    rw [he,path2_left b c _ (le_refl _),Nat.sub_self,path_start,Nat.add_zero,shift,path_end b hb]
  · simp only [path2,if_neg hh,if_pos hif]

theorem path2_end (b c:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) :
    path2 b c (finish b c)=finish b c := by
  rw [path2_right b c _ hb (by unfold finish;omega) (le_refl _)]
  unfold finish
  rw [show shift b+3*c-1-shift b=3*c-1 by omega,path_end c hc]
  omega

theorem path2_bounds (b c n i:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) (hbo:b%2=1) (hco:c%2=1)
    (hfin:finish b c < n) (hi:i < n) : path2 b c i < n := by
  unfold path2
  by_cases h:i ≤ shift b
  · rw [if_pos h]
    have h1:=path_bounds b i hb hbo (by unfold shift at h;omega)
    unfold finish shift at hfin
    omega
  · rw [if_neg h]
    split
    · have h1:=path_bounds c (i-shift b) hc hco (by unfold finish at *;omega)
      unfold finish at hfin
      omega
    · exact hi

theorem segment_class (b c i:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) (hbo:b%2=1) (hco:c%2=1) :
    (path2 b c i ≤ shift b ↔ i ≤ shift b) ∧
    (path2 b c i ≤ finish b c ↔ i ≤ finish b c) := by
  unfold path2
  by_cases h:i ≤ shift b
  · rw [if_pos h]
    have h1:=path_bounds b i hb hbo (by unfold shift at h;omega)
    unfold finish shift at *
    omega
  · rw [if_neg h]
    by_cases hh:i ≤ finish b c
    · rw [if_pos hh]
      have h1:=path_bounds c (i-shift b) hc hco (by unfold finish at hh;omega)
      have h2:=path_pos c (i-shift b) hc hco (by omega) (by unfold finish at hh;omega)
      unfold finish at *
      omega
    · rw [if_neg hh]
      tauto

theorem path2_inj (b c i j:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) (hbo:b%2=1) (hco:c%2=1)
    (he:path2 b c i=path2 b c j) : i=j := by
  have hi:=segment_class b c i hb hc hbo hco
  have hj:=segment_class b c j hb hc hbo hco
  by_cases hil:i ≤ shift b
  · have hjl:j ≤ shift b:=hj.1.mp (he ▸ hi.1.mpr hil)
    rw [path2_left _ _ _ hil,path2_left _ _ _ hjl] at he
    exact path_inj b i j hb hbo (by unfold shift at hil;omega) (by unfold shift at hjl;omega) he
  · have hjl:¬j ≤ shift b:=fun h=>hil (hi.1.mp (he.symm ▸ hj.1.mpr h))
    by_cases hif:i ≤ finish b c
    · have hjf:j ≤ finish b c:=hj.2.mp (he ▸ hi.2.mpr hif)
      rw [path2_right _ _ _ hb (by omega) hif,path2_right _ _ _ hb (by omega) hjf] at he
      have h:=path_inj c (i-shift b) (j-shift b) hc hco
        (by unfold finish at hif;omega) (by unfold finish at hjf;omega) (by omega)
      omega
    · have hjf:¬j ≤ finish b c:=fun h=>hif (hi.2.mp (he.symm ▸ hj.2.mpr h))
      simpa only [path2,if_neg hil,if_neg hjl,if_neg hif,if_neg hjf] using he

def leftUnit (b:ℕ) := unitStarts b
def rightUnit (b c:ℕ) := moved (shift b) (unitStarts c)
def leftVert (b:ℕ) := vertStarts b
def rightVert (b c:ℕ) := moved (shift b) (vertStarts c)

theorem moved_mem {t x:ℕ} {S:Finset ℕ} : x∈moved t S ↔ t ≤ x ∧ x-t∈S := by
  simp only [moved,mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨by omega,by simpa using ha⟩
  · rintro ⟨hx,ha⟩
    exact ⟨x-t,ha,by omega⟩

theorem unit_disjoint (b c:ℕ) (hb:3 ≤ b) : Disjoint (leftUnit b) (rightUnit b c) := by
  apply disjoint_left.mpr
  intro x hx hy
  have h1:=unit_bound b x hb hx
  have h2:shift b ≤ x :=(moved_mem.mp hy).1
  unfold shift at h2
  omega

def Good2 (b c x y:ℕ) : Prop :=
  (y=x+1 ∧ x∉leftUnit b ∧ x∉rightUnit b c) ∨
  (x=y+1 ∧ y∉leftUnit b ∧ y∉rightUnit b c) ∨
  (y=x+b ∧ x∈leftVert b) ∨ (x=y+b ∧ y∈leftVert b) ∨
  (y=x+c ∧ x∈rightVert b c) ∨ (x=y+c ∧ y∈rightVert b c)

theorem good2_left (b c i:ℕ) (hb:3 ≤ b) (hbo:b%2=1) (hi:i+1 ≤ shift b) :
    Good2 b c (path2 b c i) (path2 b c (i+1)) := by
  rw [path2_left _ _ _ (by omega),path2_left _ _ _ hi]
  have hg:=path_edge b i hb hbo (by unfold shift at hi;omega)
  have hx:=path_bounds b i hb hbo (by unfold shift at hi;omega)
  have hy:=path_bounds b (i+1) hb hbo (by unfold shift at hi;omega)
  rcases hg with h|h|h|h
  · exact Or.inl ⟨h.1,fun hh=>h.2 ((unit_mem b _ hb).mp hh),fun hh=>by
      have :=(moved_mem.mp hh).1
      unfold shift at *
      omega⟩
  · exact Or.inr (Or.inl ⟨h.1,fun hh=>h.2 ((unit_mem b _ hb).mp hh),fun hh=>by
      have :=(moved_mem.mp hh).1
      unfold shift at *
      omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,(vert_mem b _).mpr h.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,(vert_mem b _).mpr h.2⟩)))

theorem good2_right (b c i:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) (hco:c%2=1)
    (hi:shift b ≤ i) (hif:i+1 ≤ finish b c) :
    Good2 b c (path2 b c i) (path2 b c (i+1)) := by
  rw [path2_right _ _ _ hb hi (by omega),path2_right _ _ _ hb (by omega) hif,
    show i+1-shift b=i-shift b+1 by omega]
  have hg:=path_edge c (i-shift b) hc hco (by unfold finish at hif;omega)
  rcases hg with h|h|h|h
  · refine Or.inl ⟨by omega,?_,?_⟩
    · intro hh
      have :=unit_bound b _ hb hh
      unfold shift at *
      omega
    · intro hh
      have hh':path c (i-shift b)∈unitStarts c:=by
        simpa only [Nat.add_sub_cancel_left] using (moved_mem.mp hh).2
      exact h.2 ((unit_mem c _ hc).mp hh')
  · refine Or.inr (Or.inl ⟨by omega,?_,?_⟩)
    · intro hh
      have :=unit_bound b _ hb hh
      unfold shift at *
      omega
    · intro hh
      have hh':path c (i-shift b+1)∈unitStarts c:=by
        simpa only [Nat.add_sub_cancel_left] using (moved_mem.mp hh).2
      exact h.2 ((unit_mem c _ hc).mp hh')
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,moved_mem.mpr
      ⟨by omega,by rw [Nat.add_sub_cancel_left];exact (vert_mem c _).mpr h.2⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,moved_mem.mpr
      ⟨by omega,by rw [Nat.add_sub_cancel_left];exact (vert_mem c _).mpr h.2⟩⟩))))

theorem good2_edge (b c i:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) (hbo:b%2=1) (hco:c%2=1) :
    Good2 b c (path2 b c i) (path2 b c (i+1)) := by
  by_cases hl:i+1 ≤ shift b
  · exact good2_left b c i hb hbo hl
  by_cases hr:i+1 ≤ finish b c
  · exact good2_right b c i hb hc hco (by omega) hr
  have hi:path2 b c i=i:=by
    by_cases hif:i ≤ finish b c
    · rw [show i=finish b c by omega,path2_end b c hb hc]
    · unfold path2
      rw [if_neg (by unfold finish at hif;omega),if_neg hif]
  have hj:path2 b c (i+1)=i+1:=by
    unfold path2
    rw [if_neg hl,if_neg hr]
  rw [hi,hj]
  refine Or.inl ⟨rfl,?_,?_⟩
  · intro h
    have hh:=unit_bound b _ hb h
    unfold shift finish at *
    omega
  · intro h
    have h2:=unit_bound c (i-shift b) hc (moved_mem.mp h).2
    unfold finish at hr
    omega

#print axioms path2_bounds
#print axioms path2_inj
#print axioms unit_disjoint
#print axioms good2_edge
end PacketPlaced
