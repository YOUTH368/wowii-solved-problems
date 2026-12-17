import Max35Slots

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : Max35Profile G} {a b : Fin 8}
variable {u : Max35Cone G d a} {v : Max35Cone G d b}
namespace Max35Frame

theorem low_neighbor_rank (_F : Max35Frame u v) (i : Fin 33) (l : V) (b : Bool)
    (hL : (cutNbrs G l).card = if b then 2 else 1)
    (hN : (d.e i).val∈cutNbrs G l) (hV : Fintype.card V=35) :
    lowRankDegree (i.val+2) (if b then 1 else 0)≤(cutNbrs G (d.e i).val).card := by
  let w := (d.e i).val
  have hc : (cutNbrs G w).card<36 := by
    have h := (card_le_univ (cutNbrs G w)).trans_eq hV
    omega
  have h := triangle_count_le_of_low_neighbor G w l (mem_cutNbrs.mp hN).symm
  rw [hL] at h
  have hr := (d.lower i).trans h
  have h3 := mem_highVertices.mp (d.e i).prop
  refine lowRankDegree_le_fin i ⟨(cutNbrs G w).card,hc⟩ b h3 ?_
  cases b <;> exact hr

theorem D_card (F : Max35Frame u v) (w : V) :
    (F.D w).card=(cutNbrs G w).card-(F.B w).card :=
  card_sdiff_of_subset (F.B_sub w).2

theorem bad_single (F : Max35Frame u v) (w : V) (h : u.status w=2 ∨ v.status w=2) :
    ∃ c f : V, F.B w={c} ∧ c∈F.C ∧ c∈cutNbrs G w ∧
      cutNbrs G c⊆insert w ({f}∪cutNbrs G w) ∧ f∈F.P ∧ f≠w ∧ f∉cutNbrs G w := by
  have hExc := u.bad_exclusive v F.compat w
  have hCard : (F.B w).card=1 := by
    rw [F.B_card w]
    rcases h with h | h
    · simp [h,show v.status w≠2 from fun hv=>hExc ⟨h,hv⟩]
    · simp [h,show u.status w≠2 from fun hu=>hExc ⟨hu,h⟩]
  have hQ : ∀ a : Fin 8, max35Defect a≤1 := by decide +kernel
  rcases h with h | h
  · have hw := (u.bad_iff _).mp h
    obtain ⟨ha,_,hB⟩ := u.bad_neighbor hw
    have hcB : u.c∈F.B w := F.B_mem.mpr (Or.inl ⟨u.present ha,hw⟩)
    have hEq : F.B w={u.c} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcB) (by simp [hCard])).symm
    have hc := (F.B_sub w).1 hcB
    obtain ⟨f,hf,hfw,hfn,hF⟩ := oneDefect_bad_partner G u.c w ((u.defect ha).trans (hQ a)) hB
    exact ⟨u.c,f,hEq,hc,(F.B_sub w).2 hcB,hF,F.center_neighbors hc hf,hfw,hfn⟩
  · have hw := (v.bad_iff _).mp h
    obtain ⟨hb,_,hB⟩ := v.bad_neighbor hw
    have hcB : v.c∈F.B w := F.B_mem.mpr (Or.inr ⟨v.present hb,hw⟩)
    have hEq : F.B w={v.c} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcB) (by simp [hCard])).symm
    have hc := (F.B_sub w).1 hcB
    obtain ⟨f,hf,hfw,hfn,hF⟩ := oneDefect_bad_partner G v.c w ((v.defect hb).trans (hQ b)) hB
    exact ⟨v.c,f,hEq,hc,(F.B_sub w).2 hcB,hF,F.center_neighbors hc hf,hfw,hfn⟩

theorem exact_rank_score (F : Max35Frame u v) (r : Max35Case)
    (ha : a=r.a) (hb : b=r.b) (hV : Fintype.card V=35)
    (hInj : Function.Injective (triangleCount G)) (hk : 19≤r.k ∧ r.k≤21)
    (i : Fin 33) (hw : (d.e i).val∈F.P) :
    let w := (d.e i).val
    let X := decide (w∈cutNbrs G F.x)
    let Z := decide (w∈cutNbrs G F.z)
    max35Floor r (max35Mask d.m) d.near i.val + max35Price r (u.status w) (v.status w) X Z ≤
      (((F.P.powersetCard r.k).filter (fun K => w∈alwaysOmit (cutNbrs G) F.L F.C K)).card : ℤ) := by
  classical
  subst a
  subst b
  dsimp only
  let w := (d.e i).val
  let X := decide (w∈cutNbrs G F.x)
  let Z := decide (w∈cutNbrs G F.z)
  let E := max35Eff r i.val (max35Nom (max35Mask d.m) d.near i.val) (u.status w) (v.status w) X Z
  let B := decide (u.status w=2 ∨ v.status w=2)
  have hP := F.Pcard r rfl rfl
  have hp : 31≤F.P.card ∧ F.P.card≤33 := by
    rw [hP]; unfold max35P
    split <;> split <;> omega
  have hNomBase : ∀ (m : Fin 4) (i : Fin 33), 3≤caps39Degree (max35Mask m) i.val ∧
      caps39Degree (max35Mask m) i.val≤10 := by decide +kernel
  have hNom : 3≤max35Nom (max35Mask d.m) d.near i.val ∧
      max35Nom (max35Mask d.m) d.near i.val≤11 := by
    have hh := hNomBase d.m i
    unfold max35Nom
    split <;> omega
  have hRole : ∀ (a : Fin 8) (s : Fin 3), max35RoleDeg a s≤11 := by decide +kernel
  have hLow : ∀ (i : Fin 33) (g : Fin 2), lowRankDegree (i.val+2) g.val≤11 := by decide +kernel
  have hX : (if X then lowRankDegree (i.val+2) 1 else 0)≤(cutNbrs G w).card := by
    by_cases h : w∈cutNbrs G F.x
    · simpa [X,h] using F.low_neighbor_rank i F.x true (by simpa using F.xdeg) h hV
    · simp [X,h]
  have hZ : (if Z then lowRankDegree (i.val+2) 0 else 0)≤(cutNbrs G w).card := by
    by_cases h : w∈cutNbrs G F.z
    · simpa [Z,h] using F.low_neighbor_rank i F.z false (by simpa using F.zdeg) h hV
    · simp [Z,h]
  have hXU : (if X then lowRankDegree (i.val+2) 1 else 0)≤11 := by
    split
    · exact hLow i 1
    · decide
  have hZU : (if Z then lowRankDegree (i.val+2) 0 else 0)≤11 := by
    split
    · exact hLow i 0
    · decide
  have hA := u.role_degree hInj w
  have hB' := v.role_degree hInj w
  have hTop : max (max (max35Nom (max35Mask d.m) d.near i.val)
      (max (max35RoleDeg r.a (u.status w)) (max35RoleDeg r.b (v.status w))))
      (max (if X then lowRankDegree (i.val+2) 1 else 0) (if Z then lowRankDegree (i.val+2) 0 else 0))
        ≤ (cutNbrs G w).card :=
    max_le (max_le (d.degree i) (max_le hA hB')) (max_le hX hZ)
  have hTopU : max (max (max35Nom (max35Mask d.m) d.near i.val)
      (max (max35RoleDeg r.a (u.status w)) (max35RoleDeg r.b (v.status w))))
      (max (if X then lowRankDegree (i.val+2) 1 else 0) (if Z then lowRankDegree (i.val+2) 0 else 0))
        ≤ 11 := max_le (max_le hNom.2 (max_le (hRole _ _) (hRole _ _))) (max_le hXU hZU)
  have hE : 1≤E ∧ E≤11 ∧ E≤(F.D w).card := by
    rw [D_card,F.B_card]
    dsimp only [E,max35Eff]
    refine ⟨?_,(Nat.sub_le _ _).trans hTopU,Nat.sub_le_sub_right hTop _⟩
    have hh : 3≤max (max (max35Nom (max35Mask d.m) d.near i.val)
        (max (max35RoleDeg r.a (u.status w)) (max35RoleDeg r.b (v.status w))))
        (max (if X then lowRankDegree (i.val+2) 1 else 0) (if Z then lowRankDegree (i.val+2) 0 else 0)) :=
      hNom.1.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hc1 : (if u.status w=2 then 1 else 0 : ℕ)≤1 := by split <;> decide
    have hc2 : (if v.status w=2 then 1 else 0 : ℕ)≤1 := by split <;> decide
    omega
  have hRes : B=true → 2>(F.U w).card →
      ∃ c f : V, c∈F.C ∧ c∈cutNbrs G w ∧ cutNbrs G c⊆insert w ({f}∪cutNbrs G w) ∧
      f∈F.P ∧ f≠w ∧ f∉cutNbrs G w ∧ w∉cutNbrs G w ∧
      cutNbrs G w⊆F.P∪insert c (F.U w) ∧ c∉F.U w ∧ E≤((cutNbrs G w).erase c).card := by
    intro h _
    obtain ⟨c,f,hEq,hC,hN,hF,hfP,hfw,hfN⟩ := F.bad_single w (of_decide_eq_true h)
    refine ⟨c,f,hC,hN,hF,hfP,hfw,hfN,fun h => G.irrefl (mem_cutNbrs.mp h),?_,?_,?_⟩
    · simpa only [hEq,singleton_union] using F.cover w
    · intro h
      have hD := F.U_sub w h
      exact (mem_sdiff.mp hD).2 (hEq.symm ▸ mem_singleton_self _)
    · simpa only [D,hEq,sdiff_singleton_eq_erase] using hE.2.2
  have hS := max35_score_slot F.P F.C F.L (F.U w) (cutNbrs G) F.D w r.k E B hw F.PC
    (fun _ => sdiff_subset) F.link (fun h => G.irrefl (mem_cutNbrs.mp (mem_sdiff.mp h).1))
    ⟨hE.1,by omega,hE.2.2⟩ (F.U_sub w) (F.U_disjoint_P w) hp hk hE.2.1 hRes
  have hU := F.U_card w
  rw [hP,hU] at hS
  apply (max35_floor_le r (max35Mask d.m) d.near i.val (u.status w) (v.status w) X Z
    (u.status_allowed i) (v.status_allowed i)).trans
  exact_mod_cast hS

end Max35Frame
end Wowii384b.Kernel

