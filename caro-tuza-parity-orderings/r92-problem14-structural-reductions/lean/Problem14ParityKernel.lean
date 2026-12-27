/- SPDX-License-Identifier: MIT -/
import Mathlib
import MinimumDegree

namespace Problem14
open Finset
variable {V : Type} [DecidableEq V]

/-- An odd side block, encoded by actual vertices of the original list. -/
def oddSide (A : V→V→Bool) (vs : List V) (side : V→Bool) (b : Bool) : Finset V :=
  vs.toFinset.filter (fun u=> side u=b ∧ degree A vs u%2=1)

/-- Opposite-side odd vertices whose parity must be protected because
they touch an original even vertex on the deletion side. -/
def dangerous (A : V→V→Bool) (vs : List V) (side : V→Bool) (b : Bool) : Finset V :=
  vs.toFinset.filter (fun v=>side v≠b ∧ degree A vs v%2=1 ∧
    ∃ u∈vs.toFinset, side u=b ∧ degree A vs u%2=0 ∧ A u v=true)

/-- The Boolean parity signature on the dangerous vertex set. -/
def kernelSignature (A : V→V→Bool) (D U : Finset V) : Finset V :=
  D.filter (fun v=>(U.filter (fun u=>A v u=true)).card%2=1)

theorem symmDiff_even_of_card (S T : Finset V)
    (h : S.card%2=T.card%2) : (symmDiff S T).card%2=0 := by
  have h1 := card_sdiff_add_card_inter S T
  have h2 := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at h2
  have hdis : Disjoint (S\T) (T\S) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  rw [Finset.symmDiff_def,card_union_of_disjoint hdis]
  omega

theorem filter_symmDiff_eq (S T : Finset V) (p : V→Prop) [DecidablePred p] :
    (symmDiff S T).filter p = symmDiff (S.filter p) (T.filter p) := by
  ext x
  simp only [Finset.symmDiff_def,mem_filter,mem_union,mem_sdiff]
  tauto

theorem kernel_signature_xor (A : V→V→Bool) (D S T : Finset V)
    (h : kernelSignature A D S=kernelSignature A D T) :
    ∀ v∈D, ((symmDiff S T).filter (fun u=>A v u=true)).card%2=0 := by
  intro v hv
  have hmem := congrArg (fun U : Finset V => v∈U) h
  have he : (S.filter (fun u=>A v u=true)).card%2=(T.filter (fun u=>A v u=true)).card%2 := by
    simp only [kernelSignature,mem_filter,hv,true_and] at hmem
    have hh : ((S.filter (fun u=>A v u=true)).card%2=1) ↔ ((T.filter (fun u=>A v u=true)).card%2=1) := Iff.of_eq hmem
    omega
  rw [filter_symmDiff_eq]
  exact symmDiff_even_of_card _ _ he

/-- More odd vertices than dangerous constraints guarantees a nonempty
same-side parity kernel block, by a powerset pigeonhole argument. -/
theorem parity_kernel_card (A : V→V→Bool) (F D : Finset V) (hlt : D.card<F.card) :
    ∃ U : Finset V, U⊆F ∧ U.Nonempty ∧
      ∀ v∈D,(U.filter (fun u=>A v u=true)).card%2=0 := by
  classical
  have hnot : ¬Set.InjOn (kernelSignature A D) (↑F.powerset : Set (Finset V)) := by
    intro hi
    have hc : F.powerset.card≤D.powerset.card := card_le_card_of_injOn (kernelSignature A D)
      (fun U _=>by
        apply mem_powerset.mpr
        exact filter_subset _ _) hi
    rw [card_powerset,card_powerset] at hc
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) hlt)) hc
  unfold Set.InjOn at hnot
  push Not at hnot
  obtain ⟨S,hS,T,hT,he,hne⟩ := hnot
  have hs : S⊆F := mem_powerset.mp hS
  have ht : T⊆F := mem_powerset.mp hT
  refine ⟨symmDiff S T,Finset.symmDiff_subset_union.trans (union_subset hs ht),?_,kernel_signature_xor A D S T he⟩
  exact nonempty_iff_ne_empty.mpr (fun h=>hne (Finset.symmDiff_eq_empty.mp h))

theorem degree_list_eq_filtered_card (A : V→V→Bool) (vs : List V) (hn : vs.Nodup) (v : V) :
    degree A vs v=(vs.toFinset.filter (fun u=>A v u=true)).card := by
  rw [degree,List.countP_eq_length_filter,←List.toFinset_filter]
  exact (List.toFinset_card_of_nodup (hn.filter _)).symm

/-- The abstract pigeonhole witness gives an actual nonempty legal block
of the original list, whose deletion preserves the Problem 14 hypothesis. -/
theorem safe_block_of_kernel (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs : List V) (side : V→Bool) (b : Bool) (hn : vs.Nodup)
    (hb : BipartiteBy A vs side) (he : IndependentEven A vs)
    (U : Finset V) (hUF : U⊆oddSide A vs side b) (hne : U.Nonempty)
    (hker : ∀ v∈dangerous A vs side b,(U.filter (fun u=>A v u=true)).card%2=0) :
    ∃ keep removed : List V, vs.Perm (keep++removed) ∧ removed≠[] ∧
      (∀ u∈removed,side u=b ∧ degree A vs u%2=1) ∧ IndependentEven A keep := by
  classical
  let removed := vs.filter (fun u=>decide (u∈U))
  let keep := vs.filter (fun u=> !(decide (u∈U)))
  have hsub : U⊆vs.toFinset := hUF.trans (filter_subset _ _)
  have hfin : removed.toFinset=U := by
    ext x
    simp only [removed,List.toFinset_filter,mem_filter,decide_eq_true_eq]
    exact ⟨fun h=>h.2,fun h=>⟨hsub h,h⟩⟩
  have hperm : vs.Perm (keep++removed) := by
    have hp := (List.filter_append_perm (fun u=>decide (u∈U)) vs).symm
    exact hp.trans (List.perm_append_comm)
  have hnrem : removed≠[] := by
    intro hz
    rw [hz] at hfin
    exact hne.ne_empty hfin.symm
  have hr : ∀ u∈removed,side u=b ∧ degree A vs u%2=1 := by
    intro u hu
    have huU : u∈U := by simpa only [←hfin,List.mem_toFinset] using hu
    exact (mem_filter.mp (hUF huU)).2
  refine ⟨keep,removed,hperm,hnrem,hr,(safe_block_iff A sym vs keep removed side b hperm hb he hr).mpr ?_⟩
  intro v hv hside hodd hex
  obtain ⟨u,hu,hus,hue,hadj⟩ := hex
  have hvD : v∈dangerous A vs side b := by
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr hv, hside,hodd,?_⟩
    exact ⟨u,List.mem_toFinset.mpr hu,hus,hue,hadj⟩
  have hk := hker v hvD
  have hn' : removed.Nodup := hn.filter _
  rwa [degree_list_eq_filtered_card A removed hn' v,hfin]

theorem safe_block_of_card_lt (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs : List V) (side : V→Bool) (b : Bool) (hn : vs.Nodup)
    (hb : BipartiteBy A vs side) (he : IndependentEven A vs)
    (hlt : (dangerous A vs side b).card<(oddSide A vs side b).card) :
    ∃ keep removed : List V, vs.Perm (keep++removed) ∧ removed≠[] ∧
      (∀ u∈removed,side u=b ∧ degree A vs u%2=1) ∧ IndependentEven A keep := by
  obtain ⟨U,hUF,hne,hker⟩ := parity_kernel_card A (oddSide A vs side b) (dangerous A vs side b) hlt
  exact safe_block_of_kernel A sym vs side b hn hb he U hUF hne hker

/-- Local minimality suffices: every strictly smaller induced survivor
with independent even vertices admits a Type-A order. -/
def LocallyMinimal (A : V→V→Bool) (vs : List V) : Prop :=
  ∀ keep : List V, keep.Nodup → keep⊆vs → keep.length<vs.length → IndependentEven A keep → TypeA A keep

theorem minimal_kernel_injective (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs : List V) (side : V→Bool) (b : Bool) (hn : vs.Nodup)
    (hb : BipartiteBy A vs side) (he : IndependentEven A vs)
    (hmin : LocallyMinimal A vs) (hnot : ¬TypeA A vs) :
    Set.InjOn (kernelSignature A (dangerous A vs side b)) (↑(oddSide A vs side b).powerset : Set (Finset V)) := by
  classical
  intro S hS T hT heq
  by_contra hne
  have hs : S⊆oddSide A vs side b := mem_powerset.mp hS
  have ht : T⊆oddSide A vs side b := mem_powerset.mp hT
  have hU : symmDiff S T⊆oddSide A vs side b := Finset.symmDiff_subset_union.trans (union_subset hs ht)
  have hN : (symmDiff S T).Nonempty := nonempty_iff_ne_empty.mpr (fun h=>hne (Finset.symmDiff_eq_empty.mp h))
  obtain ⟨keep,removed,hperm,hrem,hodd,hsafe⟩ := safe_block_of_kernel A sym vs side b hn hb he _ hU hN
    (kernel_signature_xor A _ S T heq)
  have hsub : keep⊆vs := fun _ hu=>hperm.mem_iff.mpr (List.mem_append_left _ hu)
  have hlt : keep.length<vs.length := by
    have he := hperm.length_eq
    rw [List.length_append] at he
    cases removed <;> simp_all
  exact hnot (odd_block_lift A vs keep removed side b hb hperm hodd (hmin keep (List.nodup_append.mp (hperm.nodup hn)).1 hsub hlt hsafe))

theorem minimal_no_card_gap (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs : List V) (side : V→Bool) (b : Bool) (hn : vs.Nodup)
    (hb : BipartiteBy A vs side) (he : IndependentEven A vs)
    (hmin : LocallyMinimal A vs) (hnot : ¬TypeA A vs) :
    (oddSide A vs side b).card≤(dangerous A vs side b).card := by
  have hi := minimal_kernel_injective A sym vs side b hn hb he hmin hnot
  have hc : (oddSide A vs side b).powerset.card≤(dangerous A vs side b).powerset.card :=
    card_le_card_of_injOn (kernelSignature A (dangerous A vs side b))
      (fun U _=>mem_powerset.mpr (filter_subset _ _)) hi
  rw [card_powerset,card_powerset] at hc
  by_contra! h
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) h)) hc

theorem dangerous_subset_opposite (A : V→V→Bool) (vs : List V) (side : V→Bool) (b : Bool) :
    dangerous A vs side b⊆oddSide A vs side (!b) := by
  intro v hv
  obtain ⟨hmem,hne,hodd,_⟩ := mem_filter.mp hv
  have hside : side v= !b := by cases b <;> cases h : side v <;> simp_all
  exact mem_filter.mpr ⟨hmem,hside,hodd⟩

/-- Every locally minimal counterexample has equal odd class sizes,
and its parity constraints are saturated on both sides. -/
theorem minimal_equal_saturated (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs : List V) (side : V→Bool) (hn : vs.Nodup)
    (hb : BipartiteBy A vs side) (he : IndependentEven A vs)
    (hmin : LocallyMinimal A vs) (hnot : ¬TypeA A vs) :
    (oddSide A vs side false).card=(oddSide A vs side true).card ∧
    ∀ b, dangerous A vs side b=oddSide A vs side (!b) := by
  have h0 := minimal_no_card_gap A sym vs side false hn hb he hmin hnot
  have h1 := minimal_no_card_gap A sym vs side true hn hb he hmin hnot
  have h2 := card_le_card (dangerous_subset_opposite A vs side false)
  have h3 := card_le_card (dangerous_subset_opposite A vs side true)
  change (dangerous A vs side false).card≤(oddSide A vs side true).card at h2
  change (dangerous A vs side true).card≤(oddSide A vs side false).card at h3
  refine ⟨by omega,?_⟩
  intro b
  apply eq_of_subset_of_card_le (dangerous_subset_opposite A vs side b)
  cases b
  · simpa using (show (oddSide A vs side true).card≤(dangerous A vs side false).card by omega)
  · simpa using (show (oddSide A vs side false).card≤(dangerous A vs side true).card by omega)

theorem minimal_odd_has_even_neighbor (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs : List V) (side : V→Bool) (hn : vs.Nodup)
    (hb : BipartiteBy A vs side) (he : IndependentEven A vs)
    (hmin : LocallyMinimal A vs) (hnot : ¬TypeA A vs)
    (v : V) (hv : v∈vs) (hodd : degree A vs v%2=1) :
    ∃ u∈vs, side u≠side v ∧ degree A vs u%2=0 ∧ A u v=true := by
  have hs := (minimal_equal_saturated A sym vs side hn hb he hmin hnot).2 (!side v)
  have hvO : v∈oddSide A vs side (!(!side v)) := by
    apply mem_filter.mpr
    exact ⟨List.mem_toFinset.mpr hv, by simp, hodd⟩
  have hvD : v∈dangerous A vs side (!side v) := hs ▸ hvO
  obtain ⟨_,_,_,u,hu,hus,hue,hadj⟩ := mem_filter.mp hvD
  refine ⟨u,List.mem_toFinset.mp hu,?_,hue,hadj⟩
  intro heq
  rw [heq] at hus
  cases h : side v <;> rw [h] at hus <;> contradiction

/-- Combining saturation with the leaf reduction rules out all degrees
below two in an actual minimum-order counterexample. -/
theorem minimalBad_degree_two (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (side : V→Bool) (vs : List V) (h : MinimalBad A side vs) :
    ∀ v∈vs, 2≤degree A vs v := by
  have hh := h
  obtain ⟨hn,hb,he,hnot,hmin⟩ := hh
  have hlocal : LocallyMinimal A vs := by
    intro keep hn' hsub hlt hEven
    exact hmin keep hn' hsub hlt (fun u hu v hv heq=>hb u (hsub hu) v (hsub hv) heq) hEven
  apply minimal_degree_two_of_saturated A sym side vs h
  intro v hv hvodd
  obtain ⟨u,hu,_,hue,hAdj⟩ := minimal_odd_has_even_neighbor A sym vs side hn hb he hlocal hnot v hv hvodd
  exact ⟨u,hu,hue,(sym v u).trans hAdj⟩

#print axioms minimalBad_degree_two
#print axioms safe_block_of_kernel
#print axioms minimal_kernel_injective
#print axioms minimal_no_card_gap
#print axioms dangerous_subset_opposite
#print axioms minimal_equal_saturated
#print axioms minimal_odd_has_even_neighbor
#print axioms symmDiff_even_of_card
#print axioms filter_symmDiff_eq
#print axioms kernel_signature_xor
#print axioms parity_kernel_card
#print axioms degree_list_eq_filtered_card
#print axioms safe_block_of_card_lt
end Problem14
