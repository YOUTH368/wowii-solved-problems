import CompositePairCycles
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace TwoRegularCover
open Finset EPGGeneral
abbrev V (k : ℕ) := ZMod (4*k+1)

theorem cycle_of_connected_two_regular {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (a : α)
    (hdeg : ∀ v, G.degree v = 2)
    (hconn : ∀ v w, G.Reachable v w) :
    ∃ p : G.Walk a a, p.IsHamiltonianCycle := by
  classical
  have hc : G.IsCycles := by
    intro v _
    rw [← G.coe_neighborFinset v, Set.ncard_coe_finset,
      G.card_neighborFinset_eq_degree, hdeg]
  have hn : (G.neighborSet a).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [← G.coe_neighborFinset a, Set.ncard_coe_finset,
      G.card_neighborFinset_eq_degree, hdeg]
    decide
  obtain ⟨p, hp, hs⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk a) rfl hn
  have hv : ∀ w, w ∈ p.support := by
    intro w
    rw [← p.mem_verts_toSubgraph, hs, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact hconn w a
  refine ⟨p, hp, hp.isPath_tail.isHamiltonian_of_mem ?_⟩
  intro w
  by_cases h : w = a
  · subst w
    exact p.tail.end_mem_support
  · have hm := hv w
    rw [← SimpleGraph.Walk.cons_support_tail hp.not_nil, List.mem_cons] at hm
    exact hm.resolve_left h

theorem actual_two_regular_cover (k : ℕ) (hk : 0 < k)
    (F : Finset (Sym2 (V k)))
    (hloop : ∀ v : V k, s(v,v) ∉ F)
    (hdeg : ∀ v : V k, (F.filter fun e => v ∈ e).card = 2)
    (hconn : ∀ v w : V k, Relation.EqvGen (fun x y => s(x,y) ∈ F) v w) :
    ∃ A : V k → V k, Function.Bijective A ∧ cyclicOrderCover A = F := by
  classical
  let G := SimpleGraph.fromEdgeSet (F : Set (Sym2 (V k)))
  have hadj : ∀ v w : V k, G.Adj v w ↔ s(v,w) ∈ F := by
    intro v w
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨And.left, fun h => ⟨h, fun he => hloop v (he ▸ h)⟩⟩
  have hef : G.edgeFinset = F := by
    ext e
    refine Sym2.ind ?_ e
    intro x y
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hadj]
  have hd : ∀ v, G.degree v = 2 := by
    intro v
    rw [← G.card_incidenceFinset_eq_degree v, G.incidenceFinset_eq_filter, hef]
    exact hdeg v
  have hreachable : ∀ v w, G.Reachable v w := by
    intro v w
    induction hconn v w with
    | rel x y h => exact ((hadj x y).mpr h).reachable
    | refl x => exact SimpleGraph.Reachable.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨p, hp⟩ := cycle_of_connected_two_regular G 0 hd hreachable
  have hlen : p.length = 4*k+1 := by simpa using hp.length_eq
  let A : V k → V k := fun z => p.tail.getVert z.val
  have htail : p.tail.support.length = 4*k+1 := by
    simpa using hp.isHamiltonian_tail.length_support
  let e : Fin (4*k+1) ≃ Fin p.tail.support.length :=
    Fin.castOrderIso htail.symm |>.toEquiv
  have hA : Function.Bijective A := by
    let f : V k ≃ Fin (4*k+1) := (ZMod.finEquiv (4*k+1)).symm
    have hf : ∀ z : V k, (f z).val = z.val := fun _ => rfl
    have hcomp : A = fun z => hp.isHamiltonian_tail.getVertEquiv (e (f z)) := by
      funext z
      change p.tail.getVert z.val = p.tail.getVert (f z).val
      rw [hf]
    rw [hcomp]
    exact hp.isHamiltonian_tail.getVertEquiv.bijective.comp (e.bijective.comp f.bijective)
  have hstep : ∀ z : V k, G.Adj (A z) (A (z+1)) := by
    intro z
    have hz := ZMod.val_lt z
    have h1 : (1 : V k).val = 1 := by
      exact (ZMod.val_one_eq_one_mod (4*k+1)).trans (Nat.mod_eq_of_lt (by omega))
    by_cases hlt : z.val+1 < 4*k+1
    · have hval : (z+1).val = z.val+1 := by
        rw [ZMod.val_add, h1, Nat.mod_eq_of_lt hlt]
      change G.Adj (p.tail.getVert z.val) (p.tail.getVert (z+1).val)
      rw [hval]
      apply p.tail.adj_getVert_succ
      have ht := SimpleGraph.Walk.length_tail_add_one hp.not_nil
      omega
    · have heq : z.val+1 = 4*k+1 := by omega
      have hval : (z+1).val = 0 := by rw [ZMod.val_add, h1, heq, Nat.mod_self]
      change G.Adj (p.tail.getVert z.val) (p.tail.getVert (z+1).val)
      have hzero : p.getVert (z.val+1) = 0 :=
        (congrArg p.getVert (heq.trans hlen.symm)).trans p.getVert_length
      rw [hval]
      simp only [SimpleGraph.Walk.getVert_tail]
      rw [hzero]
      simpa using p.adj_getVert_succ (i := 0) (by omega)
  have hsub : cyclicOrderCover A ⊆ F := by
    intro ed he
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp he
    exact (hadj _ _).mp (hstep z)
  have hFcard : F.card = 4*k+1 := by
    have hs := G.sum_degrees_eq_twice_card_edges
    have hsum : (∑ v : V k, G.degree v) = (4*k+1)*2 := by
      rw [Finset.sum_congr rfl (fun v _ => hd v)]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card]
      simp
    have hef' : @SimpleGraph.edgeFinset (V k) G G.fintypeEdgeSet = F :=
      (congrArg (fun I : Fintype G.edgeSet => @SimpleGraph.edgeFinset (V k) G I)
        (Subsingleton.elim G.fintypeEdgeSet (inferInstance : Fintype G.edgeSet))).trans hef
    have hcard : (4*k+1)*2 = 2*F.card :=
      hsum.symm.trans (hs.trans (congrArg (fun x : Finset (Sym2 (V k)) => 2*x.card) hef'))
    omega
  exact ⟨A, hA, Finset.eq_of_subset_of_card_le hsub
    (by rw [CompositePairCycles.cyclic_cover_card hk A hA, hFcard])⟩

#print axioms cycle_of_connected_two_regular
#print axioms actual_two_regular_cover
end TwoRegularCover
