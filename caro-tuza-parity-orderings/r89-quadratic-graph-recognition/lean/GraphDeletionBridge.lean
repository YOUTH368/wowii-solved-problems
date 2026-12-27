/- SPDX-License-Identifier: MIT -/
import CertifiedDeletionSearch
import ConnectedPaths
import LinearTwinAnchors

namespace GraphDeletionBridge
open CertifiedDeletion NeighborhoodObstruction LinearTwinAnchors
variable {V : Type}

def Component (A : V→V→Bool) (vs C : List V) (r : V) : Prop :=
  r∈C ∧ C⊆vs ∧ ∀ v∈vs, v∈C ↔ ∃ xs,VPath A vs r v xs

theorem component_exists (A : V→V→Bool) (vs : List V) (r : V) (hr : r∈vs) :
    ∃ C,Component A vs C r := by
  classical
  let C := vs.filter (fun v=>decide (∃ xs,VPath A vs r v xs))
  refine ⟨C,?_,?_,?_⟩
  · exact List.mem_filter.mpr ⟨hr,decide_eq_true ⟨[],VPath.nil r hr⟩⟩
  · intro v hv; exact (List.mem_filter.mp hv).1
  · intro v hv
    simp [C,hv]

theorem component_connected (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs C : List V) (r : V) (hc : Component A vs C r) :
    Connected A C := by
  apply connected_from_root A C r sym
  intro v hv
  obtain ⟨xs,hp⟩ := (hc.2.2 v (hc.2.1 hv)).mp hv
  refine ⟨xs,hp.restrict ?_⟩
  intro w hw
  obtain ⟨pre,_,_,hpre,_⟩ := hp.split_member hw
  exact (hc.2.2 w hpre.target_mem).mpr ⟨pre,hpre⟩

theorem connected_subset_component (A : V→V→Bool) (vs W C : List V) (r : V)
    (hc : Component A vs C r) (hw : W⊆vs) (hconn : Connected A W) (hr : r∈W) :
    W⊆C := by
  intro v hv
  obtain ⟨xs,hp⟩ := hconn r hr v hv
  exact (hc.2.2 v (hw hv)).mpr ⟨xs,hp.mono (fun _ h=>hw h)⟩

/-- A component has more than t twin types iff it has t+1 distinct
pairwise non-twin representatives. The current bad witness may be
a smaller connected induced subgraph, not necessarily a whole component. -/
def BadConnected (A : V→V→Bool) (t : Nat) (vs W : List V) : Prop :=
  W⊆vs ∧ Connected A W ∧
  ∃ reps : List V,reps.Nodup ∧ reps⊆W ∧ Separated A W reps ∧ t<reps.length

def Good (A : V→V→Bool) (t : Nat) (vs : List V) : Prop :=
  ¬ ∃ W,BadConnected A t vs W

def GoodComponents (A : V→V→Bool) (t : Nat) (vs : List V) : Prop :=
  ∀ C r, Component A vs C r →
  ∀ reps : List V, reps.Nodup → reps⊆C → Separated A C reps → reps.length≤t

theorem good_iff_components (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t : Nat) (vs : List V) : Good A t vs ↔ GoodComponents A t vs := by
  constructor
  · intro hg C r hc reps hn hsub hs
    by_cases he : reps.length≤t
    · exact he
    · exact False.elim (hg ⟨C,hc.2.1,component_connected A sym vs C r hc,
        reps,hn,hsub,hs,by omega⟩)
  · rintro hgood ⟨W,hW,hconn,reps,hn,hsub,hs,hlen⟩
    cases reps with
    | nil => simp at hlen
    | cons r rest =>
      have hr : r∈W := hsub List.mem_cons_self
      obtain ⟨C,hC⟩ := component_exists A vs r (hW hr)
      have hWC := connected_subset_component A vs W C r hC hW hconn hr
      have h := hgood C r hC (r::rest) hn (fun _ hm=>hWC (hsub hm))
        (separated_mono A hWC hs)
      omega

theorem bad_connected_mono (A : V→V→Bool) (t : Nat) (vs vs' W : List V)
    (h : BadConnected A t vs W) (hs : W⊆vs') : BadConnected A t vs' W :=
  ⟨hs,h.2⟩

/-- The exact graph-specific obstruction hit property: if all witness
vertices survive, the induced adjacency and connectivity are unchanged. -/
theorem bad_connected_hit [BEq V] [LawfulBEq V]
    (A : V→V→Bool) (t : Nat) (vs W ds : List V)
    (hbad : BadConnected A t vs W) (hg : Good A t (survivors vs ds)) :
    ∃ x∈W,x∈ds := by
  classical
  by_cases he : ∃ x∈W,x∈ds
  · exact he
  · exfalso
    apply hg
    refine ⟨W,bad_connected_mono A t vs _ W hbad ?_⟩
    intro x hx
    exact (survivor_mem vs ds x).mpr ⟨hbad.1 hx,fun hd=>he ⟨x,hx,hd⟩⟩

/-- Specialize generic certified search to actual graph deletion. Oracle
may be implemented by bounded connected witness discovery; the exact
success/failure guarantee requires both directions of its specification. -/
theorem graph_oracle_valid [BEq V] [LawfulBEq V]
    (A : V→V→Bool) (t : Nat) (oracle : List V→Option (List V))
    (hn : ∀ vs, oracle vs=none ↔ Good A t vs)
    (hs : ∀ vs W,oracle vs=some W→BadConnected A t vs W) :
    OracleValid (Good A t) oracle := by
  refine ⟨hn,?_⟩
  intro vs W h
  exact ⟨(hs vs W h).1, fun ds _ _ hg=>bad_connected_hit A t vs W ds (hs vs W h) hg⟩

theorem graph_search_failure_iff [BEq V] [LawfulBEq V]
    (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t k : Nat) (vs : List V) (oracle : List V→Option (List V))
    (hn : ∀ vs, oracle vs=none ↔ Good A t vs)
    (hs : ∀ vs W,oracle vs=some W→BadConnected A t vs W) :
    search oracle k vs=none ↔
      ¬ ∃ ds : List V,ds.Nodup ∧ ds⊆vs ∧ ds.length≤k ∧
        GoodComponents A t (survivors vs ds) := by
  rw [search_failure_iff (Good A t) oracle (graph_oracle_valid A t oracle hn hs)]
  simp only [validDeletion, good_iff_components A sym]

#print axioms component_exists
#print axioms component_connected
#print axioms connected_subset_component
#print axioms good_iff_components
#print axioms bad_connected_hit
#print axioms graph_oracle_valid
#print axioms graph_search_failure_iff
end GraphDeletionBridge
