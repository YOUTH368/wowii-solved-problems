/- SPDX-License-Identifier: MIT -/
import Std
import LinearTwinAnchors

namespace AnchorConnectivity
open LinearTwinAnchors
variable {V : Type}

inductive Reach (A : V→V→Bool) (W : List V) (r : V) : V→Prop
  | root (hr : r∈W) : Reach A W r r
  | step {u v : V} : Reach A W r u → v∈W → A u v=true → Reach A W r v

def RootedConnected (A : V→V→Bool) (W : List V) (r : V) : Prop :=
  r∈W ∧ ∀ v∈W,Reach A W r v

inductive PathFrom (A : V→V→Bool) : V→List V→Prop
  | nil (r : V) : PathFrom A r []
  | cons (r v : V) (rest : List V) : A r v=true → PathFrom A v rest → PathFrom A r (v::rest)

theorem reach_mono (A : V→V→Bool) {W U : List V} {r v : V}
    (hs : W⊆U) (h : Reach A W r v) : Reach A U r v := by
  induction h with
  | root hr => exact .root (hs hr)
  | step _ hv he ih => exact .step ih (hs hv) he

theorem path_reach (A : V→V→Bool) (W : List V) (r s : V) (tail : List V)
    (h : PathFrom A s tail) (hr : Reach A W r s) (hw : tail⊆W) :
    ∀ v∈s::tail,Reach A W r v := by
  induction h with
  | nil s => intro v hv; simp at hv; exact hv ▸ hr
  | cons s x rest he hpath ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hr
    · have hx := Reach.step hr (hw List.mem_cons_self) he
      exact ih hx (fun _ hmem=>hw (List.mem_cons_of_mem _ hmem)) v hv

/-- Add paths without repeating the common root in each list. Their union
is connected, and duplicate vertices only increase the length bound. -/
theorem connect_anchors (A : V→V→Bool) (Vtx anchors : List V) (r : V) (d : Nat)
    (hr : r∈Vtx)
    (hp : ∀ a∈anchors,∃ tail,PathFrom A r tail ∧ tail⊆Vtx ∧
      a∈r::tail ∧ tail.length≤d) :
    ∃ W : List V, W⊆Vtx ∧ anchors⊆W ∧ RootedConnected A W r ∧ W.length≤1+anchors.length*d := by
  induction anchors with
  | nil =>
    refine ⟨[r],?_,by simp,?_,by simp⟩
    · intro v hv; simp at hv; exact hv ▸ hr
    · refine ⟨by simp,?_⟩
      intro v hv
      simp at hv
      exact hv ▸ Reach.root (by simp)
  | cons a as ih =>
    obtain ⟨W,hW,hAs,hconn,hsize⟩ := ih (fun x hx=>hp x (List.mem_cons_of_mem _ hx))
    obtain ⟨tail,hpath,hTail,ha,hlen⟩ := hp a List.mem_cons_self
    let U := W++tail
    have hWU : W⊆U := fun _ hv=>List.mem_append.mpr (Or.inl hv)
    have hTU : tail⊆U := fun _ hv=>List.mem_append.mpr (Or.inr hv)
    have hroot := hWU hconn.1
    have hreach := path_reach A U r r tail hpath (Reach.root hroot) hTU
    refine ⟨U,?_,?_,⟨hroot,?_⟩,?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · exact hW hv
      · exact hTail hv
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · rcases List.mem_cons.mp ha with rfl|ha
        · exact hroot
        · exact hTU ha
      · exact hWU (hAs hv)
    · intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · exact reach_mono A hWU (hconn.2 v hv)
      · exact hreach v (List.mem_cons_of_mem _ hv)
    · dsimp [U]
      simp only [List.length_append,Nat.add_mul,Nat.one_mul]
      omega

/-- Linear witness count plus root-sharing short paths gives the quadratic
size bound. The graph-specific short path premise is explicit. -/
theorem quadratic_connected_obstruction [DecidableEq V] [BEq V] [LawfulBEq V]
    (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (Vtx reps : List V) (t : Nat) (r : V)
    (hlen : reps.length=t+1) (hnd : reps.Nodup) (hsub : reps⊆Vtx)
    (hsep : Separated A Vtx reps) (hr : r∈reps)
    (hpaths : ∀ a∈Vtx,∃ tail,PathFrom A r tail ∧ tail⊆Vtx ∧
      a∈r::tail ∧ tail.length≤t+1) :
    ∃ W : List V, W⊆Vtx ∧ reps⊆W ∧ Separated A W reps ∧
      RootedConnected A W r ∧ W.length≤1+2*t*(t+1) := by
  obtain ⟨U,hRU,hUV,hsepU,hUlen⟩ := quadratic_obstruction_anchors A sym Vtx reps t hlen hnd hsub hsep
  have hrU := hRU hr
  obtain ⟨W,hWV,hUW,hconn,hWlen⟩ := connect_anchors A Vtx (U.erase r) r (t+1)
    (hsub hr) (fun a ha=>hpaths a (hUV (List.mem_of_mem_erase ha)))
  have hsubUW : U⊆W := by
    intro a ha
    by_cases he : a=r
    · subst a; exact hconn.1
    · exact hUW ((List.mem_erase_of_ne he).mpr ha)
  refine ⟨W,hWV,fun _ ha=>hsubUW (hRU ha),separated_mono A hsubUW hsepU,hconn,?_⟩
  rw [List.length_erase_of_mem hrU] at hWlen
  have hlen' : U.length-1≤2*t := by omega
  exact Nat.le_trans hWlen (Nat.add_le_add_left (Nat.mul_le_mul_right (t+1) hlen') 1)

#print axioms reach_mono
#print axioms path_reach
#print axioms connect_anchors
#print axioms quadratic_connected_obstruction
end AnchorConnectivity
