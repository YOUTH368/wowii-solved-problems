/- SPDX-License-Identifier: MIT -/
import ReferenceLocalTable
import CheckedExtraction

namespace ParityAutomaton

/-- Deterministic first matching physical vertex, removing that one
occurrence and preserving all the others. -/
def pickLabel {α : Type} (lab : α→Nat) (a : Nat) : List α → Option (α × List α)
  | [] => none
  | v::vs =>
    if lab v=a then some (v,vs)
    else (pickLabel lab a vs).map (fun p => (p.1,v::p.2))

theorem pickLabel_sound {α : Type} (lab : α→Nat) (a : Nat) (vs : List α)
    (v : α) (rest : List α) (h : pickLabel lab a vs=some (v,rest)) :
    vs.Perm (v::rest) ∧ lab v=a := by
  induction vs generalizing v rest with
  | nil => contradiction
  | cons z zs ih =>
    by_cases hz : lab z=a
    · simp [pickLabel,hz] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨List.Perm.refl _,hz⟩
    · cases htail : pickLabel lab a zs with
      | none => simp [pickLabel,hz,htail] at h
      | some p =>
        rcases p with ⟨b,bs⟩
        simp [pickLabel,hz,htail] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hp,hb⟩ := ih _ _ htail
        exact ⟨(hp.cons z).trans (List.Perm.swap _ _ _),hb⟩

theorem pickLabel_complete {α : Type} (lab : α→Nat) (a : Nat) (vs : List α)
    (h : a∈vs.map lab) : ∃ v rest, pickLabel lab a vs=some (v,rest) := by
  induction vs with
  | nil => contradiction
  | cons z zs ih =>
    by_cases hz : lab z=a
    · exact ⟨z,zs,by simp [pickLabel,hz]⟩
    · have h' : a∈zs.map lab := by
        rcases List.mem_cons.mp h with he|ha
        · exact (hz he.symm).elim
        · exact ha
      obtain ⟨v,rest,hr⟩ := ih h'
      exact ⟨v,z::rest,by simp [pickLabel,hz,hr]⟩

/-- Executable physical realization of a word of labels, rejecting
mismatched multiplicities. Uses no classical choice. -/
def liftWordExec {α : Type} (lab : α→Nat) (vs : List α) : List Nat→Option (List α)
  | [] => if vs.isEmpty then some [] else none
  | a::as => do
    let (v,rest) ← pickLabel lab a vs
    let tail ← liftWordExec lab rest as
    pure (v::tail)

theorem liftWordExec_sound {α : Type} (lab : α→Nat) (vs : List α)
    (w : List Nat) (order : List α) (h : liftWordExec lab vs w=some order) :
    vs.Perm order ∧ order.map lab=w := by
  induction w generalizing vs order with
  | nil =>
    cases vs with
    | nil =>
      simp [liftWordExec] at h
      subst order
      exact ⟨List.Perm.nil,rfl⟩
    | cons z zs => simp [liftWordExec] at h
  | cons a as ih =>
    cases hp : pickLabel lab a vs with
    | none => simp [liftWordExec,hp] at h
    | some p =>
      rcases p with ⟨v,rest⟩
      cases hr : liftWordExec lab rest as with
      | none => simp [liftWordExec,hp,hr] at h
      | some tail =>
        simp [liftWordExec,hp,hr] at h
        subst order
        obtain ⟨hperm,hl⟩ := pickLabel_sound lab a vs v rest hp
        obtain ⟨hrperm,hrlab⟩ := ih rest tail hr
        exact ⟨hperm.trans (hrperm.cons v),by simp [hl,hrlab]⟩

theorem liftWordExec_complete {α : Type} (lab : α→Nat) (vs : List α)
    (w : List Nat) (h : (vs.map lab).Perm w) :
    ∃ order, liftWordExec lab vs w=some order := by
  induction w generalizing vs with
  | nil =>
    have hnil := h.symm.nil_eq
    have hv : vs=[] := List.map_eq_nil_iff.mp hnil.symm
    subst vs
    exact ⟨[],rfl⟩
  | cons a as ih =>
    have ha : a∈vs.map lab := h.mem_iff.mpr List.mem_cons_self
    obtain ⟨v,rest,hp⟩ := pickLabel_complete lab a vs ha
    obtain ⟨hperm,hl⟩ := pickLabel_sound lab a vs v rest hp
    have hr := (hperm.map lab).symm.trans h
    simp only [List.map_cons,hl] at hr
    obtain ⟨tail,ht⟩ := ih rest hr.cons_inv
    exact ⟨v::tail,by simp [liftWordExec,hp,ht]⟩

theorem liftWordExec_iff {α : Type} (lab : α→Nat) (vs : List α) (w : List Nat) :
    (∃ order,liftWordExec lab vs w=some order) ↔
      ∀ a,count a (vs.map lab)=count a w := by
  constructor
  · rintro ⟨order,h⟩
    obtain ⟨hp,he⟩ := liftWordExec_sound lab vs w order h
    exact (exact_multiplicities_iff lab vs w).mpr ⟨order,hp,he⟩
  · intro h
    apply liftWordExec_complete lab vs w
    apply List.perm_iff_count.mpr
    intro a
    simpa only [List.count_eq_countP,count] using h a

#print axioms pickLabel_sound
#print axioms pickLabel_complete
#print axioms liftWordExec_sound
#print axioms liftWordExec_complete
#print axioms liftWordExec_iff
end ParityAutomaton
