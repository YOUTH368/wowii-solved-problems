/- SPDX-License-Identifier: MIT -/
import Std

namespace CertifiedDeletion
variable {V : Type} [BEq V] [LawfulBEq V]

def survivors (vs ds : List V) : List V := vs.filter (fun x => !ds.contains x)
def deleteOne (vs : List V) (x : V) : List V := vs.filter (fun y=> !(y==x))

theorem survivor_mem (vs ds : List V) (x : V) :
    x∈survivors vs ds ↔ x∈vs ∧ x∉ds := by
  simp [survivors]

theorem delete_mem (vs : List V) (x y : V) :
    y∈deleteOne vs x ↔ y∈vs ∧ y≠x := by
  simp [deleteOne]

omit [LawfulBEq V] in
theorem survivor_cons (vs ds : List V) (x : V) :
    survivors vs (x::ds)=survivors (deleteOne vs x) ds := by
  unfold survivors deleteOne
  rw [List.filter_filter]
  apply List.filter_congr
  intro y _
  simp only [List.contains_cons, Bool.not_or]
  exact Bool.and_comm _ _

omit [LawfulBEq V] in
theorem survivor_nil (vs : List V) : survivors vs []=vs := by
  unfold survivors
  apply List.filter_eq_self.mpr
  intro x _
  rfl

theorem survivor_erase (vs ds : List V) (x : V) (hx : x∈ds) :
    survivors (deleteOne vs x) (ds.erase x)=survivors vs ds := by
  unfold survivors deleteOne
  rw [List.filter_filter]
  apply List.filter_congr
  intro y _
  by_cases h : y=x
  · subst y; simp [hx]
  · have he : (ds.erase x).contains y=ds.contains y := by
      cases h1 : (ds.erase x).contains y <;> cases h2 : ds.contains y <;> simp_all [List.mem_erase_of_ne]
    simp [h]

/-- Correctness obligation for a graph-specific obstruction oracle.
On the actual current induced vertex list, None is iff acceptable.
Every reported obstruction is contained in the current universe and
must be hit by any acceptable deletion candidate. -/
def OracleValid (good : List V→Prop) (oracle : List V→Option (List V)) : Prop :=
  (∀ vs, oracle vs=none ↔ good vs) ∧
  (∀ vs w,oracle vs=some w →
    w⊆vs ∧ ∀ ds,ds.Nodup → ds⊆vs → good (survivors vs ds) →
      ∃ x∈w,x∈ds)

def validDeletion (good : List V→Prop) (vs : List V) (k : Nat) (ds : List V) : Prop :=
  ds.Nodup ∧ ds⊆vs ∧ ds.length≤k ∧ good (survivors vs ds)

/-- Bounded search tree, with actual concrete deleted vertex list returned. -/
def search (oracle : List V→Option (List V)) : Nat→List V→Option (List V)
  | 0,vs => match oracle vs with
    | none => some []
    | some _ => none
  | k+1,vs => match oracle vs with
    | none => some []
    | some w => w.findSome? (fun x => (search oracle k (deleteOne vs x)).map (x::·))

theorem findSome_witness {A B : Type} (f : A→Option B) (xs : List A) (y : B) :
    xs.findSome? f = some y → ∃ x∈xs,f x=some y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.findSome?_cons]
    cases h : f x with
    | none =>
      intro he
      obtain ⟨z,hz,hf⟩ := ih he
      exact ⟨z,List.mem_cons_of_mem _ hz,hf⟩
    | some z =>
      intro he
      injection he with hz
      exact ⟨x,List.mem_cons_self,h.trans (congrArg some hz)⟩

theorem findSome_exists {A B : Type} (f : A→Option B) (xs : List A)
    (h : ∃ x∈xs,∃ y,f x=some y) : ∃ y,xs.findSome? f=some y := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.findSome?_cons]
    cases hf : f x with
    | some z => exact ⟨z,rfl⟩
    | none =>
      obtain ⟨a,ha,y,hy⟩ := h
      rcases List.mem_cons.mp ha with rfl|ha
      · rw [hf] at hy; contradiction
      · exact ih ⟨a,ha,y,hy⟩

theorem search_sound (good : List V→Prop) (oracle : List V→Option (List V))
    (ho : OracleValid good oracle) (k : Nat) (vs ds : List V)
    (hs : search oracle k vs=some ds) : validDeletion good vs k ds := by
  induction k generalizing vs ds with
  | zero =>
    unfold search at hs
    cases h : oracle vs with
    | none =>
      rw [h] at hs
      simp only [Option.some.injEq] at hs
      subst ds
      exact ⟨List.nodup_nil,by simp,by simp,by rw [survivor_nil]; exact (ho.1 vs).mp h⟩
    | some w => rw [h] at hs; contradiction
  | succ k ih =>
    unfold search at hs
    cases h : oracle vs with
    | none =>
      rw [h] at hs
      simp only [Option.some.injEq] at hs
      subst ds
      exact ⟨List.nodup_nil,by simp,by simp,by rw [survivor_nil]; exact (ho.1 vs).mp h⟩
    | some w =>
      rw [h] at hs
      obtain ⟨x,hx,hf⟩ := findSome_witness _ _ _ hs
      cases he : search oracle k (deleteOne vs x) with
      | none => simp [he] at hf
      | some rest =>
        simp only [he,Option.map_some,Option.some.injEq] at hf
        subst ds
        obtain ⟨hn,hm,hk,hgood⟩ := ih _ _ he
        have hxm := (ho.2 vs w h).1 hx
        refine ⟨List.nodup_cons.mpr ⟨?_,hn⟩,?_,by simp; omega,?_⟩
        · intro hx'
          exact (delete_mem vs x x).mp (hm hx') |>.2 rfl
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact hxm
          · exact (delete_mem vs x z).mp (hm hz) |>.1
        · rw [survivor_cons]; exact hgood

theorem search_complete (good : List V→Prop) (oracle : List V→Option (List V))
    (ho : OracleValid good oracle) (k : Nat) (vs ds : List V)
    (hd : validDeletion good vs k ds) : ∃ out,search oracle k vs=some out := by
  induction k generalizing vs ds with
  | zero =>
    obtain ⟨_,_,hk,hgood⟩ := hd
    have he : ds=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    subst ds
    have hg : good vs := by rwa [survivor_nil] at hgood
    exact ⟨[],by simp [search,(ho.1 vs).mpr hg]⟩
  | succ k ih =>
    cases h : oracle vs with
    | none => exact ⟨[],by simp [search,h]⟩
    | some w =>
      obtain ⟨hn,hm,hk,hgood⟩ := hd
      obtain ⟨x,hx,hxd⟩ := (ho.2 vs w h).2 ds hn hm hgood
      let rest := ds.erase x
      have hrest : validDeletion good (deleteOne vs x) k rest := by
        refine ⟨hn.erase x,?_,?_,?_⟩
        · intro a ha
          apply (delete_mem vs x a).mpr
          refine ⟨hm (List.mem_of_mem_erase ha),?_⟩
          intro he
          subst a
          exact hn.not_mem_erase ha
        · dsimp [rest]
          have hpos : 0<ds.length := List.length_pos_of_mem hxd
          rw [List.length_erase_of_mem hxd]
          omega
        · exact survivor_erase vs ds x hxd ▸ hgood -- orientation adjusted if necessary
      obtain ⟨out,hout⟩ := ih _ _ hrest
      have hx' : (search oracle k (deleteOne vs x)).map (x::·)=some (x::out) := by simp [hout]
      unfold search
      rw [h]
      exact findSome_exists _ _ ⟨x,hx,_,hx'⟩

theorem search_failure_iff (good : List V→Prop) (oracle : List V→Option (List V))
    (ho : OracleValid good oracle) (k : Nat) (vs : List V) :
    search oracle k vs=none ↔ ¬ ∃ ds,validDeletion good vs k ds := by
  constructor
  · rintro he ⟨ds,hd⟩
    obtain ⟨out,hout⟩ := search_complete good oracle ho k vs ds hd
    rw [he] at hout
    contradiction
  · intro hn
    cases h : search oracle k vs with
    | none => rfl
    | some ds => exact False.elim (hn ⟨ds,search_sound good oracle ho k vs ds h⟩)

#print axioms survivor_mem
#print axioms delete_mem
#print axioms survivor_cons
#print axioms survivor_erase
#print axioms findSome_witness
#print axioms findSome_exists
#print axioms search_sound
#print axioms search_complete
#print axioms search_failure_iff
end CertifiedDeletion
