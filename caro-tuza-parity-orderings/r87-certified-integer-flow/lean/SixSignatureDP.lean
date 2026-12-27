import ExactMinPlus

namespace SixSignatureDP
inductive LeftKind where
  | zero | positiveEven | odd
deriving DecidableEq, BEq

abbrev Flag := LeftKind × Bool

def leftKind (a : Nat) : LeftKind :=
  if a=0 then .zero else if a%2=0 then .positiveEven else .odd

def summary (a b : Nat) : Flag := (leftKind a,b==0)

def combineKind : LeftKind → LeftKind → LeftKind
  | .zero,y => y
  | x,.zero => x
  | .odd,.odd => .positiveEven
  | .positiveEven,.positiveEven => .positiveEven
  | _,_ => .odd

def combineFlag (x y : Flag) : Flag :=
  (combineKind x.1 y.1, x.2 && y.2)

theorem leftKind_add (a b : Nat) : leftKind (a+b) = combineKind (leftKind a) (leftKind b) := by
  by_cases ha : a=0
  · subst a; simp [leftKind,combineKind]
  · by_cases hb : b=0
    · subst b
      have h : combineKind (leftKind a) LeftKind.zero = leftKind a := by cases leftKind a <;> rfl
      simpa [leftKind,ha] using h.symm
    · by_cases hp : a%2=0 <;> by_cases hq : b%2=0
      · have h : (a+b)%2=0 := by omega
        have hn : a+b≠0 := by omega
        simp [leftKind,ha,hb,hp,hq,h,combineKind]
      · have h : (a+b)%2≠0 := by omega
        have hn : a+b≠0 := by omega
        simp [leftKind,ha,hb,hp,hq,h,combineKind]
      · have h : (a+b)%2≠0 := by omega
        have hn : a+b≠0 := by omega
        simp [leftKind,ha,hb,hp,hq,h,combineKind]
      · have h : (a+b)%2=0 := by omega
        have hn : a+b≠0 := by omega
        simp [leftKind,ha,hb,hp,hq,h,combineKind]

theorem summary_add (a b c d : Nat) :
    summary (a+c) (b+d) = combineFlag (summary a b) (summary c d) := by
  simp [summary,combineFlag,leftKind_add]
  by_cases hb : b=0
  · subst b; simp
  · by_cases hd : d=0
    · subst d; simp
    · have hn : b+d≠0 := by omega
      have h1 : (b==0)=false := by simp [hb]
      have h2 : (d==0)=false := by simp [hd]
      have h3 : (b+d==0)=false := by simp [hb]
      rw [h1,h2,h3]
      rfl

def penaltyFlag (typeB : Bool) (f : Flag) : Nat :=
  if f.1 = .positiveEven ∧ (typeB=false ∨ f.2=false) then 1 else 0

def numericPenalty (typeB : Bool) (a b : Nat) : Nat :=
  if a≠0 ∧ a%2=0 ∧ (typeB=false ∨ b≠0) then 1 else 0

theorem penalty_exact (typeB : Bool) (a b : Nat) :
    penaltyFlag typeB (summary a b) = numericPenalty typeB a b := by
  by_cases ha : a=0 <;> by_cases hp : a%2=0 <;> by_cases hb : b=0 <;>
    simp [penaltyFlag,summary,leftKind, numericPenalty,ha,hp,hb]

def flags : List Flag :=
  [(.zero,false),(.zero,true),(.positiveEven,false),(.positiveEven,true),(.odd,false),(.odd,true)]

theorem flag_member (f : Flag) : f∈flags := by
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> simp [flags]

def allVectors : Nat → List (List Flag)
  | 0 => [[]]
  | k+1 => flags.flatMap (fun f => (allVectors k).map (f::·))

theorem vectors_length (k : Nat) : (allVectors k).length = 6^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allVectors,List.length_flatMap,List.length_map,ih,flags,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.pow_succ]
    omega

theorem vector_member (xs : List Flag) (k : Nat) (h : xs.length=k) :
    xs∈allVectors k := by
  induction xs generalizing k with
  | nil => subst k; simp [allVectors]
  | cons f fs ih =>
    have hk : k=fs.length+1 := h.symm
    subst k
    apply List.mem_flatMap.mpr
    exact ⟨f,flag_member f,List.mem_map.mpr ⟨fs,ih fs.length rfl,rfl⟩⟩

def combineVector (xs ys : List Flag) : List Flag :=
  List.zipWith combineFlag xs ys

theorem combine_length (xs ys : List Flag) (h : xs.length=ys.length) :
    (combineVector xs ys).length = xs.length := by
  simp [combineVector,h]

theorem dp_signature_length (xs : List (ExactMinPlus.Entry (List Flag) W))
    (rows : List (List (ExactMinPlus.Entry (List Flag) W))) (k : Nat)
    (hx : ∀ x∈xs, x.signature.length=k)
    (hr : ∀ row∈rows, ∀ x∈row, x.signature.length=k) :
    ∀ z∈ExactMinPlus.dp combineVector xs rows, z.signature.length=k := by
  induction rows generalizing xs with
  | nil => exact hx
  | cons row rows ih =>
    apply ih
    · intro z hz
      have hz' := ExactMinPlus.prune_subset _ z hz
      obtain ⟨x,hxm,y,hym,he⟩ := (ExactMinPlus.expand_member combineVector xs row z).mp hz'
      subst z
      simp only [ExactMinPlus.advance]
      rw [combine_length _ _ ((hx x hxm).trans (hr row List.mem_cons_self y hym).symm),hx x hxm]
    · intro r h r' h'
      exact hr r (List.mem_cons_of_mem _ h) r' h'

/-- At most six states per cover vertex; the pruned DP stores no more
than 6^k entries whenever its initial table is unique and all local
signatures are k-vectors. No runtime claim is made for list insertion. -/
theorem dp_size_bound {W : Type} (xs : List (ExactMinPlus.Entry (List Flag) W))
    (rows : List (List (ExactMinPlus.Entry (List Flag) W))) (k : Nat)
    (hu : (xs.map ExactMinPlus.Entry.signature).Nodup)
    (hx : ∀ x∈xs, x.signature.length=k)
    (hr : ∀ row∈rows, ∀ x∈row, x.signature.length=k) :
    (ExactMinPlus.dp combineVector xs rows).length ≤ 6^k := by
  have h := ExactMinPlus.dp_unique combineVector xs rows hu
  have hsub : ((ExactMinPlus.dp combineVector xs rows).map ExactMinPlus.Entry.signature) ⊆ allVectors k := by
    intro x hm
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
    subst x
    exact vector_member _ k (dp_signature_length xs rows k hx hr z hz)
  have hl := h.length_le_of_subset hsub
  simpa only [List.length_map,vectors_length] using hl

#print axioms leftKind_add
#print axioms summary_add
#print axioms penalty_exact
#print axioms vectors_length
#print axioms vector_member
#print axioms combine_length
#print axioms dp_signature_length
#print axioms dp_size_bound
end SixSignatureDP
