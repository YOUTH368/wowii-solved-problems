import AutomatonTrace
namespace ParityAutomaton

def groupCount (xs : List Nat) : List Nat → Nat
  | [] => 0
  | t::ts => count t xs + groupCount xs ts

theorem groupCount_cons (a : Nat) (xs L : List Nat) (h : L.Nodup) :
    groupCount (a::xs) L = groupCount xs L + (if a ∈ L then 1 else 0) := by
  induction L with
  | nil => simp [groupCount]
  | cons t ts ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    by_cases he : a=t
    · subst t
      rw [groupCount, groupCount, count_cons_eq, ih ht]
      simp [hn]
      omega
    · rw [groupCount, groupCount, count_cons_ne a t xs he, ih ht]
      simp [he]
      omega

theorem groupCount_word (xs L : List Nat) (h : L.Nodup) :
    groupCount xs L = xs.countP (fun a => decide (a∈L)) := by
  induction xs with
  | nil =>
    induction L with
    | nil => rfl
    | cons t ts ih =>
      have ht := List.nodup_cons.mp h
      simp [groupCount,count,ih ht.2]
  | cons a as ih =>
    rw [groupCount_cons a as L h, ih, List.countP_cons]
    simp

theorem groupCount_neighbors (H : Nat → Bool) (xs L : List Nat) (h : L.Nodup)
    (hmem : ∀ a ∈ xs, a ∈ L ↔ H a = true) :
    groupCount xs L = xs.countP H := by
  rw [groupCount_word xs L h]
  apply List.countP_congr
  intro a ha
  simpa using hmem a ha

def xorParity (q : State) : List Nat → Bool
  | [] => false
  | t::ts => xor (q t).parity (xorParity q ts)

def anySeen (q : State) (L : List Nat) : Bool := L.any (fun t => (q t).seen)
def anyLive (q : State) (L : List Nat) : Bool := L.any (fun t => (q t).live)

theorem mod2_add (a b : Nat) :
    ((a+b)%2 == 1) = xor (a%2 == 1) (b%2 == 1) := by
  by_cases ha : a%2=1 <;> by_cases hb : b%2=1
  · have h : (a+b)%2=0 := by omega
    simp [ha,hb,h]
  · have h : (a+b)%2=1 := by omega
    have hb0 : b%2=0 := by omega
    simp [ha,hb0,h]
  · have h : (a+b)%2=1 := by omega
    have ha0 : a%2=0 := by omega
    simp [ha0,hb,h]
  · have h : (a+b)%2=0 := by omega
    have ha0 : a%2=0 := by omega
    have hb0 : b%2=0 := by omega
    simp [ha0,hb0,h]

theorem nonzero_add (a b : Nat) : ((a+b) != 0) = ((a != 0) || (b != 0)) := by
  by_cases ha : a=0
  · subst a
    simp
  · have h1 : (a != 0)=true := bne_iff_ne.mpr ha
    have h2 : (a+b != 0)=true := bne_iff_ne.mpr (by omega)
    rw [h1,h2]
    rfl

theorem xorParity_exact (q : State) (xs L : List Nat) (h : pastExact q xs) :
    xorParity q L = (groupCount xs L % 2 == 1) := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    simp [xorParity, groupCount,(h t).2,ih,mod2_add]

theorem anySeen_exact (q : State) (xs L : List Nat) (h : pastExact q xs) :
    anySeen q L = (groupCount xs L  !=  0) := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    simp only [anySeen,List.any_cons,groupCount,(h t).1,nonzero_add]
    rw [← anySeen,ih]

theorem anyLive_exact (q : State) (xs L : List Nat)
    (h : ∀ t, (q t).live = (count t xs  !=  0)) :
    anyLive q L = (groupCount xs L  !=  0) := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    simp only [anyLive,List.any_cons,groupCount,h t,nonzero_add]
    rw [← anyLive,ih]

def transitionSignature (q r : State) (L : List Nat) : Bool × Bool × Bool :=
  (xorParity q L, !(anySeen q L), !(anyLive r L))

def numericSignature (a b : Nat) : Bool × Bool × Bool :=
  (a%2==1,a==0,b==0)

theorem transitionSignature_exact (q r : State) (past future L : List Nat)
    (hPast : pastExact q past) (hFuture : trace r future) :
    transitionSignature q r L =
      numericSignature (groupCount past L) (groupCount future L) := by
  rw [transitionSignature,numericSignature,xorParity_exact q past L hPast,
    anySeen_exact q past L hPast,anyLive_exact r future L (live_exact r future hFuture)]
  simp [bne]

def defectFromFlag (B : Bool) (p z o : Bool) : Bool :=
  !p && !z && (!B || !o)

def numericDefect (B : Bool) (a b : Nat) : Bool :=
  (a%2==0) && (a != 0) && (!B || (b != 0))

theorem signature_defect (B : Bool) (a b : Nat) :
    defectFromFlag B (numericSignature a b).1 (numericSignature a b).2.1
      (numericSignature a b).2.2 = numericDefect B a b := by
  by_cases ha : a%2=0
  · simp [numericSignature,numericDefect,defectFromFlag,ha,bne]
  · have h : a%2=1 := by omega
    simp [numericSignature,numericDefect,defectFromFlag,h]

theorem automaton_defect_exact (B : Bool) (q r : State) (past future L : List Nat)
    (hPast : pastExact q past) (hFuture : trace r future) (hL : L.Nodup)
    (H : Nat → Bool) (hp : ∀ a ∈ past, a ∈ L ↔ H a = true)
    (hf : ∀ a ∈ future, a ∈ L ↔ H a = true) :
    defectFromFlag B (xorParity q L) (!(anySeen q L)) (!(anyLive r L)) =
      numericDefect B (past.countP H) (future.countP H) := by
  let T := transitionSignature q r L
  have hT : T = numericSignature (past.countP H) (future.countP H) := by
    rw [← groupCount_neighbors H past L hL hp, ← groupCount_neighbors H future L hL hf]
    exact transitionSignature_exact q r past future L hPast hFuture
  change defectFromFlag B T.1 T.2.1 T.2.2 = _
  rw [hT,signature_defect]

#print axioms groupCount_word
#print axioms groupCount_neighbors
#print axioms xorParity_exact
#print axioms anySeen_exact
#print axioms anyLive_exact
#print axioms transitionSignature_exact
#print axioms signature_defect
#print axioms automaton_defect_exact
end ParityAutomaton
