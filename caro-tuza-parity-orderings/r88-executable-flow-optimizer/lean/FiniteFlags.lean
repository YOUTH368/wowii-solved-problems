import PhysicalCover
namespace ParityAutomaton

def validFlags (f : Flags) : Prop := f.seen=false → f.parity=false

def encodeFlags (f : Flags) : Fin 6 :=
  if f.seen then
    if f.parity then if f.live then 5 else 4
    else if f.live then 3 else 2
  else if f.live then 1 else 0

def decodeFlags (x : Fin 6) : Flags :=
  ⟨decide (4≤x.val), decide (2≤x.val), x.val % 2 == 1⟩

theorem decode_valid (x : Fin 6) : validFlags (decodeFlags x) := by
  unfold validFlags decodeFlags
  simp
  omega

theorem decode_encode (f : Flags) (hf : validFlags f) :
    decodeFlags (encodeFlags f) = f := by
  rcases f with ⟨p,s,l⟩
  cases p <;> cases s <;> cases l <;> simp_all [decodeFlags,encodeFlags,validFlags] <;> decide

theorem encode_decode (x : Fin 6) : encodeFlags (decodeFlags x) = x := by
  have hx : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 := by omega
  apply Fin.ext
  rcases hx with h|h|h|h|h|h <;> simp [decodeFlags,encodeFlags,h] <;> decide

def finiteState (n : Nat) := Fin n → Fin 6

def deadFlags : Flags := ⟨false,false,false⟩

def embedState {n : Nat} (q : finiteState n) : State :=
  fun t => if h : t<n then decodeFlags (q ⟨t,h⟩) else deadFlags

def restrictState {n : Nat} (q : State) : finiteState n := fun t => encodeFlags (q t.val)

def supportedState (n : Nat) (q : State) : Prop :=
  (∀ t<n, validFlags (q t)) ∧ ∀ t, n≤t → q t=deadFlags

theorem restrict_embed {n : Nat} (q : finiteState n) :
    restrictState (embedState q) = q := by
  funext t
  simp [restrictState,embedState,t.isLt,encode_decode]

theorem embed_supported {n : Nat} (q : finiteState n) :
    supportedState n (embedState q) := by
  constructor
  · intro t ht
    simp only [embedState, dif_pos ht]
    apply decode_valid
  · intro t ht
    simp [embedState,show ¬ t<n by omega]

theorem embed_restrict {n : Nat} (q : State) (h : supportedState n q) :
    embedState (restrictState (n:=n) q) = q := by
  funext t
  by_cases ht : t<n
  · simp [embedState,restrictState,ht,decode_encode (q t) (h.1 t ht)]
  · simp [embedState,ht,h.2 t (by omega)]

theorem past_flags_valid (q : State) (past : List Nat) (h : pastExact q past) (t : Nat) :
    validFlags (q t) := by
  intro hs
  have h' := (h t).1
  have h0 : count t past=0 := by
    by_cases hz : count t past=0
    · exact hz
    · have htrue : (count t past != 0)=true := bne_iff_ne.mpr hz
      rw [htrue,hs] at h'
      contradiction
  simp [(h t).2,h0]

theorem step_supported {n : Nat} (q r : State) (a : Nat) (ha : a<n)
    (hq : supportedState n q) (hs : step q r a) :
    supportedState n r := by
  constructor
  · intro t ht
    by_cases he : t=a
    · subst t
      have h : (q a).live = true ∧ (r a).seen = true ∧ (r a).parity = !(q a).parity :=
        by simpa using hs a
      simp [validFlags,h.2.1]
    · have hr : r t=q t := by simpa [he] using hs t
      rw [hr]
      exact hq.1 t ht
  · intro t ht
    have he : t≠a := by omega
    have hr : r t=q t := by simpa [he] using hs t
    exact hr.trans (hq.2 t ht)

def finiteStep {n : Nat} (q r : finiteState n) (a : Fin n) : Prop :=
  ∀ t : Fin n, if t=a then
    (decodeFlags (q t)).live=true ∧ (decodeFlags (r t)).seen=true ∧
      (decodeFlags (r t)).parity= !(decodeFlags (q t)).parity
    else r t=q t

theorem finiteStep_iff {n : Nat} (q r : finiteState n) (a : Fin n) :
    finiteStep q r a ↔ step (embedState q) (embedState r) a.val := by
  constructor
  · intro h t
    by_cases ht : t<n
    · by_cases he : t=a.val
      · subst t
        rw [if_pos rfl]
        exact (by simpa [embedState,a.isLt] using h a :
          (embedState q a.val).live = true ∧ (embedState r a.val).seen = true ∧
            (embedState r a.val).parity = !(embedState q a.val).parity)
      · have he' : (⟨t,ht⟩ : Fin n)≠a := fun H => he (congrArg Fin.val H)
        have hr : r ⟨t,ht⟩=q ⟨t,ht⟩ := by simpa [he'] using h ⟨t,ht⟩
        simp [he,embedState,ht,hr]
    · have he : t≠a.val := by have := a.isLt; omega
      simp [he,embedState,ht]
  · intro h t
    by_cases he : t=a
    · subst t
      have hs : (embedState q a.val).live=true ∧ (embedState r a.val).seen=true ∧
        (embedState r a.val).parity= !(embedState q a.val).parity := by simpa using h a.val
      simpa [embedState,a.isLt] using hs
    · have hv : t.val≠a.val := fun E => he (Fin.ext E)
      have hD : decodeFlags (r t)=decodeFlags (q t) := by
        simpa [hv,embedState,t.isLt] using h t.val
      rw [if_neg he]
      rw [← encode_decode (r t),hD,encode_decode]

#print axioms decode_valid
#print axioms decode_encode
#print axioms encode_decode
#print axioms restrict_embed
#print axioms embed_supported
#print axioms embed_restrict
#print axioms past_flags_valid
#print axioms step_supported
#print axioms finiteStep_iff
end ParityAutomaton
