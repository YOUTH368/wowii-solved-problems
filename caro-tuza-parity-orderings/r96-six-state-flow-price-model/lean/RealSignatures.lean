/- SPDX-License-Identifier: MIT -/
import SignatureFlowRow
namespace ParityAutomaton
open SixSignatureDP

def canonicalRawSignature : Flag→Signature
  | (.zero,b)=>(false,true,b)
  | (.positiveEven,b)=>(false,false,b)
  | (.odd,b)=>(true,false,b)

theorem fromFlag_inverse (f : Flag) :
    flagFromSignature (canonicalRawSignature f)=f := by
  rcases f with ⟨a,b⟩
  cases a <;> rfl

def validSignature (s : Signature) : Prop := s.2.1=true→s.1=false

theorem flag_inverse_valid (s : Signature) (h : validSignature s) :
    canonicalRawSignature (flagFromSignature s)=s := by
  rcases s with ⟨p,e,l⟩
  cases p <;> cases e <;> simp_all [validSignature,canonicalRawSignature,flagFromSignature]

theorem embed_flags_valid {n : Nat} (q : finiteState n) (v : Nat) :
    validFlags (embedState q v) := by
  by_cases hv : v<n
  · exact (embed_supported q).1 v hv
  · rw [(embed_supported q).2 v (by omega)]
    simp [validFlags,deadFlags]

theorem xorParity_false_of_unseen (q : State) (L : List Nat)
    (hv : ∀ v,validFlags (q v)) (hs : anySeen q L=false) :
    xorParity q L=false := by
  induction L with
  | nil=>rfl
  | cons v vs ih=>
    have hh : (q v).seen=false ∧ anySeen q vs=false := by
      simpa [anySeen] using hs
    have hp := hv v hh.1
    simp [xorParity,hp,ih hh.2]

theorem transition_signature_valid {n : Nat} (q r : finiteState n) (L : List Nat) :
    validSignature (transitionSignature (embedState q) (embedState r) L) := by
  intro hs
  have hu : anySeen (embedState q) L=false := by simpa [transitionSignature] using hs
  exact xorParity_false_of_unseen _ _ (embed_flags_valid q) hu

/-- Every actual arc in the finite graph (even before a flow is chosen)
has a canonical one-of-six category, never odd with zero earlier
neighbors. Therefore the signature conversion is lossless. -/
theorem arc_signature_canonical {n : Nat} (L : Nat→List Nat) (e : TraceArc n) :
    canonicalRawSignature (flagFromSignature (arcFullCategory L e).2)=(arcFullCategory L e).2 :=
  flag_inverse_valid _ (transition_signature_valid _ _ _)

theorem canonical_signature_inj (f g : Flag)
    (h : canonicalRawSignature f=canonicalRawSignature g) : f=g := by
  have he := congrArg flagFromSignature h
  simpa [fromFlag_inverse] using he

theorem sixFlag_universe : flags.Nodup ∧ flags.length=6 ∧ ∀ f : Flag,f∈flags :=
  ⟨by decide,rfl,flag_member⟩

#print axioms fromFlag_inverse
#print axioms flag_inverse_valid
#print axioms xorParity_false_of_unseen
#print axioms arc_signature_canonical
#print axioms canonical_signature_inj
#print axioms sixFlag_universe
end ParityAutomaton
