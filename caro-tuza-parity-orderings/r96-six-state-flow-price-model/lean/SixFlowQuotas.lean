/- SPDX-License-Identifier: MIT -/
import FlowQuotaArithmetic
import RealSignatures
namespace ParityAutomaton
open AssignmentPrices _root_.DirectedEuler SixSignatureDP

def arcFlagCategory {n : Nat} (L : Nat→List Nat) (e : TraceArc n) : Nat×Flag :=
  (e.emit.val,flagFromSignature (arcFullCategory L e).2)

theorem arc_flag_quota_exact {n : Nat} (L : Nat→List Nat) (types : List (TraceArc n))
    (x : TraceArc n→Nat) (l : Nat) (f : Flag) :
    linearLabelCount (arcFlagCategory L) types x (l,f)=
      linearLabelCount (arcFullCategory L) types x (l,canonicalRawSignature f) := by
  rw [←labelCount_expand,←labelCount_expand]
  unfold labelCount
  apply List.countP_congr
  intro e _
  simp only [decide_eq_true_eq,arcFlagCategory,arcFullCategory,Prod.mk.injEq]
  constructor
  · rintro ⟨hl,hf⟩
    refine ⟨hl,?_⟩
    have h := arc_signature_canonical L e
    change canonicalRawSignature (flagFromSignature (transitionSignature (embedState e.src.1)
      (embedState e.dst.1) (L e.emit.val)))=_ at h
    rw [hf] at h
    exact h.symm
  · rintro ⟨hl,hf⟩
    exact ⟨hl,by rw [hf,fromFlag_inverse]⟩

theorem raw_invalid_quota_zero {n : Nat} (L : Nat→List Nat) (types : List (TraceArc n))
    (x : TraceArc n→Nat) (l : Nat) (s : Signature)
    (hinv : canonicalRawSignature (flagFromSignature s)≠s) :
    linearLabelCount (arcFullCategory L) types x (l,s)=0 := by
  rw [←labelCount_expand]
  unfold labelCount
  apply List.countP_eq_zero.mpr
  intro e _ h
  have h' := congrArg Prod.snd (of_decide_eq_true h : arcFullCategory L e=(l,s))
  have hc := arc_signature_canonical L e
  rw [h'] at hc
  exact hinv hc

theorem arc_flag_sum {n : Nat} (L : Nat→List Nat) (types : List (TraceArc n))
    (x : TraceArc n→Nat) (l : Nat) :
    (flags.map (fun c=>linearLabelCount (arcFlagCategory L) types x (l,c))).sum =
      linearLabelCount (fun e=>e.emit.val) types x l :=
  linear_category_sum (fun e=>e.emit.val) (fun e=>(arcFlagCategory L e).2)
    types x flags sixFlag_universe.1 sixFlag_universe.2.2 l

theorem actual_flag_quota_margins {k m t : Nat}
    (base : Fin m→Fin t) (X : Fin m→Fin k→Bool)
    (L : Nat→List Nat) (types : List (TraceArc (labelBound k t))) (x : TraceArc (labelBound k t)→Nat)
    (hm : ∀ a∈List.range (labelBound k t),linearLabelCount (fun e=>e.emit.val) types x a=rowLabel base X a) :
    ∀ l,(flags.map (fun c=>linearLabelCount (arcFlagCategory L) types x (l,c))).sum =
      (labelClass (refinedLabel base X) (localVertices k m) l).length := by
  intro l
  rw [arc_flag_sum,←rowLabel_length_class]
  exact (finite_labelCount_iff (fun e=>e.emit.val) types x _
    (rowLabel base X) (fun e _=>List.mem_range.mpr e.emit.isLt)
    (fun a ha=>rowLabel_zero_outside base X a (by simpa [List.mem_range] using ha))).mp hm l

theorem flag_assignment_raw_quota {V : Type} (a : V→Flag) (vs : List V) (s : Signature) :
    quota (fun v=>canonicalRawSignature (a v)) vs s=
      if canonicalRawSignature (flagFromSignature s)=s then quota a vs (flagFromSignature s) else 0 := by
  unfold quota
  split
  · rename_i he
    apply List.countP_congr
    intro v _
    simp only [decide_eq_true_eq]
    constructor
    · intro hv
      have h:=congrArg flagFromSignature hv
      simpa [fromFlag_inverse] using h
    · intro hv
      rw [hv,he]
  · rename_i hne
    apply List.countP_eq_zero.mpr
    intro v _ hv
    have h := congrArg flagFromSignature (of_decide_eq_true hv)
    rw [fromFlag_inverse] at h
    apply hne
    rw [←h]
    exact of_decide_eq_true hv

theorem raw_assignment_flag_quota {V : Type} (a : V→Signature) (vs : List V)
    (hvalid : ∀ v∈vs,canonicalRawSignature (flagFromSignature (a v))=a v) (f : Flag) :
    quota (fun v=>flagFromSignature (a v)) vs f=quota a vs (canonicalRawSignature f) := by
  unfold quota
  apply List.countP_congr
  intro v hv
  simp only [decide_eq_true_eq]
  constructor
  · intro he
    rw [←he,hvalid v hv]
  · intro he
    rw [he,fromFlag_inverse]

#print axioms arc_flag_quota_exact
#print axioms raw_invalid_quota_zero
#print axioms arc_flag_sum
#print axioms actual_flag_quota_margins
#print axioms flag_assignment_raw_quota
#print axioms raw_assignment_flag_quota
end ParityAutomaton
