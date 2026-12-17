import REGSBase
import Mathlib.GroupTheory.Perm.ViaEmbedding

namespace REGS.ExtensionRatio

def PathVertices (k : ℕ) := Fin k

noncomputable def pathOrderType {k n : ℕ} (u : Fin k ↪ Fin n)
    (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin k) := by
  let _ : LinearOrder (PathVertices k) :=
    LinearOrder.lift' (fun i : PathVertices k => p (u i)) (p.injective.comp u.injective)
  let _ : Fintype (PathVertices k) := inferInstanceAs (Fintype (Fin k))
  have hc : Fintype.card (PathVertices k) = k := Fintype.card_fin k
  exact (Fintype.orderIsoFinOfCardEq (PathVertices k) hc).symm.toEquiv

theorem pathOrderType_lt {k n : ℕ} (u : Fin k ↪ Fin n)
    (p : Equiv.Perm (Fin n)) (i j : Fin k) :
    pathOrderType u p i < pathOrderType u p j ↔ p (u i) < p (u j) := by
  unfold pathOrderType
  let _ : LinearOrder (PathVertices k) :=
    LinearOrder.lift' (fun i : PathVertices k => p (u i)) (p.injective.comp u.injective)
  let _ : Fintype (PathVertices k) := inferInstanceAs (Fintype (Fin k))
  exact (Fintype.orderIsoFinOfCardEq (PathVertices k) (Fintype.card_fin k)).symm.lt_iff_lt

theorem path_relabel_injective {k n : ℕ} (u : Fin k ↪ Fin n) :
    Function.Injective (fun z : Equiv.Perm (Fin n) × Equiv.Perm (Fin k) =>
      ((z.2.viaEmbedding u).trans z.1, pathOrderType u z.1)) := by
  intro x y h
  rcases x with ⟨p,s⟩
  rcases y with ⟨q,t⟩
  have hperm : (s.viaEmbedding u).trans p = (t.viaEmbedding u).trans q :=
    congrArg Prod.fst h
  have hrank : pathOrderType u p = pathOrderType u q := congrArg Prod.snd h
  have hu (i : Fin k) : p (u (s i)) = q (u (t i)) := by
    simpa only [Equiv.trans_apply,Equiv.Perm.viaEmbedding_apply] using Equiv.congr_fun hperm (u i)
  let τ := s.symm.trans t
  have hu' (i : Fin k) : p (u i) = q (u (τ i)) := by
    simpa [τ] using hu (s.symm i)
  let r := pathOrderType u p
  let W := (r.symm.trans τ).trans r
  have hmono : StrictMono W := by
    intro i j hij
    have hr : r (r.symm i) < r (r.symm j) := by simpa using hij
    have hp := (pathOrderType_lt u p (r.symm i) (r.symm j)).mp hr
    rw [hu',hu'] at hp
    have hq := (pathOrderType_lt u q (τ (r.symm i)) (τ (r.symm j))).mpr hp
    rw [← hrank] at hq
    exact hq
  have hW := hmono.eq_id
  have hτ (i : Fin k) : τ i = i := by
    have he := congrFun hW (r i)
    change r (τ (r.symm (r i))) = r i at he
    exact r.injective (by simpa only [Equiv.symm_apply_apply] using he)
  have hpq : p = q := by
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ Set.range u
    · obtain ⟨j,rfl⟩ := hi
      simpa only [hτ] using hu' j
    · simpa only [Equiv.trans_apply,Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hi]
        using Equiv.congr_fun hperm i
  have hst : s = t := by
    apply Equiv.ext
    intro i
    exact u.injective (p.injective (by simpa only [← hpq] using hu i))
  exact Prod.ext hpq hst

attribute [local irreducible] pathOrderType

def adjacentSignatureFits {k : ℕ} (sig : Fin (k-1) → Bool)
    (r : Equiv.Perm (Fin k)) : Prop :=
  ∀ i : Fin (k-1), (r ⟨i.val,by have := i.isLt; omega⟩ <
    r ⟨i.val+1,by have := i.isLt; omega⟩) ↔ sig i = true

noncomputable def adjacentSignatureCount {k : ℕ} (sig : Fin (k-1) → Bool) : ℕ := by
  classical
  exact Fintype.card {r : Equiv.Perm (Fin k) // adjacentSignatureFits sig r}

set_option maxHeartbeats 2000000 in
theorem path_pattern_restriction {n k : ℕ} {A : ArcRel (Fin n)}
    (u : Fin k ↪ Fin n) (Fits : Equiv.Perm (Fin k) → Prop)
    [DecidablePred Fits]
    (h : ∀ p : Equiv.Perm (Fin n), TopOrder A p → Fits (pathOrderType u p)) :
    Nat.factorial k * extCount n A ≤ Nat.factorial n *
      Fintype.card {r : Equiv.Perm (Fin k) // Fits r} := by
  classical
  let f (z : {p : Equiv.Perm (Fin n) // TopOrder A p} × Equiv.Perm (Fin k)) :
      Equiv.Perm (Fin n) × {r : Equiv.Perm (Fin k) // Fits r} :=
    ((z.2.viaEmbedding u).trans z.1.val, ⟨pathOrderType u z.1.val, h z.1.val z.1.property⟩)
  have hf : Function.Injective f := by
    intro x y he
    have hex : ((x.2.viaEmbedding u).trans x.1.val, pathOrderType u x.1.val) =
        ((y.2.viaEmbedding u).trans y.1.val, pathOrderType u y.1.val) :=
      congrArg (fun (z : Equiv.Perm (Fin n) × {r : Equiv.Perm (Fin k) // Fits r}) =>
        (z.1,z.2.val)) he
    have hh : (x.1.val,x.2) = (y.1.val,y.2) :=
      @path_relabel_injective k n u (x.1.val,x.2) (y.1.val,y.2) hex
    have h₁ : x.1.val = y.1.val := congrArg Prod.fst hh
    have h₂ := congrArg (fun (z : Equiv.Perm (Fin n) × Equiv.Perm (Fin k)) => z.2) hh
    exact Prod.ext (Subtype.ext h₁) h₂
  have hh := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,extCount,
    Nat.mul_comm] using hh

set_option maxHeartbeats 2000000 in
theorem path_signature_restriction {n k : ℕ} {A : ArcRel (Fin n)}
    (u : Fin k ↪ Fin n) (sig : Fin (k-1) → Bool)
    (h : ∀ p : Equiv.Perm (Fin n), TopOrder A p → ∀ i : Fin (k-1),
      (p (u ⟨i.val,by have := i.isLt; omega⟩) <
        p (u ⟨i.val+1,by have := i.isLt; omega⟩)) ↔ sig i = true) :
    Nat.factorial k * extCount n A ≤ Nat.factorial n * adjacentSignatureCount sig := by
  classical
  unfold adjacentSignatureCount
  exact path_pattern_restriction u (adjacentSignatureFits sig)
    (fun p hp i => (pathOrderType_lt u p _ _).trans (h p hp i))

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.path_signature_restriction
#print axioms REGS.ExtensionRatio.path_pattern_restriction
