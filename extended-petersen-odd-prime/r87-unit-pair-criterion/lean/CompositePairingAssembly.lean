import CompositeResidualArrangement

namespace CompositePairingAssembly
open Finset

/-- A genuine matching of a finite set: partition it into disjoint left
and right sides, and biject them by compatible pairs. -/
def Pairing (support : ℕ → Finset ℕ) (X : Finset ℕ) : Prop :=
  ∃ A B : Finset ℕ, A ∪ B = X ∧ Disjoint A B ∧
    ∃ e : A ≃ B, ∀ a : A, Disjoint (support a.val) (support (e a).val)

theorem pairing_union (s : ℕ → Finset ℕ) (X Y : Finset ℕ)
    (hXY : Disjoint X Y) (hx : Pairing s X) (hy : Pairing s Y) :
    Pairing s (X ∪ Y) := by
  obtain ⟨A,B,hAB,hdis,e,he⟩ := hx
  obtain ⟨C,D,hCD,hdis',f,hf⟩ := hy
  have hcross (a b : ℕ) (ha : a ∈ A ∪ B) (hb : b ∈ C ∪ D) (hab : a=b) : False := by
    rw [hAB] at ha
    rw [hCD,← hab] at hb
    exact Finset.disjoint_left.mp hXY ha hb
  have hAC : Disjoint A C := Finset.disjoint_left.mpr fun a ha hc =>
    hcross a a (mem_union_left B ha) (mem_union_left D hc) rfl
  have hBD : Disjoint B D := Finset.disjoint_left.mpr fun b hb hd =>
    hcross b b (mem_union_right A hb) (mem_union_right C hd) rfl
  have hdcomb : Disjoint (A ∪ C) (B ∪ D) := by
    apply Finset.disjoint_left.mpr
    intro x hl hr
    rcases mem_union.mp hl with ha|hc <;> rcases mem_union.mp hr with hb|hd
    · exact Finset.disjoint_left.mp hdis ha hb
    · exact hcross x x (mem_union_left B ha) (mem_union_right C hd) rfl
    · exact hcross x x (mem_union_right A hb) (mem_union_left D hc) rfl
    · exact Finset.disjoint_left.mp hdis' hc hd
  let ea := Equiv.Finset.union A C hAC
  let eb := Equiv.Finset.union B D hBD
  let g := ea.symm.trans ((Equiv.sumCongr e f).trans eb)
  refine ⟨A ∪ C, B ∪ D,?_,hdcomb,g,?_⟩
  · rw [← hAB,← hCD]
    ext x
    simp only [mem_union]
    tauto
  · intro x
    obtain ⟨z,rfl⟩ := ea.surjective x
    cases z with
    | inl a =>
      change Disjoint (s (ea (Sum.inl a)).val) (s (eb ((Equiv.sumCongr e f) (ea.symm (ea (Sum.inl a))))).val)
      rw [Equiv.symm_apply_apply]
      simpa [ea,eb] using he a
    | inr c =>
      change Disjoint (s (ea (Sum.inr c)).val) (s (eb ((Equiv.sumCongr e f) (ea.symm (ea (Sum.inr c))))).val)
      rw [Equiv.symm_apply_apply]
      simpa [ea,eb] using hf c

/-- The matching from actual opposite positions of a supplied bijection. -/
theorem pairing_of_enum (s : ℕ → Finset ℕ) (X : Finset ℕ) (h : ℕ)
    (e : Fin (2*h) ≃ X)
    (he : ∀ i : Fin h, Disjoint (s (e (CompositeHalfPairing.low i)).val)
        (s (e (CompositeHalfPairing.high i)).val)) : Pairing s X := by
  classical
  let lo : Fin h ↪ ℕ :=
    ⟨fun i => (e (CompositeHalfPairing.low i)).val, fun i j hij =>
      by
      have hv := congrArg Fin.val (e.injective (Subtype.ext hij))
      exact Fin.ext hv⟩
  let hi : Fin h ↪ ℕ :=
    ⟨fun i => (e (CompositeHalfPairing.high i)).val, fun i j hij => by
      have hv := congrArg Fin.val (e.injective (Subtype.ext hij))
      change i.val+h=j.val+h at hv
      exact Fin.ext (by omega)⟩
  let A := (univ : Finset (Fin h)).map lo
  let B := (univ : Finset (Fin h)).map hi
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,_,hil⟩ := mem_map.mp ha
    obtain ⟨j,_,hjl⟩ := mem_map.mp hb
    have hEq := hil.trans hjl.symm
    have hv := congrArg Fin.val (e.injective (Subtype.ext hEq))
    change i.val=j.val+h at hv
    have := i.isLt
    omega
  have hc : A ∪ B = X := by
    ext a
    constructor
    · intro ha
      rcases mem_union.mp ha with ha|hb
      · obtain ⟨i,_,rfl⟩ := mem_map.mp ha
        exact (e _).property
      · obtain ⟨i,_,rfl⟩ := mem_map.mp hb
        exact (e _).property
    · intro ha
      let i := e.symm ⟨a,ha⟩
      obtain ⟨j,hj⟩ := CompositeHalfPairing.block_cover i
      have heq : (e i).val=a := congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)
      simp only [CompositeHalfPairing.block,mem_insert,mem_singleton] at hj
      rcases hj with hj|hj
      · apply mem_union_left B
        apply mem_map.mpr
        refine ⟨j,mem_univ _,?_⟩
        change (e (CompositeHalfPairing.low j)).val=a
        rw [← hj,heq]
      · apply mem_union_right A
        apply mem_map.mpr
        refine ⟨j,mem_univ _,?_⟩
        change (e (CompositeHalfPairing.high j)).val=a
        rw [← hj,heq]
  let ea := Finset.equivMap lo (univ : Finset (Fin h))
  let eb := Finset.equivMap hi (univ : Finset (Fin h))
  let p := ea.symm.trans eb
  refine ⟨A,B,hc,hd,p,?_⟩
  intro a
  obtain ⟨i,rfl⟩ := ea.surjective a
  change Disjoint (s (ea i).val) (s (eb (ea.symm (ea i))).val)
  rw [Equiv.symm_apply_apply]
  exact he i.val

theorem residual_pairing (s : ℕ → Finset ℕ) (X : Finset ℕ) (h : ℕ)
    (hX : X.card=2*h) (hs : ∀ a ∈ X, (s a).card ≤ 1)
    (hcap : ∀ p, (X.filter (fun a => p ∈ s a)).card ≤ h) :
    Pairing s X := by
  obtain ⟨e,he⟩ := CompositeResidualArrangement.actual_residual_pairs X hX s hs hcap
  exact pairing_of_enum s X h e he

#print axioms pairing_union
#print axioms pairing_of_enum
#print axioms residual_pairing

end CompositePairingAssembly
