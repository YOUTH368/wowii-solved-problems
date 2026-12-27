import CompositePairingAssembly
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

namespace CompositeReserveCompletion
open Finset CompositePairingAssembly

def multis (s : ℕ → Finset ℕ) (X : Finset ℕ) := X.filter (fun a => 2 ≤ (s a).card)
def units (s : ℕ → Finset ℕ) (X : Finset ℕ) := X.filter (fun a => s a = ∅)

/-- Actual grouping after removing eps units (eps is 0 or 1 in the applications). -/
def Grouping (s : ℕ → Finset ℕ) (X : Finset ℕ) (eps : ℕ) : Prop :=
  ∃ R : Finset ℕ, R ⊆ X ∧ R.card=eps ∧
    (∀ a ∈ R, s a=∅) ∧ Pairing s (X \ R)

/-- A complete finite matching, with unrestricted number of units and an
actual reserved subset, given the repair pairs and residual class cap.
All pairs including the repair pairs are assembled into a single bijection. -/
theorem complete_from_repair
    (s : ℕ → Finset ℕ) (X A B : Finset ℕ) (eps r : ℕ)
    (hA : A ⊆ multis s X) (hB : B ⊆ multis s X)
    (hdis : Disjoint A B) (hcA : A.card=r) (hcB : B.card=r)
    (e : A ≃ B) (he : ∀ a : A, Disjoint (s a.val) (s (e a).val))
    (hreserve : eps ≤ (units s X).card)
    (hrepair : (multis s X).card-2*r ≤ (units s X).card-eps)
    (hparity : ∃ t : ℕ, X.card=2*t+eps)
    (hcap : ∀ p : ℕ, 2*((X.filter (fun a => s a={p})).card + (multis s X).card) ≤ X.card-eps) :
    Grouping s X eps := by
  classical
  let C := A ∪ B
  let M0 := multis s X
  let U := units s X
  have hCX : C ⊆ X := fun a ha => by
    rcases mem_union.mp ha with ha|hb
    · exact (mem_filter.mp (hA ha)).1
    · exact (mem_filter.mp (hB hb)).1
  have hCM : C ⊆ M0 := fun a ha => by
    rcases mem_union.mp ha with ha|hb
    · exact hA ha
    · exact hB hb
  have hCcard : C.card=2*r := by
    simp only [C,card_union_of_disjoint hdis,hcA,hcB]; omega
  have hUsub : U ⊆ X := filter_subset _ _
  have hMsub : M0 ⊆ X := filter_subset _ _
  have hMU : Disjoint M0 U := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hm := (mem_filter.mp ha).2
    have hu := (mem_filter.mp hb).2
    rw [hu,card_empty] at hm
    omega
  obtain ⟨R,hRU,hRcard⟩ := exists_subset_card_eq hreserve
  have hRX : R ⊆ X := hRU.trans hUsub
  have hRunit : ∀ a ∈ R, s a=∅ := fun a ha => (mem_filter.mp (hRU ha)).2
  let M := M0 \ C
  have hMcard : M.card=M0.card-2*r := by
    rw [show M=M0 \ C from rfl,card_sdiff_of_subset hCM,hCcard]
  let W := U \ R
  have hWcard : W.card=U.card-eps := by
    rw [show W=U \ R from rfl,card_sdiff_of_subset hRU,hRcard]
  have hMWcard : M.card ≤ W.card := by rw [hMcard,hWcard]; exact hrepair
  obtain ⟨V,hVW,hVcard⟩ := exists_subset_card_eq hMWcard
  have hVX : V ⊆ X := fun a ha => hUsub (mem_sdiff.mp (hVW ha)).1
  have hVU : V ⊆ U := fun a ha => (mem_sdiff.mp (hVW ha)).1
  have hVunit : ∀ a ∈ V, s a=∅ := fun a ha => (mem_filter.mp (hVU ha)).2
  have hMX : M ⊆ X := fun a ha => hMsub (mem_sdiff.mp ha).1
  have hMM : M ⊆ M0 := sdiff_subset
  have hMV : Disjoint M V := Finset.disjoint_left.mpr fun a ha hb =>
    Finset.disjoint_left.mp hMU (hMM ha) (hVU hb)
  let f : M ≃ V := Finset.equivOfCardEq hVcard.symm
  have hpMV : Pairing s (M∪V) := by
    refine ⟨M,V,rfl,hMV,f,?_⟩
    intro a
    rw [hVunit (f a).val (f a).property]
    exact disjoint_empty_right _
  have hpC : Pairing s C := ⟨A,B,rfl,hdis,e,he⟩
  have hCR : Disjoint C R := Finset.disjoint_left.mpr fun a ha hb =>
    Finset.disjoint_left.mp hMU (hCM ha) (hRU hb)
  have hCMV : Disjoint C (M∪V) := by
    apply Finset.disjoint_left.mpr
    intro a ha hv
    rcases mem_union.mp hv with hm|hv
    · exact (mem_sdiff.mp hm).2 ha
    · exact Finset.disjoint_left.mp hMU (hCM ha) (hVU hv)
  have hRMV : Disjoint R (M∪V) := by
    apply Finset.disjoint_left.mpr
    intro a ha hv
    rcases mem_union.mp hv with hm|hv
    · exact Finset.disjoint_left.mp hMU (hMM hm) (hRU ha)
    · exact (mem_sdiff.mp (hVW hv)).2 ha
  let D := (C∪R)∪(M∪V)
  let Z := X \ D
  have hDX : D ⊆ X := by
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · rcases mem_union.mp ha with hc|hr
      · exact hCX hc
      · exact hRX hr
    · rcases mem_union.mp ha with hm|hv
      · exact hMX hm
      · exact hVX hv
  have hDcard : D.card=2*r+eps+2*M.card := by
    have hd : Disjoint (C∪R) (M∪V) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      rcases mem_union.mp ha with hc|hr
      · exact Finset.disjoint_left.mp hCMV hc hb
      · exact Finset.disjoint_left.mp hRMV hr hb
    simp only [D,card_union_of_disjoint hd,card_union_of_disjoint hCR,
      card_union_of_disjoint hMV,hCcard,hRcard,hVcard]
    omega
  have hZcard1 : Z.card+D.card=X.card := card_sdiff_add_card_eq_card hDX
  obtain ⟨t,ht⟩ := hparity
  have hZeven : Z.card % 2 = 0 := by omega
  let h := Z.card/2
  have hZcard : Z.card=2*h := by omega
  have hZone : ∀ a ∈ Z, (s a).card ≤ 1 := by
    intro a ha
    obtain ⟨haX,haD⟩ := mem_sdiff.mp ha
    by_contra! hh
    have hm : a ∈ M0 := mem_filter.mpr ⟨haX,by omega⟩
    by_cases hc : a ∈ C
    · exact haD (mem_union_left _ (mem_union_left _ hc))
    · have hmem : a ∈ M := mem_sdiff.mpr ⟨hm,hc⟩
      exact haD (mem_union_right _ (mem_union_left _ hmem))
  have hZcap : ∀ p, (Z.filter (fun a => p ∈ s a)).card ≤ h := by
    intro p
    have hs : Z.filter (fun a => p ∈ s a) ⊆ X.filter (fun a => s a={p}) := by
      intro a ha
      obtain ⟨haZ,hpa⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨(mem_sdiff.mp haZ).1,?_⟩
      ext x
      simp only [mem_singleton]
      refine ⟨fun hx => card_le_one.mp (hZone a haZ) x hx p hpa,?_⟩
      rintro rfl
      exact hpa
    have hcount := card_le_card hs
    have hc := hcap p
    change 2*((X.filter (fun a => s a={p})).card+M0.card) ≤ X.card-eps at hc
    have hcmcard : C.card ≤ M0.card := card_le_card hCM
    have hEq : M.card+2*r=M0.card := by omega
    omega
  have hpZ := residual_pairing s Z h hZcard hZone hZcap
  have hpairCMV := pairing_union s C (M∪V) hCMV hpC hpMV
  have hdCZ : Disjoint (C∪(M∪V)) Z := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    apply (mem_sdiff.mp hb).2
    rcases mem_union.mp ha with hc|hv
    · exact mem_union_left _ (mem_union_left _ hc)
    · exact mem_union_right _ hv
  have hcover : (C∪(M∪V))∪Z=X \ R := by
    ext a
    change a ∈ (C∪(M∪V))∪(X \ ((C∪R)∪(M∪V))) ↔ a ∈ X \ R
    simp only [mem_union,mem_sdiff]
    have h1 : a∈C → a∈X := fun ha => hCX ha
    have h2 : a∈M → a∈X := fun ha => hMX ha
    have h3 : a∈V → a∈X := fun ha => hVX ha
    have h4 : a∈C → a∈R → False := fun hc hr => Finset.disjoint_left.mp hCR hc hr
    have h5 : a∈R → a∈M → False := fun hr hm => Finset.disjoint_left.mp hRMV hr (mem_union_left V hm)
    have h6 : a∈R → a∈V → False := fun hr hv => Finset.disjoint_left.mp hRMV hr (mem_union_right M hv)
    tauto
  have hp := pairing_union s (C∪(M∪V)) Z hdCZ hpairCMV hpZ
  rw [hcover] at hp
  exact ⟨R,hRX,hRcard,hRunit,hp⟩

#print axioms complete_from_repair

end CompositeReserveCompletion
