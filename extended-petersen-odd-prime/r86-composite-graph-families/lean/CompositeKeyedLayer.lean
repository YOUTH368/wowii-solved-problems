import CompositePairCycles
import CompositeFourPrimeGrouping

namespace CompositeKeyedLayer
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeFourPrimeGrouping

abbrev V (k : ℕ) := ZMod (4*k+1)

def lengths (k : ℕ) (X : Finset ℕ) : Finset (V k) :=
  X.image (fun a : ℕ => (a : V k))

def edgeSetOf (k : ℕ) (X : Finset ℕ) : Finset (Sym2 (V k)) := edgeCover (lengths k X)

/-- Actual vertex-cycle enumerations indexed by each natural length, with
no overlap and exact edge cover, and any prescribed key starts. -/
def KeyedLayer (k : ℕ) (X : Finset ℕ) (key : ℕ → V k) : Prop :=
  ∃ c : ℕ → V k → V k,
    (∀ a ∈ X, Function.Bijective (c a)) ∧
    (∀ a ∈ X, orbitEdge (a : V k) (key a) ∈ cyclicOrderCover (c a)) ∧
    (∀ a ∈ X, ∀ b ∈ X, a ≠ b → Disjoint (cyclicOrderCover (c a)) (cyclicOrderCover (c b))) ∧
    ∀ e, e ∈ edgeSetOf k X ↔ ∃ a ∈ X, e ∈ cyclicOrderCover (c a)

theorem cast_injOn {k : ℕ} : Set.InjOn (fun a : ℕ => (a : V k)) (Icc 1 (2*k) : Set ℕ) := by
  intro a ha b hb he
  have ha' : a ∈ Icc 1 (2*k) := ha
  have hb' : b ∈ Icc 1 (2*k) := hb
  have hltA : a<4*k+1 := by have := (mem_Icc.mp ha').2; omega
  have hltB : b<4*k+1 := by have := (mem_Icc.mp hb').2; omega
  have hv := congrArg ZMod.val he
  simpa only [ZMod.val_natCast_of_lt hltA,ZMod.val_natCast_of_lt hltB] using hv

theorem lengths_subset {k : ℕ} {X : Finset ℕ} (hX : X⊆Icc 1 (2*k)) :
    lengths k X⊆positiveLengths (4*k+1) := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  apply mem_image.mpr
  refine ⟨a,?_ ,rfl⟩
  have : (4*k+1-1)/2 = 2*k := by omega
  rw [this]
  exact hX ha

theorem edges_union (k : ℕ) (X Y : Finset ℕ) :
    edgeSetOf k (X∪Y)=edgeSetOf k X∪edgeSetOf k Y := by
  simp only [edgeSetOf,lengths,image_union,split_edgeCover_union]

theorem edges_disjoint {k : ℕ} {X Y : Finset ℕ}
    (hX : X⊆Icc 1 (2*k)) (hY : Y⊆Icc 1 (2*k)) (hd : Disjoint X Y) :
    Disjoint (edgeSetOf k X) (edgeSetOf k Y) := by
  apply split_edgeCover_disjoint
  · intro d hd' hn
    have hs : lengths k X∪lengths k Y ⊆ positiveLengths (4*k+1) :=
      union_subset (lengths_subset hX) (lengths_subset hY)
    exact positiveLengths_noOpposite d (hs hd') (hs hn)
  · apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨a,ha,hea⟩ := mem_image.mp hx
    obtain ⟨b,hb,heb⟩ := mem_image.mp hy
    have he := cast_injOn (k:=k) (hX ha) (hY hb) (hea.trans heb.symm)
    exact disjoint_left.mp hd ha (he.symm ▸ hb)

theorem keyed_empty (k : ℕ) (key : ℕ → V k) : KeyedLayer k ∅ key := by
  refine ⟨fun _ => id,by simp,by simp,by simp,?_⟩
  intro e
  simp [edgeSetOf,lengths,edgeCover]

theorem keyed_union {k : ℕ} {X Y : Finset ℕ} (key : ℕ → V k)
    (hX : X⊆Icc 1 (2*k)) (hY : Y⊆Icc 1 (2*k))
    (hd : Disjoint X Y) (h₁ : KeyedLayer k X key) (h₂ : KeyedLayer k Y key) :
    KeyedLayer k (X∪Y) key := by
  classical
  obtain ⟨cX,hbX,hkX,hdX,hcovX⟩ := h₁
  obtain ⟨cY,hbY,hkY,hdY,hcovY⟩ := h₂
  let c := fun a => if a∈X then cX a else cY a
  refine ⟨c,?_,?_,?_,?_⟩
  · intro a ha
    rcases mem_union.mp ha with hx|hy
    · simpa [c,hx] using hbX a hx
    · have hn : a ∉ X := fun hx => disjoint_left.mp hd hx hy
      simpa [c,hn] using hbY a hy
  · intro a ha
    rcases mem_union.mp ha with hx|hy
    · simpa [c,hx] using hkX a hx
    · have hn : a ∉ X := fun hx => disjoint_left.mp hd hx hy
      simpa [c,hn] using hkY a hy
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · simpa [c,ha,hb] using hdX a ha b hb hab
    · have hbn : b ∉ X := fun hx => disjoint_left.mp hd hx hb
      simp only [c,if_pos ha,if_neg hbn]
      apply Disjoint.mono _ _ (edges_disjoint hX hY hd)
      · intro e he; exact (hcovX e).mpr ⟨a,ha,he⟩
      · intro e he; exact (hcovY e).mpr ⟨b,hb,he⟩
    · have han : a ∉ X := fun hx => disjoint_left.mp hd hx ha
      simp only [c,if_neg han,if_pos hb]
      apply Disjoint.mono _ _ (edges_disjoint hY hX hd.symm)
      · intro e he; exact (hcovY e).mpr ⟨a,ha,he⟩
      · intro e he; exact (hcovX e).mpr ⟨b,hb,he⟩
    · have han : a ∉ X := fun hx => disjoint_left.mp hd hx ha
      have hbn : b ∉ X := fun hx => disjoint_left.mp hd hx hb
      simpa [c,han,hbn] using hdY a ha b hb hab
  · intro e
    rw [edges_union,mem_union,hcovX,hcovY]
    constructor
    · rintro (⟨a,ha,hc⟩|⟨a,ha,hc⟩)
      · exact ⟨a,mem_union_left Y ha,by simpa [c,ha] using hc⟩
      · have hn : a ∉ X := fun hx => disjoint_left.mp hd hx ha
        exact ⟨a,mem_union_right X ha,by simpa [c,hn] using hc⟩
    · rintro ⟨a,ha,hc⟩
      rcases mem_union.mp ha with ha|ha
      · exact Or.inl ⟨a,ha,by simpa [c,ha] using hc⟩
      · have hn : a ∉ X := fun hx => disjoint_left.mp hd hx ha
        exact Or.inr ⟨a,ha,by simpa [c,hn] using hc⟩

/-- Finite family union of pairwise disjoint actual blocks. -/
theorem keyed_biUnion {α : Type*} [DecidableEq α] {k : ℕ} (I : Finset α)
    (D : α → Finset ℕ) (key : ℕ → V k)
    (hsub : ∀ i ∈ I, D i⊆Icc 1 (2*k))
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i≠j → Disjoint (D i) (D j))
    (hloc : ∀ i ∈ I, KeyedLayer k (D i) key) :
    KeyedLayer k (I.biUnion D) key := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using keyed_empty k key
  | @insert i I hin ih =>
    rw [biUnion_insert]
    have hs : I.biUnion D⊆Icc 1 (2*k) := by
      intro a ha
      obtain ⟨j,hj,haj⟩ := mem_biUnion.mp ha
      exact hsub j (mem_insert_of_mem hj) haj
    have hd : Disjoint (D i) (I.biUnion D) := by
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨j,hj,haj⟩ := mem_biUnion.mp hb
      exact disjoint_left.mp (hdis i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (fun he => hin (he ▸ hj))) ha haj
    exact keyed_union key (hsub i (mem_insert_self _ _)) hs hd
      (hloc i (mem_insert_self _ _))
      (ih (fun j hj=>hsub j (mem_insert_of_mem hj))
        (fun j hj l hl hne=>hdis j (mem_insert_of_mem hj) l (mem_insert_of_mem hl) hne)
        (fun j hj=>hloc j (mem_insert_of_mem hj)))

theorem keyed_singleton {k a : ℕ} (key : ℕ → V k)
    (ha : a ∈ Icc 1 (2*k)) (hg : (4*k+1).Coprime a) : KeyedLayer k {a} key := by
  have hlt : a<4*k+1 := by have := (mem_Icc.mp ha).2; omega
  obtain ⟨c,hb,hcov,hkey⟩ := singleton_cycle_keyed k (a : V k) (key a)
    (by rw [ZMod.val_natCast_of_lt hlt]; exact hg)
  refine ⟨fun _ => c,?_,?_,?_,?_⟩
  · intro b hb'
    exact hb
  · intro b hb'
    have he:=mem_singleton.mp hb'
    subst b
    exact hkey
  · intro b hb' d hd hne
    exact (hne ((mem_singleton.mp hb').trans (mem_singleton.mp hd).symm)).elim
  · intro e
    simp [edgeSetOf,lengths,edgeCover,hcov]

theorem keyed_pair {k a b : ℕ} (hk : 0<k) (bfm : BFMAt k) (key : ℕ → V k)
    (ha : a ∈ Icc 1 (2*k)) (hb : b ∈ Icc 1 (2*k)) (hab : a≠b)
    (hg : (4*k+1).gcd (a.gcd b)=1) : KeyedLayer k {a,b} key := by
  have hltA : a<4*k+1 := by have := (mem_Icc.mp ha).2; omega
  have hltB : b<4*k+1 := by have := (mem_Icc.mp hb).2; omega
  have ha' : (a:V k) ∈ positiveLengths (4*k+1) :=
    lengths_subset (X:={a}) (singleton_subset_iff.mpr ha) (mem_image.mpr ⟨a,mem_singleton_self _,rfl⟩)
  have hb' : (b:V k) ∈ positiveLengths (4*k+1) :=
    lengths_subset (X:={b}) (singleton_subset_iff.mpr hb) (mem_image.mpr ⟨b,mem_singleton_self _,rfl⟩)
  have hab' : (a:V k)≠b := fun h => hab (cast_injOn (k:=k) ha hb h)
  obtain ⟨cₐ,cᵦ,hca,hcb,hdis,hcov,hka,hkb⟩ := pair_cycles_keyed k hk bfm
    (a:V k) (b:V k) (key a) (key b) ha' hb' hab'
    (by rwa [ZMod.val_natCast_of_lt hltA,ZMod.val_natCast_of_lt hltB])
  let c := fun z => if z=a then cₐ else cᵦ
  refine ⟨c,?_,?_,?_,?_⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · simpa only [c,if_pos rfl] using hca
    · simpa [c,hab.symm] using hcb
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · simpa [c] using hka
    · simpa [c,hab.symm] using hkb
  · intro z hz w hw hne
    simp only [mem_insert,mem_singleton] at hz hw
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl
    · exact (hne rfl).elim
    · simpa [c,hab.symm] using hdis
    · simpa [c,hab.symm] using hdis.symm
    · exact (hne rfl).elim
  · intro e
    change e∈edgeCover (lengths k {a,b}) ↔ _
    rw [show lengths k {a,b}={(a:V k),(b:V k)} by simp [lengths],← hcov]
    simp only [mem_union,mem_insert,mem_singleton]
    constructor
    · rintro (h|h)
      · exact ⟨a,Or.inl rfl,by simpa [c] using h⟩
      · exact ⟨b,Or.inr rfl,by simpa [c,hab.symm] using h⟩
    · rintro ⟨z,(rfl|rfl),hz⟩
      · exact Or.inl (by simpa [c] using hz)
      · exact Or.inr (by simpa [c,hab.symm] using hz)

/-- Turn R85's actual compatible finite grouping into an exact one-cycle-per-
length keyed Hamilton decomposition of an arbitrary layer. -/
theorem keyed_layer_four_prime (k : ℕ) (hk : 0<k) (X : Finset ℕ)
    (hX : X⊆Icc 1 (2*k)) (hcard : X.card=k)
    (hp : (4*k+1).primeFactors.card≤4)
    (h5 : ∀ p∈(4*k+1).primeFactors,5≤p) (bfm : BFMAt k)
    (key : ℕ → V k) : KeyedLayer k X key := by
  classical
  obtain ⟨R,A,B,hRX,_,hUnits,hAB,hdis,e,he⟩ :=
    four_prime_grouping_canonical X k hk hcard hX hp h5
  have hAx : A⊆X := by
    intro a ha
    have hm := mem_union_left B ha
    rw [hAB] at hm
    exact (mem_sdiff.mp hm).1
  have hBx : B⊆X := by
    intro a ha
    have hm := mem_union_right A ha
    rw [hAB] at hm
    exact (mem_sdiff.mp hm).1
  let D : A → Finset ℕ := fun a => {a.val,(e a).val}
  have hDsub : ∀ a : A, D a⊆Icc 1 (2*k) := by
    intro a z hz
    simp only [D,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hX (hAx a.property)
    · exact hX (hBx (e a).property)
  have hDdis : ∀ a b : A, a≠b → Disjoint (D a) (D b) := by
    intro a b hne
    apply disjoint_left.mpr
    intro z ha hb
    simp only [D,mem_insert,mem_singleton] at ha hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact hne (Subtype.ext (ha.symm.trans hb))
    · exact disjoint_left.mp hdis (ha ▸ a.property) (hb ▸ (e b).property)
    · exact disjoint_left.mp hdis (hb ▸ b.property) (ha ▸ (e a).property)
    · exact hne (e.injective (Subtype.ext (ha.symm.trans hb)))
  have hloc : ∀ a : A, KeyedLayer k (D a) key := by
    intro a
    exact keyed_pair hk bfm key (hX (hAx a.property)) (hX (hBx (e a).property))
      (fun hh => disjoint_left.mp hdis a.property (hh ▸ (e a).property)) (he a)
  have hPart := keyed_biUnion (univ : Finset A) D key (fun a _=>hDsub a)
    (fun a _ b _ hne=>hDdis a b hne) (fun a _=>hloc a)
  have hDcover : (univ : Finset A).biUnion D=A∪B := by
    ext z
    simp only [mem_biUnion,mem_univ,true_and,D,mem_insert,mem_singleton,mem_union]
    constructor
    · rintro ⟨a,h|h⟩
      · exact Or.inl (h ▸ a.property)
      · exact Or.inr (h ▸ (e a).property)
    · rintro (ha|hb)
      · exact ⟨⟨z,ha⟩,Or.inl rfl⟩
      · obtain ⟨a,ha⟩ := e.surjective ⟨z,hb⟩
        exact ⟨a,Or.inr (congrArg Subtype.val ha).symm⟩
  rw [hDcover] at hPart
  have hRPart := keyed_biUnion R (fun a => {a}) key
      (fun a ha=>singleton_subset_iff.mpr (hX (hRX ha)))
      (fun a _ b _ hne=>by simp [hne])
      (fun a ha=>keyed_singleton key (hX (hRX ha)) (hUnits a ha))
  have hRcover : R.biUnion (fun a => {a})=R := by
    ext z
    simp
  rw [hRcover] at hRPart
  have hRAB : Disjoint R (A∪B) := by
    rw [hAB]
    exact disjoint_sdiff
  have hu := keyed_union key (hRX.trans hX) (union_subset (hAx.trans hX) (hBx.trans hX))
    hRAB hRPart hPart
  have hfull : R∪(A∪B)=X := by rw [hAB,union_comm,sdiff_union_of_subset hRX]
  rwa [hfull] at hu

#print axioms cast_injOn
#print axioms lengths_subset
#print axioms edges_disjoint
#print axioms keyed_union
#print axioms keyed_biUnion
#print axioms keyed_singleton
#print axioms keyed_pair
#print axioms keyed_layer_four_prime

end CompositeKeyedLayer
